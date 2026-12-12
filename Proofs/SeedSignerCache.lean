import Proofs.SeedCoupling
import Proofs.UxSignResampling

namespace Shrincs.Security.ROM.FirstHidden
open Shared Oracle Work

/-- Matching address-indexed caches give the same FXMSS node output even
    when the two secret seeds make their raw hash inputs different. -/
theorem fxValue_read_seed_pair {tr₁ tr₂ : Trace}
    (cache : addressCache tr₁ = addressCache tr₂)
    (r : Phase) (k₁ k₂ : StatefulSecretKey)
    (layout : k₁.layout = k₂.layout)
    (loc : Location) (n : Nat) :
    (fxValue (query r) k₁ loc n).read (addressWorld tr₁) =
      (fxValue (query r) k₂ loc n).read (addressWorld tr₂) := by
  have shape : k₁.layout.shape = k₂.layout.shape := congrArg Layout.shape layout
  have address : fxFinalAddress k₁ loc n = fxFinalAddress k₂ loc n := by
    simp only [fxFinalAddress,shape]
  rw [fxValue_read_addressWorld,fxValue_read_addressWorld,cache,address]

/-- Matching address-indexed caches give the same WOTS+C chain value at any
    digit, including an unreleased predecessor of a published endpoint. -/
theorem chain_read_seed_pair {tr₁ tr₂ : Trace}
    (cache : addressCache tr₁ = addressCache tr₂)
    (r : Phase) (k₁ k₂ : StatefulSecretKey)
    (layout : k₁.layout = k₂.layout)
    (p : Position) (c d : Nat) :
    (sfSecret (query r) k₁ p c >>= fun v =>
      WotsC.walk (sfStep (query r) k₁.publicKey.seed p c) 0 v d).read
        (addressWorld tr₁) =
      (sfSecret (query r) k₂ p c >>= fun v =>
      WotsC.walk (sfStep (query r) k₂.publicKey.seed p c) 0 v d).read
        (addressWorld tr₂) := by
  have address : chainFinalAddress k₁ p c d = chainFinalAddress k₂ p c d := by
    cases d with
    | zero => simp only [chainFinalAddress,layout]
    | succ d => rfl
  rw [chain_read_addressWorld,chain_read_addressWorld,cache,address]

/-- Every published WOTS+C signature chain value agrees under a paired
    secret-seed resampling when the keygen address caches agree. -/
theorem chains_read_seed_pair {tr₁ tr₂ : Trace}
    (cache : addressCache tr₁ = addressCache tr₂)
    (r : Phase) (k₁ k₂ : StatefulSecretKey)
    (layout : k₁.layout = k₂.layout)
    (p : Position) (c : Nat) (ds : List Nat) :
    (chains (sfSecret (query r) k₁ p)
      (sfStep (query r) k₁.publicKey.seed p) c ds).read (addressWorld tr₁) =
    (chains (sfSecret (query r) k₂ p)
      (sfStep (query r) k₂.publicKey.seed p) c ds).read (addressWorld tr₂) := by
  induction ds generalizing c with
  | nil => rfl
  | cons d ds ih =>
      simp only [chains,read_bind,read_pure]
      have head := chain_read_seed_pair cache r k₁ k₂ layout p c d
      simp only [read_bind] at head
      calc
        _ =
          (WotsC.walk (sfStep (query r) k₂.publicKey.seed p c) 0
            ((sfSecret (query r) k₂ p c).read (addressWorld tr₂)) d).read
              (addressWorld tr₂) ::
          (chains (sfSecret (query r) k₁ p)
            (sfStep (query r) k₁.publicKey.seed p) (c+1) ds).read
              (addressWorld tr₁) := congrArg (fun x => x :: _) head
        _ = _ := congrArg (List.cons _) (ih (c+1))

end Shrincs.Security.ROM.FirstHidden
