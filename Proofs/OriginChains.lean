import Proofs.OriginWalk

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Source-aware stateful WOTS+C signature chains. The trace passed to each
    next chain is the terminal prefix of the previous one. -/
def sfChainsOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain : Nat) :
    List Nat → OriginQuery (List Node)
  | [] => .done []
  | digit :: rest =>
      (sfChainOriginQuery r k past p chain digit).bindAt k past
        (fun tip tr =>
          (sfChainsOriginQuery r k tr p (chain+1) rest).bindAt k tr
            (fun tips _ => .done (tip :: tips)))

theorem sf_chains_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain : Nat) (digits : List Nat) :
    (sfChainsOriginQuery r k past p chain digits).SourceSound k past := by
  induction digits generalizing past chain with
  | nil => trivial
  | cons digit rest ih =>
      apply OriginQuery.bindAt_sound
        (sf_chain_origin_sound r k past p chain digit)
      intro tip tr
      apply OriginQuery.bindAt_sound (ih tr (chain+1))
      intro tips tr'
      trivial

theorem sf_chains_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain : Nat) (digits : List Nat) :
    (sfChainsOriginQuery r k past p chain digits).erase k past =
      Oracle.chains (Oracle.sfSecret (query r) k p)
        (Oracle.sfStep (query r) k.publicKey.seed p) chain digits := by
  induction digits generalizing past chain with
  | nil => rfl
  | cons digit rest ih =>
      let next : Node → Query (List Node) := fun tip =>
        Oracle.chains (Oracle.sfSecret (query r) k p)
          (Oracle.sfStep (query r) k.publicKey.seed p) (chain+1) rest >>=
            fun tips => pure (tip :: tips)
      have back (tip : Node) (tr : Trace) :
          (((sfChainsOriginQuery r k tr p (chain+1) rest).bindAt k tr
            (fun tips _ => .done (tip :: tips))).erase k tr) = next tip := by
        rw [OriginQuery.erase_bindAt k tr
          (sfChainsOriginQuery r k tr p (chain+1) rest)
          (fun tips _ => .done (tip :: tips))
          (fun tips => pure (tip :: tips)) (by intros; rfl)]
        rw [ih tr (chain+1)]
      change ((sfChainOriginQuery r k past p chain digit).bindAt k past
          (fun tip tr =>
            (sfChainsOriginQuery r k tr p (chain+1) rest).bindAt k tr
              (fun tips _ => .done (tip :: tips)))).erase k past = _
      rw [OriginQuery.erase_bindAt k past
        (sfChainOriginQuery r k past p chain digit)
        (fun tip tr =>
          (sfChainsOriginQuery r k tr p (chain+1) rest).bindAt k tr
            (fun tips _ => .done (tip :: tips))) next back]
      rw [sf_chain_origin_erases]
      simp only [Oracle.chains,next,bind_assoc]

/-- Source-aware stateless WOTS-TW signature chains. -/
def slChainsOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain : Nat) :
    List Nat → OriginQuery (List Node)
  | [] => .done []
  | digit :: rest =>
      (slChainOriginQuery r k past s chain digit).bindAt k past
        (fun tip tr =>
          (slChainsOriginQuery r k tr s (chain+1) rest).bindAt k tr
            (fun tips _ => .done (tip :: tips)))

theorem sl_chains_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain : Nat) (digits : List Nat) :
    (slChainsOriginQuery r k past s chain digits).SourceSound k past := by
  induction digits generalizing past chain with
  | nil => trivial
  | cons digit rest ih =>
      apply OriginQuery.bindAt_sound
        (sl_chain_origin_sound r k past s chain digit)
      intro tip tr
      apply OriginQuery.bindAt_sound (ih tr (chain+1))
      intro tips tr'
      trivial

theorem sl_chains_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain : Nat) (digits : List Nat) :
    (slChainsOriginQuery r k past s chain digits).erase k past =
      Oracle.chains (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s)
        (Oracle.slStep (query r) k.publicKey.seed s) chain digits := by
  induction digits generalizing past chain with
  | nil => rfl
  | cons digit rest ih =>
      let next : Node → Query (List Node) := fun tip =>
        Oracle.chains (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s)
          (Oracle.slStep (query r) k.publicKey.seed s) (chain+1) rest >>=
            fun tips => pure (tip :: tips)
      have back (tip : Node) (tr : Trace) :
          (((slChainsOriginQuery r k tr s (chain+1) rest).bindAt k tr
            (fun tips _ => .done (tip :: tips))).erase k tr) = next tip := by
        rw [OriginQuery.erase_bindAt k tr
          (slChainsOriginQuery r k tr s (chain+1) rest)
          (fun tips _ => .done (tip :: tips))
          (fun tips => pure (tip :: tips)) (by intros; rfl)]
        rw [ih tr (chain+1)]
      change ((slChainOriginQuery r k past s chain digit).bindAt k past
          (fun tip tr =>
            (slChainsOriginQuery r k tr s (chain+1) rest).bindAt k tr
              (fun tips _ => .done (tip :: tips)))).erase k past = _
      rw [OriginQuery.erase_bindAt k past
        (slChainOriginQuery r k past s chain digit)
        (fun tip tr =>
          (slChainsOriginQuery r k tr s (chain+1) rest).bindAt k tr
            (fun tips _ => .done (tip :: tips))) next back]
      rw [sl_chain_origin_erases]
      simp only [Oracle.chains,next,bind_assoc]

end Shrincs.Security.ROM.FirstHidden
