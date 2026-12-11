import Proofs.BookSiteDeterministic
import Statements.ZeroSeedProfile

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] Machine.adversary game domain

/-- Every released residual in the actual ideal-oracle ensemble has the
    exceptional all-zero public seed, independent of the ambient hash model. -/
theorem releasedResidual_only_zero [HashSemantics]
    (l : Layout) (b : Budget) (A : Adversary n)
    (w : Trial n) (hit : releasedResidual l b A w = true) :
    (keyFromTape l w.1).publicKey.seed.val = List.replicate 16 0 := by
  rcases w with ⟨e,r,ds⟩
  simp only [releasedResidual,Bool.and_eq_true] at hit
  obtain ⟨_,residual⟩ := hit
  cases run : (game l b A e r).sample ⟨[],ds⟩ with
  | none => simp [run] at residual
  | some result =>
      obtain ⟨⟨pk,out⟩,tr,last⟩ := result
      cases out with
      | none => simp [run] at residual
      | some answer =>
          obtain ⟨t,x,ok⟩ := answer
          cases ok with
          | false => simp [run] at residual
          | true =>
              have release :
                  letI : HashSemantics := world last
                  ReleasedOperand pk t x tr last
                    (released pk (bitcoinSchedule l b A e r)) := by
                simpa only [run,Option.any_some,decide_eq_true_eq]
                  using residual
              have zero := released_operand_zero_seed run release
              have entropyZero : e.val % SeedRange = 0 := by
                letI : HashSemantics := world last
                have keyEq := sampled_game_public_key run
                rw [keyEq] at zero
                exact (zero_public_seed_iff l e).mp zero
              exact (zero_public_seed_iff l e).mpr entropyZero

/-- The released branch's exact numerator is at most `2^128`, or
    probability `2^-128`, for any Bitcoin layout, budget and adversary. -/
theorem releasedResidual_bound [HashSemantics]
    (l : Layout) (b : Budget) (A : Adversary n) (q : Nat) :
    (jointWorlds n q).countP (releasedResidual l b A) * domain.length ≤
      total n q * 2^128 := by
  apply released_residual_of_zero_seed l b A q
  intro w _ hit
  exact releasedResidual_only_zero l b A w hit

/-- Every depth-eight Bitcoin usage profile now uses the proved released
    allowance. Its only ideal-oracle numerical premises are first hit and
    fresh prequery; SHA comparison remains an explicit transfer assumption. -/
theorem bitcoin_profile_released_closed
    (shape : TreeShape) (use : Profiles.Usage)
    (coins : Nat) (code : List Machine.Op)
    (H rhoFresh slack : Nat)
    (firstHit : (jointWorlds coins
      (Profiles.certificate shape use).1).countP
      (fun w =>
        won (Profiles.layout shape) (Profiles.budget use)
          (Machine.adversary (n := coins) code Profiles.limits)
          w.1 w.2.1 w.2.2 &&
        actualHit (Profiles.layout shape) (Profiles.budget use)
          (Machine.adversary (n := coins) code Profiles.limits)
          w.1 w.2.1 w.2.2) * domain.length ≤
        total coins (Profiles.certificate shape use).1 * H)
    (fresh : (jointWorlds coins
      (Profiles.certificate shape use).1).countP
      (freshResidual (Profiles.layout shape) (Profiles.budget use)
        (Machine.adversary (n := coins) code Profiles.limits)) *
        domain.length ≤
        total coins (Profiles.certificate shape use).1 * rhoFresh)
    (sha : SHAComparison (Profiles.layout shape) (Profiles.budget use)
      code Profiles.limits coins slack) :
    let l := Profiles.layout shape
    let b := Profiles.budget use
    let q := (Profiles.certificate shape use).1
    winsCount l b (Machine.adversary (n := coins) code Profiles.limits) * 2^256 ≤
      samples coins *
        (H + rhoFresh + 2^128 +
          q*q*(2^128 + forestFiber b.stateless) + slack) := by
  exact bitcoin_stopped_profile_split shape use coins code H rhoFresh
    (2^128) slack firstHit fresh
    (releasedResidual_bound (Profiles.layout shape)
      (Profiles.budget use)
      (Machine.adversary (n := coins) code Profiles.limits)
      (Profiles.certificate shape use).1) sha

end Shrincs.Security.ROM.FirstHidden
