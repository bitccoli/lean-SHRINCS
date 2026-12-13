import Proofs.ZeroSeedMass
import Statements.StoppedClassical
import Proofs.ResidualSplit
import Statements.ProfileResidual

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace Grinding
set_option exponentiation.threshold 512
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
attribute [local irreducible] Machine.adversary game domain

private theorem count_first_product (xs : List α) (ys : List β)
    (P : α → Bool) :
    (xs.flatMap fun x => ys.map (x,·)).countP (fun pair => P pair.1) =
      xs.countP P * ys.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.flatMap_cons,List.countP_append,List.countP_map,
        List.countP_cons]
      cases h : P x <;> simp [Function.comp_def,h,ih,Nat.succ_mul,
        Nat.add_comm]

/-- The exceptional all-zero public seed contributes at most 2^-128 over
    the joint key, adversary-coin, and ideal-oracle tape ensemble. -/
theorem zero_public_seed_joint (layout : Layout) (coins q : Nat)
    [HashSemantics] :
    (jointWorlds coins q).countP (fun w =>
      decide ((keyFromTape layout w.1).publicKey.seed.val =
        List.replicate 16 0)) * 2^128 ≤ total coins q := by
  let P : Fin (2^384) → Bool := fun e =>
    decide ((keyFromTape layout e).publicKey.seed.val = List.replicate 16 0)
  have count : (jointWorlds coins q).countP (fun w => P w.1) =
      (List.finRange (2^384)).countP P * coins * domain.length^q := by
    simp only [jointWorlds,List.countP_map,Function.comp_def]
    change ((tapes coins).flatMap fun er =>
      (draws domain q).map (er,·)).countP
        (fun pair => P pair.1.1) = _
    rw [count_first_product (tapes coins) (draws domain q)
      (fun er : Fin (2^384) × Fin coins => P er.1)]
    change ((List.finRange (2^384)).flatMap fun e =>
      (List.finRange coins).map (e,·)).countP (fun pair => P pair.1) *
        (draws domain q).length = _
    rw [count_first_product (List.finRange (2^384))
      (List.finRange coins) P,List.length_finRange,draws_length]
  change (jointWorlds coins q).countP (fun w => P w.1) * 2^128 ≤
    total coins q
  rw [count,total,samples,domain_length]
  have small : (List.finRange (2^384)).countP P ≤ 2^256 :=
    zero_public_seed_count layout
  have scaled := Nat.mul_le_mul_right (coins * (2^256)^q * 2^128) small
  have pow : (2:Nat)^256 * 2^128 = 2^384 := by decide
  calc
    (List.finRange (2^384)).countP P * coins * (2^256)^q * 2^128 =
        (List.finRange (2^384)).countP P *
          (coins * (2^256)^q * 2^128) := by
            simp only [Nat.mul_assoc]
    _ ≤ 2^256 * (coins * (2^256)^q * 2^128) := scaled
    _ = 2^384 * coins * (2^256)^q := by
      calc
        _ = (2^256 * 2^128) * coins * (2^256)^q := by
          simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        _ = 2^384 * coins * (2^256)^q := by rw [pow]

/-- If the structural released-operand argument rules out every nonzero
    public seed, the remaining exceptional worlds cost exactly a 2^-128
    key-entropy allowance in the profile's `rho` numerator. -/
theorem event_residual_of_zero_seed [HashSemantics]
    (l : Layout) (coins q : Nat) (P : Trial coins → Bool)
    (onlyZero : ∀ w ∈ jointWorlds coins q,
      P w = true →
        (keyFromTape l w.1).publicKey.seed.val = List.replicate 16 0) :
    (jointWorlds coins q).countP P * domain.length ≤
      total coins q * 2^128 := by
  have sub : (jointWorlds coins q).countP P ≤
      (jointWorlds coins q).countP (fun w =>
        decide ((keyFromTape l w.1).publicKey.seed.val =
          List.replicate 16 0)) := by
    apply List.countP_mono_left
    intro w mem h
    exact decide_eq_true (onlyZero w mem h)
  have seed := zero_public_seed_joint l coins q
  have scaled := Nat.mul_le_mul_right (2^128) seed
  rw [domain_length]
  calc
    (jointWorlds coins q).countP P * 2^256 ≤
        (jointWorlds coins q).countP (fun w =>
          decide ((keyFromTape l w.1).publicKey.seed.val =
            List.replicate 16 0)) * 2^256 :=
      Nat.mul_le_mul_right (2^256) sub
    _ = ((jointWorlds coins q).countP (fun w =>
          decide ((keyFromTape l w.1).publicKey.seed.val =
            List.replicate 16 0)) * 2^128) * 2^128 := by
      have pow : (2:Nat)^128 * 2^128 = 2^256 := by decide
      rw [Nat.mul_assoc,pow]
    _ ≤ total coins q * 2^128 := scaled

/-- A released-operand residual can only survive at the zero public seed. -/
theorem released_residual_of_zero_seed [HashSemantics]
    (l : Layout) (b : Budget) (A : Adversary n) (q : Nat)
    (onlyZero : ∀ w ∈ jointWorlds n q,
      releasedResidual l b A w = true →
        (keyFromTape l w.1).publicKey.seed.val = List.replicate 16 0) :
    (jointWorlds n q).countP (releasedResidual l b A) * domain.length ≤
      total n q * 2^128 :=
  event_residual_of_zero_seed l n q (releasedResidual l b A) onlyZero

end Shrincs.Security.ROM.FirstHidden
