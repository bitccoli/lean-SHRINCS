import Statements.ProfileJoint

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

private theorem countP_disjoint_cover {α : Type}
    (xs : List α) (p q r s : α → Bool)
    (disjoint : ∀ x, p x = true → q x = false)
    (cover : ∀ x, p x = true ∨ q x = true →
      r x = true ∨ s x = true) :
    xs.countP p + xs.countP q ≤ xs.countP r + xs.countP s := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have noBoth := disjoint x
      have covered := cover x
      simp only [List.countP_cons]
      cases hp : p x <;> cases hq : q x <;>
        cases hr : r x <;> cases hs : s x <;>
        simp_all <;> omega

/-- First-hit and fresh-residual events are disjoint, so one winning joint
    stop charge covers both. The all-zero public seed is the only exception. -/
theorem winning_hit_fresh_joint_union
    (l : Layout) (b : Budget) (A : Adversary n)
    (q : Nat) (depth : l.depth = 8) :
    let first := fun w : Trial n =>
      won l b A w.1 w.2.1 w.2.2 &&
        actualHit l b A w.1 w.2.1 w.2.2
    let zero := fun w : Trial n =>
      decide ((keyFromTape l w.1).publicKey.seed.val =
        List.replicate 16 0)
    (jointWorlds n q).countP first +
      (jointWorlds n q).countP (freshResidual l b A) ≤
      (jointWorlds n q).countP zero +
        (jointWorlds n q).countP (winningJointStopWorld l b A) := by
  intro first zero
  apply countP_disjoint_cover
  · intro w hit
    have yes := (Bool.and_eq_true_iff.mp hit).2
    cases h : freshResidual l b A w with
    | false => rfl
    | true =>
        simp only [freshResidual,Bool.and_eq_true,noHitOperand] at h
        have no := h.1.2
        rw [yes] at no
        cases no
  · intro w event
    rcases event with hit | fresh
    · exact Or.inr (winning_hit_implies_joint_stop l b A w hit)
    · rcases fresh_residual_zero_or_joint_stop l b A w depth fresh with
        z | stop
      · exact Or.inl (decide_eq_true z)
      · exact Or.inr (Bool.and_eq_true_iff.mpr
          ⟨fresh_residual_winning l b A w fresh,stop⟩)

/-- In the full ideal-oracle ensemble, the sum of first-hit and fresh
    residual numerators uses one joint-stop allowance, not two. -/
theorem winning_hit_fresh_joint_bound [HashSemantics]
    (l : Layout) (b : Budget) (A : Adversary n)
    (q J : Nat) (depth : l.depth = 8)
    (joint : (jointWorlds n q).countP
      (winningJointStopWorld l b A) * domain.length ≤
      total n q * J) :
    ((jointWorlds n q).countP (fun w =>
      won l b A w.1 w.2.1 w.2.2 &&
        actualHit l b A w.1 w.2.1 w.2.2) +
      (jointWorlds n q).countP (freshResidual l b A)) *
        domain.length ≤ total n q * (2^128 + J) := by
  let zero : Trial n → Bool := fun w =>
    decide ((keyFromTape l w.1).publicKey.seed.val =
      List.replicate 16 0)
  have union := winning_hit_fresh_joint_union l b A q depth
  have zeroBound : (jointWorlds n q).countP zero * domain.length ≤
      total n q * 2^128 := by
    apply event_residual_of_zero_seed l n q zero
    intro w _ h
    exact decide_eq_true_eq.mp h
  calc
    _ ≤ ((jointWorlds n q).countP zero +
      (jointWorlds n q).countP (winningJointStopWorld l b A)) *
      domain.length := Nat.mul_le_mul_right _ union
    _ = (jointWorlds n q).countP zero * domain.length +
      (jointWorlds n q).countP (winningJointStopWorld l b A) *
      domain.length := by rw [Nat.add_mul]
    _ ≤ total n q * 2^128 + total n q * J :=
      Nat.add_le_add zeroBound joint
    _ = total n q * (2^128 + J) := (Nat.mul_add ..).symm

end Shrincs.Security.ROM.FirstHidden
