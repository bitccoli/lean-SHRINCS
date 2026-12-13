import Proofs.JointEventUnion
import Statements.ReleasedProfile

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] Machine.adversary game domain

/-- A single joint-stop numerator covers the disjoint first-hit and fresh
    residual events. The released residual contributes a second zero-seed
    allowance. -/
theorem stopped_ensemble_of_joint_stop [HashSemantics]
    (l : Layout) (b : Budget) (A : Adversary n)
    (q J : Nat) (depth : l.depth = 8)
    (joint : (jointWorlds n q).countP
      (winningJointStopWorld l b A) * domain.length ≤
      total n q * J) :
    forgery l b A q * domain.length ≤
      total n q *
        (J + 2 * 2^128 + q*q*(2^128 + forestFiber b.stateless)) := by
  let ws := jointWorlds n q
  let first : Trial n → Bool := fun w =>
    won l b A w.1 w.2.1 w.2.2 &&
      actualHit l b A w.1 w.2.1 w.2.2
  let fresh := freshResidual l b A
  let released := releasedResidual l b A
  have split := no_hit_residual_count l b A ws
  have both := winning_hit_fresh_joint_bound l b A q J depth joint
  have releasedBound := releasedResidual_bound l b A q
  have base := stopped_ensemble l b A q
  dsimp only at base
  calc
    forgery l b A q * domain.length ≤
        (ws.countP first + ws.countP (noHitOperand l b A)) *
          domain.length +
          total n q * (q*q*(2^128 + forestFiber b.stateless)) := base
    _ ≤ (ws.countP first + (ws.countP fresh + ws.countP released)) *
          domain.length +
          total n q * (q*q*(2^128 + forestFiber b.stateless)) := by
        apply Nat.add_le_add_right
        exact Nat.mul_le_mul_right _ (Nat.add_le_add_left split _)
    _ = (ws.countP first + ws.countP fresh) * domain.length +
          ws.countP released * domain.length +
          total n q * (q*q*(2^128 + forestFiber b.stateless)) := by
        simp only [Nat.add_assoc,Nat.add_mul]
    _ ≤ total n q * (2^128 + J) + total n q * 2^128 +
          total n q * (q*q*(2^128 + forestFiber b.stateless)) := by
        exact Nat.add_le_add
          (Nat.add_le_add both releasedBound) (Nat.le_refl _)
    _ = total n q *
          (J + 2 * 2^128 + q*q*(2^128 + forestFiber b.stateless)) := by
        simp only [show (2:Nat) * 2^128 = 2^128 + 2^128 by omega,
          Nat.mul_add]
        ac_rfl

/-- Conditional Bitcoin profile theorem with one joint-stop allowance.
    The probability bound on that event and the SHA transfer remain explicit. -/
theorem bitcoin_profile_of_joint_stop_tight
    (shape : TreeShape) (use : Profiles.Usage)
    (coins : Nat) (code : List Machine.Op)
    (J slack : Nat)
    (joint :
      (jointWorlds coins (Profiles.certificate shape use).1).countP
        (winningJointStopWorld (Profiles.layout shape)
          (Profiles.budget use)
          (Machine.adversary (n := coins) code Profiles.limits)) *
          domain.length ≤
        total coins (Profiles.certificate shape use).1 * J)
    (sha : SHAComparison (Profiles.layout shape) (Profiles.budget use)
      code Profiles.limits coins slack) :
    let l := Profiles.layout shape
    let b := Profiles.budget use
    let q := (Profiles.certificate shape use).1
    winsCount l b (Machine.adversary (n := coins) code Profiles.limits) * 2^256 ≤
      samples coins *
        (J + 2 * 2^128 +
          q*q*(2^128 + forestFiber b.stateless) + slack) := by
  let l := Profiles.layout shape
  let b := Profiles.budget use
  let q := (Profiles.certificate shape use).1
  let A := Machine.adversary (n := coins) code Profiles.limits
  have depth : l.depth = 8 := by cases shape <;> decide
  have cap : Work.drawCap l b = q := by
    cases shape <;> cases use <;> decide
  have rom := stopped_ensemble_of_joint_stop l b A q J depth joint
  have sha' : winsCount l b A * domain.length^q * domain.length ≤
      forgery l b A q * domain.length + total coins q * slack := by
    change winsCount l b A * domain.length^(Work.drawCap l b) *
      domain.length ≤ forgery l b A (Work.drawCap l b) *
      domain.length + total coins (Work.drawCap l b) * slack at sha
    rw [cap] at sha
    exact sha
  have both := Nat.le_trans sha' (Nat.add_le_add_right rom _)
  have pos : 0 < domain.length^q := Nat.pow_pos (by rw [domain_length]; decide)
  apply Nat.le_of_mul_le_mul_right (c := domain.length^q) _ pos
  rw [← domain_length]
  rw [Nat.mul_right_comm _ domain.length]
  refine Nat.le_trans both (Nat.le_of_eq ?_)
  rw [← Nat.mul_add,total]
  exact Nat.mul_right_comm _ _ _

end Shrincs.Security.ROM.FirstHidden
