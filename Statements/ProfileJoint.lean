import Proofs.FreshJointStop
import Statements.ReleasedProfile
import Proofs.WinningSeedQueries

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

/-- Both the first-hit and fresh-residual allowances can be charged to one
    winning joint-stop event. -/
theorem winning_hit_implies_joint_stop
    (l : Layout) (b : Budget) (A : Adversary n) (w : Trial n)
    (hit : won l b A w.1 w.2.1 w.2.2 &&
      actualHit l b A w.1 w.2.1 w.2.2 = true) :
    winningJointStopWorld l b A w = true := by
  rcases Bool.and_eq_true_iff.mp hit with ⟨win,first⟩
  obtain ⟨pk,t,x,tr,last,run⟩ := winning_sample_exists win
  letI : HashSemantics := world last
  have stoppedHit : isHit (stopped false
      (released pk (bitcoinSchedule l b A w.1 w.2.1))
      (game l b A w.1 w.2.1) ⟨[],w.2.2⟩ []) = true := by
    simp only [actualHit,run,Option.any_some] at first
    rw [← agreement]
    exact first
  have joint := stopped_hit_implies_joint_stop
    (released pk (bitcoinSchedule l b A w.1 w.2.1))
    (game l b A w.1 w.2.1) ⟨[],w.2.2⟩ [] stoppedHit
  exact Bool.and_eq_true_iff.mpr
    ⟨win,by simpa only [jointStopWorld,run,Option.any_some] using joint⟩

theorem winning_hit_joint_stop_count
    (l : Layout) (b : Budget) (A : Adversary n) (q : Nat) :
    (jointWorlds n q).countP (fun w =>
      won l b A w.1 w.2.1 w.2.2 &&
        actualHit l b A w.1 w.2.1 w.2.2) ≤
      (jointWorlds n q).countP (winningJointStopWorld l b A) := by
  apply List.countP_mono_left
  intro w _ hit
  exact winning_hit_implies_joint_stop l b A w hit

/-- One numerical joint-stop certificate closes both remaining classical
    ideal-oracle premises for any depth-eight Bitcoin usage profile. The
    concrete SHA comparison remains explicit. -/
theorem bitcoin_profile_of_joint_stop
    (shape : TreeShape) (use : Profiles.Usage)
    (coins : Nat) (code : List Machine.Op)
    (J slack : Nat)
    (jointBound :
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
        (J + (2^128 + J) + 2^128 +
          q*q*(2^128 + forestFiber b.stateless) + slack) := by
  let l := Profiles.layout shape
  let b := Profiles.budget use
  let q := (Profiles.certificate shape use).1
  let A := Machine.adversary (n := coins) code Profiles.limits
  have depth : l.depth = 8 := by
    cases shape <;> decide
  have firstHit :
      (jointWorlds coins q).countP
        (fun w => won l b A w.1 w.2.1 w.2.2 &&
          actualHit l b A w.1 w.2.1 w.2.2) * domain.length ≤
      total coins q * J := by
    calc
      _ ≤ (jointWorlds coins q).countP (winningJointStopWorld l b A) *
          domain.length := Nat.mul_le_mul_right domain.length
            (winning_hit_joint_stop_count l b A q)
      _ ≤ total coins q * J := jointBound
  have fresh :
      (jointWorlds coins q).countP (freshResidual l b A) * domain.length ≤
        total coins q * (2^128 + J) := by
    have bound := fresh_residual_joint_stop_bound l b A q depth
    rw [Nat.mul_add]
    exact Nat.le_trans bound (Nat.add_le_add_left jointBound _)
  exact bitcoin_profile_released_closed shape use coins code J
    (2^128 + J) slack firstHit fresh sha

end Shrincs.Security.ROM.FirstHidden
