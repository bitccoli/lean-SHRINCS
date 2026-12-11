import Proofs.ResidualSplit
import Statements.ProfileStopped

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace
set_option exponentiation.threshold 512

/-- Assemble separate fresh-prequery and released-operand allowances into the
    exact no-hit residual premise used by the classical profile theorem. -/
theorem residual_of_split (l : Layout) (b : Budget) (A : Adversary n)
    (q rhoFresh rhoReleased : Nat)
    (fresh : (jointWorlds n q).countP (freshResidual l b A) * domain.length ≤
      total n q * rhoFresh)
    (released : (jointWorlds n q).countP (releasedResidual l b A) * domain.length ≤
      total n q * rhoReleased) :
    (jointWorlds n q).countP (noHitOperand l b A) * domain.length ≤
      total n q * (rhoFresh + rhoReleased) := by
  have split := no_hit_residual_count l b A (jointWorlds n q)
  calc
    (jointWorlds n q).countP (noHitOperand l b A) * domain.length ≤
        ((jointWorlds n q).countP (freshResidual l b A) +
          (jointWorlds n q).countP (releasedResidual l b A)) * domain.length :=
      Nat.mul_le_mul_right domain.length split
    _ = (jointWorlds n q).countP (freshResidual l b A) * domain.length +
        (jointWorlds n q).countP (releasedResidual l b A) * domain.length :=
      Nat.add_mul ..
    _ ≤ total n q * rhoFresh + total n q * rhoReleased :=
      Nat.add_le_add fresh released
    _ = total n q * (rhoFresh + rhoReleased) := (Nat.mul_add ..).symm

/-- Classical ideal-oracle bound with the no-hit residual separated into its
    two causal cases. The first-hit premise is the remaining Phase 11 input. -/
theorem profile_stopped_bound_split (l : Layout) (b : Budget)
    (A : Adversary n) (H rhoFresh rhoReleased : Nat)
    (firstHit : (jointWorlds n (Work.drawCap l b)).countP
        (fun w => won l b A w.1 w.2.1 w.2.2 && actualHit l b A w.1 w.2.1 w.2.2) *
          domain.length ≤ total n (Work.drawCap l b) * H)
    (fresh : (jointWorlds n (Work.drawCap l b)).countP
        (freshResidual l b A) * domain.length ≤
          total n (Work.drawCap l b) * rhoFresh)
    (released : (jointWorlds n (Work.drawCap l b)).countP
        (releasedResidual l b A) * domain.length ≤
          total n (Work.drawCap l b) * rhoReleased) :
    forgery l b A (Work.drawCap l b) * domain.length ≤
      total n (Work.drawCap l b) *
        (H + rhoFresh + rhoReleased +
          Work.drawCap l b * Work.drawCap l b *
            (2^128 + forestFiber b.stateless)) := by
  have residual := residual_of_split l b A (Work.drawCap l b)
    rhoFresh rhoReleased fresh released
  have bound := profile_stopped_bound_direct l b A H
    (rhoFresh+rhoReleased) firstHit residual
  simpa only [Nat.add_assoc] using bound

/-- All fourteen depth-eight Bitcoin profiles inherit the same two-residual
    decomposition. SHA-256 comparison remains the explicit transfer premise. -/
theorem bitcoin_stopped_profile_split (shape : TreeShape)
    (use : Profiles.Usage) (coins : Nat) (code : List Machine.Op)
    (H rhoFresh rhoReleased slack : Nat)
    (firstHit : (jointWorlds coins (Profiles.certificate shape use).1).countP
      (fun w =>
        won (Profiles.layout shape) (Profiles.budget use)
          (Machine.adversary (n := coins) code Profiles.limits) w.1 w.2.1 w.2.2 &&
        actualHit (Profiles.layout shape) (Profiles.budget use)
          (Machine.adversary (n := coins) code Profiles.limits) w.1 w.2.1 w.2.2) *
        domain.length ≤ total coins (Profiles.certificate shape use).1 * H)
    (fresh : (jointWorlds coins (Profiles.certificate shape use).1).countP
      (freshResidual (Profiles.layout shape) (Profiles.budget use)
        (Machine.adversary (n := coins) code Profiles.limits)) * domain.length ≤
        total coins (Profiles.certificate shape use).1 * rhoFresh)
    (released : (jointWorlds coins (Profiles.certificate shape use).1).countP
      (releasedResidual (Profiles.layout shape) (Profiles.budget use)
        (Machine.adversary (n := coins) code Profiles.limits)) * domain.length ≤
        total coins (Profiles.certificate shape use).1 * rhoReleased)
    (sha : SHAComparison (Profiles.layout shape) (Profiles.budget use)
      code Profiles.limits coins slack) :
    let l := Profiles.layout shape
    let b := Profiles.budget use
    let q := (Profiles.certificate shape use).1
    winsCount l b (Machine.adversary (n := coins) code Profiles.limits) * 2^256 ≤
      samples coins *
        (H + rhoFresh + rhoReleased +
          q*q*(2^128 + forestFiber b.stateless) + slack) := by
  have residual := residual_of_split (Profiles.layout shape)
    (Profiles.budget use)
    (Machine.adversary (n := coins) code Profiles.limits)
    (Profiles.certificate shape use).1 rhoFresh rhoReleased fresh released
  have bound := bitcoin_stopped_profile_direct shape use coins code H
    (rhoFresh+rhoReleased) slack firstHit residual sha
  simpa only [Nat.add_assoc] using bound

end Shrincs.Security.ROM.FirstHidden
