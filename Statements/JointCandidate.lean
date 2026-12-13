import Statements.ProfileJointTight
import Statements.FirstHitCandidate

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option exponentiation.threshold 512

/-- The single joint-stop target, charged for both first-hit and fresh
    residual events, fits one bit below the published per-term exponent in
    each Bitcoin profile. This checks arithmetic only; the joint-stop event
    bound is open. -/
theorem proposed_joint_stop_fits_profiles
    (shape : TreeShape) (use : Profiles.Usage) :
    let q := (Profiles.certificate shape use).1
    let bits := (Profiles.certificate shape use).2
    let J := proposedFirstHitAllowance shape use
    (J + (2^128 + J) + 2^128 +
      q*q*(2^128 + forestFiber (Profiles.budget use).stateless)) *
        2^(bits - 1) < 2^256 := by
  cases shape <;> cases use <;> decide

/-- Sharing the joint-stop charge once preserves the published per-term
    exponent for every profile that permits stateless signing. -/
theorem proposed_joint_stop_tight_fits_stateless_profiles
    (shape : TreeShape) (use : Profiles.Usage)
    (nonStateful : use ≠ .statefulOnly) :
    let q := (Profiles.certificate shape use).1
    let bits := (Profiles.certificate shape use).2
    let J := proposedFirstHitAllowance shape use
    (J + 2 * 2^128 +
      q*q*(2^128 + forestFiber (Profiles.budget use).stateless)) *
        2^bits < 2^256 := by
  cases shape <;> cases use <;> simp_all <;> decide

/-- The two stateful-only totals fit one bit below their published per-term
    exponent under the current proposed joint-stop allowance. -/
theorem proposed_joint_stop_tight_fits_stateful_profiles
    (shape : TreeShape) :
    let use := Profiles.Usage.statefulOnly
    let q := (Profiles.certificate shape use).1
    let bits := (Profiles.certificate shape use).2
    let J := proposedFirstHitAllowance shape use
    (J + 2 * 2^128 +
      q*q*(2^128 + forestFiber (Profiles.budget use).stateless)) *
        2^(bits - 1) < 2^256 := by
  cases shape <;> decide

end Shrincs.Security.ROM.FirstHidden
