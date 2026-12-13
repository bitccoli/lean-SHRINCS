import Statements.ProfileJoint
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

end Shrincs.Security.ROM.FirstHidden
