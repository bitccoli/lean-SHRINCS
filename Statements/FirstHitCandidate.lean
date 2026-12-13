import Proofs.WinningSeedQueries
import Statements.BitcoinProfiles

namespace Shrincs.Security.ROM.FirstHidden
open Shared

set_option exponentiation.threshold 512

/-- Proposed first-hidden-query allowance after the still-open predecessor
    classification: one zero-public-seed term, two secret-word searches, and
    one aligned-chunk search per private oracle draw. This is an arithmetic
    target, not a proved bound on the actual first-hit event. -/
def proposedFirstHitAllowance (shape : TreeShape)
    (use : Profiles.Usage) : Nat :=
  (1 + 2 * 65536 + (Profiles.certificate shape use).1 * 262144) * 2^128

/-- The target allowance fits every published Bitcoin profile's first-hit
    exponent. The probabilistic source and coupling lemmas remain necessary. -/
theorem proposed_first_hit_fits_profiles (shape : TreeShape)
    (use : Profiles.Usage) :
    proposedFirstHitAllowance shape use *
      2^(Profiles.certificate shape use).2 < 2^256 := by
  cases shape <;> cases use <;> decide

end Shrincs.Security.ROM.FirstHidden
