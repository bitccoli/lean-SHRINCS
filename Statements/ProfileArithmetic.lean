import Statements.ProfileFinal

namespace Shrincs.Security.ROM.FirstHidden
open Shared

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Bits supported by the enlarged arithmetic allowance for each profile. -/
def jointProfileBitsFull : TreeShape → Profiles.Usage → Nat
  | .ux, .statefulOnly => 87
  | .bx, .statefulOnly => 86
  | .ux, .statelessOnly => 83
  | .bx, .statelessOnly => 83
  | .ux, .mixed => 83
  | .bx, .mixed => 83
  | .ux, .secondStateless => 57
  | .bx, .secondStateless => 57
  | .ux, .thirdStateless => 43
  | .bx, .thirdStateless => 43
  | .ux, .fourthStateless => 31
  | .bx, .fourthStateless => 31
  | .ux, .ninthStateless => 16
  | .bx, .ninthStateless => 16

theorem jointProfileBitsFull_valid (shape : TreeShape) (use : Profiles.Usage) :
    let b := Profiles.budget use
    let q := (Profiles.certificate shape use).1
    let J := jointStopAllowanceFull b q
    (J + (2^128 + J) + 2^128 + q * q * (2^128 + forestFiber b.stateless)) *
      2^(jointProfileBitsFull shape use) < 2^256 := by
  cases shape <;> cases use <;> decide

end Shrincs.Security.ROM.FirstHidden
