import Proofs.FreshStatefulProfile
import Statements.ReleasedProfile

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace

/-- Both depth-eight stateful-only Bitcoin profiles have proved fresh and
    released residual allowances. Their classical statement now depends only
    on the first-hidden-query bound and the explicit SHA comparison premise. -/
theorem bitcoin_stateful_only_residual_closed
    (shape : TreeShape) (coins : Nat) (code : List Machine.Op)
    (H slack : Nat)
    (firstHit : (jointWorlds coins
      (Profiles.certificate shape .statefulOnly).1).countP
      (fun w =>
        won (Profiles.layout shape) (Profiles.budget .statefulOnly)
          (Machine.adversary (n := coins) code Profiles.limits)
          w.1 w.2.1 w.2.2 &&
        actualHit (Profiles.layout shape) (Profiles.budget .statefulOnly)
          (Machine.adversary (n := coins) code Profiles.limits)
          w.1 w.2.1 w.2.2) * domain.length ≤
        total coins (Profiles.certificate shape .statefulOnly).1 * H)
    (sha : SHAComparison (Profiles.layout shape)
      (Profiles.budget .statefulOnly) code Profiles.limits coins slack) :
    let l := Profiles.layout shape
    let b := Profiles.budget .statefulOnly
    let q := (Profiles.certificate shape .statefulOnly).1
    winsCount l b (Machine.adversary (n := coins) code Profiles.limits) * 2^256 ≤
      samples coins *
        (H + 2^128 + 2^128 +
          q*q*(2^128 + forestFiber b.stateless) + slack) := by
  exact bitcoin_profile_released_closed shape .statefulOnly coins code
    H (2^128) slack firstHit
    (bitcoin_stateful_only_fresh_bound shape
      (Machine.adversary (n := coins) code Profiles.limits)
      (Profiles.certificate shape .statefulOnly).1) sha

end Shrincs.Security.ROM.FirstHidden
