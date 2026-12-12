import Proofs.Address
import Proofs.SeedHmacCoupling
import Proofs.IssuedWallet

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Equality of stateful HMAC inner inputs forces equality of the encoded
    leaf position, even when the framed messages differ. -/
theorem sf_hmac_inner_position_injective (prf seed : Node)
    (p q : Position) (f g : Bytes)
    (same :
      (prf.val ++ List.replicate 48 255).map (· ^^^ 0x36) ++
        (seed.val ++ p.bytes ++ f) =
      (prf.val ++ List.replicate 48 255).map (· ^^^ 0x36) ++
        (seed.val ++ q.bytes ++ g)) :
    p = q := by
  have payload := List.append_cancel_left same
  have leafPayload : p.bytes ++ f = q.bytes ++ g := by
    exact List.append_cancel_left (by simpa only [List.append_assoc] using payload)
  have suffixLengths : f.length = g.length := by
    have lengths := congrArg List.length leafPayload
    simp only [List.length_append] at lengths
    have hp : p.bytes.length = 9 := by
      simp [Position.bytes,LeanSVM.Sha256.u64ToBeBytes]
    have hq : q.bytes.length = 9 := by
      simp [Position.bytes,LeanSVM.Sha256.u64ToBeBytes]
    omega
  have bytes := (List.append_inj' leafPayload suffixLengths).1
  exact Shrincs.position_inj p q bytes

/-- Equal full 256-bit replies to two distinct stateful HMAC inner inputs
    are precisely a raw-oracle collision in the actual trace. -/
theorem sf_hmac_inner_collision_of_equal_reply
    (prf seed : Node) (p q : Position) (f g : Bytes)
    (different : p ≠ q) (d : Digest) (tr : Trace)
    (left : ⟨.signing,
      (prf.val ++ List.replicate 48 255).map (· ^^^ 0x36) ++
        (seed.val ++ p.bytes ++ f),d⟩ ∈ tr)
    (right : ⟨.signing,
      (prf.val ++ List.replicate 48 255).map (· ^^^ 0x36) ++
        (seed.val ++ q.bytes ++ g),d⟩ ∈ tr) :
    TraceConflict id tr := by
  refine ⟨_,left,_,right,?_,rfl⟩
  intro same
  exact different (sf_hmac_inner_position_injective prf seed p q f g same)

end Shrincs.Security.ROM.FirstHidden
