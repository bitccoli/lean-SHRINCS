import Tests.StatefulVectors
import Proofs.StatefulCorrectness
import Proofs.Wallet

namespace Shrincs.Tests.Phase3
open StatefulVectors

private def agrees (msg ctx key : Bytes) (q : UInt64) (expected : Bytes) : Bool :=
  (signStatefulBytes msg ctx key (some q)).toOption == some expected

#guard agrees uxMessage uxContext uxSecret 8 uxSig
#guard agrees uxMessage uxContext uxSecret 9 uxLastSig
#guard agrees bxMessage bxContext bxSecret 5 bxSig
#guard agrees bxMessage bxContext bxSecret 7 bxLastSig

private def failedWith (r : Except Error Bytes) (e : Error) : Bool :=
  match r with | .error x => x == e | _ => false

#guard failedWith (signStatefulBytes uxMessage uxContext uxSecret (some 10)) .statefulUnavailable
#guard failedWith (signStatefulBytes bxMessage bxContext bxSecret none) .statefulUnavailable
#guard failedWith (signStatefulBytes [] [] (bxSecret.set 65 65) (some 0)) .invalidFxmssStructure
#guard failedWith (signStatefulBytes [] [] (uxSecret.set 65 0) none) .invalidFxmssStructure

-- Compare independently derived roots against the roots stored by the BIP key generator.
private def consistent (bytes : Bytes) : Bool :=
  match StatefulSecretKey.parse bytes with
  | .ok k => k.treeRoot.val == k.publicKey.sfRoot.val
  | .error _ => false
#guard consistent uxSecret
#guard consistent bxSecret

#guard (WotsC.grind (fun _ => none) 0 65536).isNone
#guard (WotsC.grind (fun c => if c == 65535 then some [] else none) 0 65536) == some (65535, [])
#guard (WotsC.grind (fun c => if c >= 1 then some [] else none) 0 65536) == some (1, [])

private def bx64 : Layout := ⟨.bx, 64, by decide, by decide⟩
private def ux255 : Layout := ⟨.ux, 255, by decide, by decide⟩
#guard bx64.capacity == 2^64
#guard (Wallet.reserve bx64 (.ready 0xffffffffffffffff)).1 == .sealed
#guard ((Wallet.reserve bx64 (.ready 0xffffffffffffffff)).2.map (·.leaf)) ==
  some ⟨64, 0xffffffffffffffff⟩
#guard ((Wallet.reservations ux255 (.ready 254) [.reserveSlot, .restart, .reserveSlot, .reserveSlot])
  |>.map (·.leaf)) == [⟨255, 1⟩, ⟨255, 0⟩]
#guard (Wallet.reservations ux255 (.ready 0) [.loseState, .restart, .reserveSlot]).isEmpty

-- An error after reservation still advances the durable state.
private def commitsOnError : Bool := Id.run do
  let .ok k := StatefulSecretKey.parse bxSecret | return false
  let transact := fun (update : Wallet.Durable → Wallet.Durable × Option Wallet.Reservation)
    (s : Wallet.Durable) => (update s).swap
  let (result, next) := (Wallet.attempt (m := StateM Wallet.Durable) k transact
    [] (List.replicate 256 0)).run (.ready 5)
  return failedWith result .contextTooLong && next == .ready 6
#guard commitsOnError

end Shrincs.Tests.Phase3
