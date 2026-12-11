import Model.Wallet
import Scheme.Hybrid

namespace Shrincs.BitcoinWallet

/-- Bitcoin integration boundary. The actual node or external signer supplies
    the precomputed message, context, signature and 48-byte public key. -/
def verify (msg sig ctx pk : ByteArray) : Bool :=
  Shrincs.verify msg.data.toList sig.data.toList ctx.data.toList pk.data.toList

/-- Read a monotonic hardware counter before and after one acknowledged
    increment. An intervening increment burns the attempt. Reject wraparound. -/
def ticket (before after : Nat) : Option UInt64 :=
  if before + 1 = after ∧ after < 2^64 then some before.toUInt64 else none

def signCommitted (msg ctx sk : Bytes) (before after : Nat) : Except Error Bytes := do
  let some q := ticket before after | throw .statefulUnavailable
  let key ← StatefulSecretKey.parse sk
  signStateful msg ctx key q

end Shrincs.BitcoinWallet
