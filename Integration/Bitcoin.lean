import Scheme.BitcoinWallet

open Shrincs

private def read (p : String) := IO.FS.readBinFile p

private def unwrap (result : Except Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error err => throw (IO.userError (reprStr err))

private def writeBytes (result : Except Error Bytes) : IO UInt32 := do
  let bytes ← unwrap result
  (← IO.getStdout).write ⟨bytes.toArray⟩
  return 0

private def signStateless (msg ctx sk : String) (rand : Option String) : IO UInt32 := do
  let randomness ← rand.mapM fun path => do
    unwrap (sized 16 (← read path).data.toList)
  writeBytes (Shrincs.sign (← read msg).data.toList (← read ctx).data.toList
    (← read sk).data.toList none randomness)

/-- Binary files are opaque. No text or integer conversion is applied to a
    message, context, public key, or signature. Verification returns 0/1. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["keygen",entropy,layout] =>
    writeBytes ((Shrincs.keygen (← read entropy).data.toList (← read layout).data.toList).map Prod.fst)
  | ["import-key",key] =>
    writeBytes ((Shrincs.importKey (← read key).data.toList).map (·.publicKey.bytes))
  | ["verify",msg,sig,ctx,pk] =>
    return if BitcoinWallet.verify (← read msg) (← read sig) (← read ctx) (← read pk) then 0 else 1
  | ["sign-committed",msg,ctx,sk,before,after] =>
    let some b := before.toNat? | throw (IO.userError "invalid initial counter")
    let some a := after.toNat? | throw (IO.userError "invalid final counter")
    writeBytes (BitcoinWallet.signCommitted (← read msg).data.toList (← read ctx).data.toList
      (← read sk).data.toList b a)
  | ["sign-stateless",msg,ctx,sk] => signStateless msg ctx sk none
  | ["sign-stateless",msg,ctx,sk,rand] => signStateless msg ctx sk (some rand)
  | _ => throw (IO.userError
      "expected keygen ENTROPY LAYOUT, import-key SK, verify MSG SIG CTX PK, sign-committed MSG CTX SK BEFORE AFTER, or sign-stateless MSG CTX SK [RAND]")

