import Scheme.Hybrid

open Shrincs

private def readBytes (p : System.FilePath) : IO Bytes := do
  return (← IO.FS.readBinFile p).data.toList

private def writeBytes (p : System.FilePath) (b : Bytes) : IO Unit :=
  IO.FS.writeBinFile p ⟨b.toArray⟩

private def requireOk (r : Except Shrincs.Error α) : IO α :=
  match r with
  | .ok a => pure a
  | .error err => throw (IO.userError (reprStr err))

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixture directory")
  let d := System.FilePath.mk dir
  let msg ← readBytes (d / "message")
  let ctx ← readBytes (d / "context")
  let entropy ← readBytes (d / "entropy")
  let (sk, pk) ← requireOk (keygen entropy [0, 2])
  unless sk == (← readBytes (d / "sk")) && pk == (← readBytes (d / "pk")) do
    throw (IO.userError "key generation differs from the reference")
  let _ ← requireOk (importKey sk)
  if (importKey (sk.modify 48 (· ^^^ 1))).isOk || (importKey (sk.modify 66 (· ^^^ 1))).isOk then
    throw (IO.userError "accepted inconsistent imported root")
  let rand ← requireOk (sized 16 (← readBytes (d / "randomness")))
  for (name, counter, randomness) in
      ([("stateful", some 0, some rand), ("deterministic", none, none),
        ("randomized", some 3, some rand)] : List (String × Option UInt64 × Option Node)) do
    let reference ← readBytes (d / (name ++ ".python"))
    unless verify msg reference ctx pk do throw (IO.userError s!"rejected Python {name}")
    let sig ← requireOk (sign msg ctx sk counter randomness)
    unless sig == reference do throw (IO.userError s!"signature mismatch for {name}")
    writeBytes (d / (name ++ ".lean")) sig
    IO.println s!"Matched Python {name}: {sig.length} bytes"
