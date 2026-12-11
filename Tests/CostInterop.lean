import Statements.VerificationCost

open Shrincs

private def readFile (p : System.FilePath) : IO Bytes := do
  return (← IO.FS.readBinFile p).data.toList

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a fixture directory")
  let d := System.FilePath.mk dir
  let msg ← readFile (d / "message")
  let pk ← readFile (d / "pk")
  let f := 18 + msg.length
  let limits := [Cost.sfFull .cached f 1, Cost.sfFull .cached f 255,
    Cost.slWork .cached f 225, Cost.slWork .cached f 2550]
  unless String.intercalate " " (limits.map toString) == (← IO.FS.readFile (d / "limits")) do
    throw (IO.userError "Lean cost bounds differ from the pinned BIP")
  for row in (← IO.FS.readFile (d / "cases")).splitOn "\n" do
    let name := (row.splitOn " ").head!
    let sig ← readFile (d / name)
    let (ok, cached) := Cost.verify .cached msg sig [] pk
    let (coldOk, cold) := Cost.verify .cold msg sig [] pk
    unless coldOk == ok && ok == verify msg sig [] pk && s!"{name} {ok} {cached} {cold}" == row do
      throw (IO.userError s!"expected {row}, got {ok} {cached} {cold}")
    IO.println s!"{name}: {ok}, cached {cached}, cold {cold}"
