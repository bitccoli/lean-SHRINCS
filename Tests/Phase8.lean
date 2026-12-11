import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Statements.BitcoinProfiles

namespace Shrincs.Tests.Phase8
open Security Shared ROM FirstHidden ForestCoverage.TwoDonor

private def draw (v : UInt8) : Digest := ⟨List.replicate 32 v,by simp⟩

private def exercise : Query Digest := do
  let _ ← query .direct [1]
  let _ ← query .signing [1]
  let _ ← query .signing [2]
  let _ ← query .verification [1]
  query .verification [2]

private def prefixCases : Bool := Id.run do
  let s : Table := ⟨[],[draw 1,draw 2]⟩
  let noneReleased := fun (_ : Trace) (_ : Bytes) => false
  let .hit prior .verification [2] := stopped true noneReleased exercise s [] | return false
  let .done d tr := stopped true (fun past a => past.length ≥ 4 && a == [2]) exercise s [] | return false
  let .exhausted short := stopped true noneReleased exercise ⟨[],[draw 1]⟩ [] | return false
  return prior.length == 4 && tr.length == 5 && d == draw 2 && short.length == 2

#guard prefixCases

private def encodeRows (ds : List Nat) (tree : Nat := 0) : Digest :=
  ⟨beBytes 17 (radixValue 8192 ds * 64) ++ beBytes 5 tree ++ List.replicate 10 0,by simp⟩

private def splitCoverage : Bool := Id.run do
  let a := encodeRows (List.replicate 10 0)
  let b := encodeRows (List.replicate 10 1)
  let d := encodeRows [0,1,0,1,0,1,0,1,0,1]
  let mask := [true,false,true,false,true,false,true,false,true,false]
  let otherSite := encodeRows (List.replicate 10 0) 1
  return DigestSpace.selected d != DigestSpace.selected a && DigestSpace.selected d != DigestSpace.selected b &&
    projection mask d == projection mask a && projection (mask.map (!·)) d == projection (mask.map (!·)) b &&
    projection mask d != projection mask otherSite

#guard splitCoverage
#guard [0,1,2,3].map forestFiber == [0,2^81,2^154,2^167]

run_elab
  let allowed := [`propext,`Quot.sound,`Classical.choice]
  for name in [``bitcoin_prefix,``until_hidden_bound,``agreement,``account,``released_iff,``two_donors,``mask_fiber,``total_weight,``mixed,
      ``enough_tape,``Profiles.query_accounting,``Profiles.bitcoin_profile] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase8
