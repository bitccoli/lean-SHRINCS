import Tests.StatefulVectors
import Proofs.Address
import Proofs.WotsC

namespace Shrincs.Tests.Phase2
open StatefulVectors

#guard verifyStateful uxMessage uxSig uxContext uxKey
#guard verifyStateful bxMessage bxSig bxContext bxKey

private def flip (input : Bytes) (i : Nat) : Bytes := input.modify i (· ^^^ 1)

private def checkEdit (msg sig ctx key : Bytes) (test : Field × Nat × Bool) : Bool :=
  let (field, i, expected) := test
  let actual := match field with
    | .sig => verifyStateful msg (flip sig i) ctx key
    | .key => verifyStateful msg sig ctx (flip key i)
    | .msg => verifyStateful (flip msg i) sig ctx key
    | .ctx => verifyStateful msg sig (flip ctx i) key
  actual == expected

#guard uxEdits.all (checkEdit uxMessage uxSig uxContext uxKey)
#guard bxEdits.all (checkEdit bxMessage bxSig bxContext bxKey)
#guard !verifyStateful uxMessage [] uxContext uxKey
#guard !verifyStateful uxMessage (255 :: uxSig.tail) uxContext uxKey
#guard !verifyStateful bxMessage bxSig (0 :: bxContext) bxKey
#guard !verifyStateful uxMessage uxSig uxContext (uxKey.drop 1)
#guard !verifyStateful uxMessage uxSig uxContext (0 :: uxKey)

private def checkParser (test : Nat × Nat × Int × Bool) : Bool := Id.run do
  let (depth, index, delta, expected) := test
  let width := (min depth 64 + 7) / 8
  let .ok indexBytes := toBytes width index | return false
  let bodyLen := (514 + 16 * (depth : Int) + delta).toNat
  let bytes := [(255 - depth).toUInt8] ++ List.replicate 16 (0 : UInt8) ++ indexBytes ++
    List.replicate bodyLen 0
  match parseStateful bytes with
  | none => return !expected
  | some sig =>
    return expected && sig.position.index.toNat == index && sig.position.height.toNat == 255 - depth &&
      sig.chains.length == 32 && sig.path.length == depth

#guard parserCases.all checkParser

-- The rightmost 64-bit index eventually shifts to zero in a 255-level path.
private def repeatedNode (byte : UInt8) : Node := ⟨List.replicate 16 byte, by simp⟩
#guard (Id.run (rootFromPath sha256 (repeatedNode 0) ⟨0, 0xffffffffffffffff⟩ deepLeaf
  ((List.range 255).map fun i => repeatedNode i.toUInt8))).val == deepRoot.val

private def addresses : List Bytes := Id.run do
  let p : Position := ⟨0x12, 0x0102030405060708⟩
  let k : UInt32 := 0x10203040
  let c : UInt32 := 0x11223344
  let s : UInt32 := 0xaabbccdd
  let sf : List StatefulRole := [.chain c s, .wotsPk, .tree, .prf 1 64 c, .grind]
  let sl : List StatelessRole := [.chain k c s, .wotsPk k, .xmss c s, .forsTree k c s,
    .forsRoots k, .wotsPrf k c, .forsPrf k s]
  return sf.map (addressBytes p) ++ sl.map (statelessAddressBytes p)

#guard addresses == addressCases

end Shrincs.Tests.Phase2
