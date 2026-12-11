import Shrincs
import Tests.Vectors

namespace Shrincs.Tests
open Vectors

private def low : Position := ⟨0, 0⟩
private def mixed : Position := ⟨0x12, 0x0102030405060708⟩

-- Byte-order and public input boundaries.
#guard fromBytes [1, 2] == 258
#guard (toBytes 2 258).toOption == some [1, 2]
#guard (toBytes 1 256).toOption == none
#guard (sized 16 [0]).toOption.isNone
#guard (boundMessage (List.replicate 255 0) slRoot []).toOption.isSome
#guard (boundMessage (List.replicate 256 0) slRoot []).toOption.isNone

-- The current BIP and the old Rocq fixture use the same seed, digest and counter.
#guard grindInput seed low digest 0 == grindFrame
#guard (Id.run (grindHash sha256 seed low digest 0)).val == grindZero
#guard grindZero != legacyGrind
#guard (Id.run (grindHash sha256 seed low digest 258)).val == grind258
#guard (Id.run (grindHash sha256 highSeed ⟨255, 0xffffffffffffffff⟩ highDigest 65535)).val == highGrind
#guard wotsDigits (Id.run (grindHash sha256 seed low digest 0)) == none
#guard wotsDigits (Id.run (grindHash sha256 seed low digest validCounter)) == some validDigits

#guard addressBytes mixed (.chain 31 14) == chainAddress
#guard (Id.run (chainHash sha256 seed mixed 31 14 seed)).val == chainOutput
private def tips : SizedBytes Params.chainBytes :=
  ⟨(List.range 512).map Nat.toUInt8, by simp [Params.chainBytes, Params.chainCount]⟩
#guard (Id.run (wotsPkHash sha256 seed mixed tips)).val == pkOutput

-- The reference opens the right leaf of a depth-one BXMSS tree.
#guard (boundMessage context slRoot message).toOption == some bound
#guard (Id.run (messageHash sha256 randomizer seed root ⟨254, 1⟩ bound)).val == msgDigest
#guard (Id.run (parentHash sha256 seed ⟨255, 0⟩ sibling leaf)).val == root.val

-- A cold H_grind input is 116 bytes. With SHA-256 padding it occupies two blocks.
#guard ((grindHash countedSha256 seed low digest 0).run 0).1.val == grindZero
#guard ((grindHash countedSha256 seed low digest 0).run 0).2 == 2
#guard ((countedSha256 (List.replicate 55 0)).run 0).2 == 1
#guard ((countedSha256 (List.replicate 56 0)).run 0).2 == 2

end Shrincs.Tests
