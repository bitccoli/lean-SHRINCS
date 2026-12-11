import Std

namespace Shrincs

abbrev Bytes := List UInt8
abbrev SizedBytes (n : Nat) := { b : Bytes // b.length = n }
abbrev Node := SizedBytes 16
abbrev Digest := SizedBytes 32
abbrev PublicKeyBytes := SizedBytes 48

namespace Params
def chainBits := 4
def chainCount := 32
def chainBytes := 16 * chainCount
def targetSum := 240
def fxmssHeight := 255
def indexBits := 64
def maxMessageBytes := 2^61 - 384
def forsTrees := 10
def forsHeight := 13
def layers := 5
def xmssHeight := 9
end Params

inductive Error where
  | wrongLength (expected actual : Nat)
  | integerOverflow (width value : Nat)
  | contextTooLong
  | messageTooLong
  | invalidFxmssStructure
  | inconsistentRoots
  | statefulUnavailable
  | wotsCGrindExhausted
  deriving BEq, Repr

def sized (n : Nat) (b : Bytes) : Except Error (SizedBytes n) :=
  if h : b.length = n then .ok ⟨b, h⟩ else .error (.wrongLength n b.length)

def beBytes : Nat → Nat → Bytes
  | 0, _ => []
  | n + 1, value => beBytes n (value / 256) ++ [value.toUInt8]

/-- Encode only values representable in the requested number of big-endian bytes. -/
def toBytes (width value : Nat) : Except Error Bytes :=
  if value < 256^width then
    .ok (beBytes width value)
  else .error (.integerOverflow width value)

def fromBytes (b : Bytes) : Nat :=
  b.foldl (fun value byte => value * 256 + byte.toNat) 0

structure Position where
  height : UInt8
  index : UInt64
  deriving Repr, BEq

end Shrincs
