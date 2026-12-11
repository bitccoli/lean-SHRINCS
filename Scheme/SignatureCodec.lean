import Scheme.Stateless

namespace Shrincs

def StatefulSignature.WellFormed (s : StatefulSignature) : Prop :=
  0 < s.position.location.depth ∧ s.position.index.toNat < 2^s.position.location.depth ∧
  s.chains.length = Params.chainCount ∧ s.path.length = s.position.location.depth

def Stateless.Signature.bytes (s : Stateless.Signature) : Bytes :=
  255 :: (s.r.val ++ (s.fors.val.flatMap Subtype.val ++ s.ht.val.flatMap Subtype.val))

def readFixedNodes (bs : Bytes) (n : Nat) : Option (Stateless.SizedNodes n) := do
  let xs ← readNodes bs n
  if h : xs.length = n then some ⟨xs, h⟩ else none

def parseStatelessBody (body : Bytes) : Option Stateless.Signature := do
  guard (body.length == 5776)
  let (r, sig) := body.splitAt 16
  let (fors, ht) := sig.splitAt 2240
  return ⟨← (sized 16 r).toOption, ← readFixedNodes fors 140, ← readFixedNodes ht 220⟩

inductive Signature where
  | stateful (s : StatefulSignature)
  | stateless (s : Stateless.Signature)

def Signature.bytes : Signature → Bytes
  | .stateful s => s.bytes
  | .stateless s => s.bytes

def Signature.WellFormed : Signature → Prop
  | .stateful s => s.WellFormed
  | .stateless _ => True

def decodeSignature (wire : Bytes) : Option Signature :=
  match wire with
  | 255 :: body => Signature.stateless <$> parseStatelessBody body
  | _ => Signature.stateful <$> parseStateful wire

end Shrincs
