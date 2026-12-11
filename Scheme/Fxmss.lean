import Scheme.StatefulHash

namespace Shrincs

variable [HashSemantics]

inductive TreeShape where
  | ux | bx
  deriving Repr, DecidableEq

def TreeShape.tag : TreeShape → UInt8
  | .ux => 0
  | .bx => 1

structure Layout where
  shape : TreeShape
  depth : Nat
  positive : 0 < depth
  bounded : depth ≤ (if shape = .ux then 255 else 64)

def Layout.parse (tag depth : UInt8) : Option Layout := do
  let shape ← match tag with
    | 0 => some TreeShape.ux
    | 1 => some TreeShape.bx
    | _ => none
  if h : 0 < depth.toNat ∧ depth.toNat ≤ (if shape = .ux then 255 else 64) then
    return ⟨shape, depth.toNat, h.1, h.2⟩
  else none

def Layout.capacity (l : Layout) : Nat :=
  match l.shape with
  | .ux => l.depth + 1
  | .bx => 2 ^ l.depth

structure Location where
  depth : Nat
  index : Nat
  deriving DecidableEq, Repr

def Location.position (l : Location) : Position := ⟨(255 - l.depth).toUInt8, l.index.toUInt64⟩
def Position.location (p : Position) : Location := ⟨255 - p.height.toNat, p.index.toNat⟩

def Layout.select (l : Layout) (q : Nat) : Option Location :=
  if q < l.capacity then
    some (match l.shape with
      | .ux => if q = l.depth then ⟨l.depth, 0⟩ else ⟨q + 1, 1⟩
      | .bx => ⟨l.depth, q⟩)
  else none

namespace Fxmss

def root : Location := ⟨0, 0⟩
def child (p : Location) (bit : Nat) : Location := ⟨p.depth + 1, p.index * 2 + bit⟩

/-- An unbalanced tree stops at every right child. Fuel is the remaining maximum depth. -/
def value (shape : TreeShape) (leaf : Location → Node) (seed : Node) (p : Location) : Nat → Node
  | 0 => leaf p
  | fuel + 1 =>
    if shape = .ux ∧ p.index = 1 then leaf p else
    parentHash evalHash seed p.position (value shape leaf seed (child p 0) fuel)
      (value shape leaf seed (child p 1) fuel)

/-- Follow the target's index bits from the root. Only sibling subtrees need hashing.
    Emit the path in the bottom-up order consumed by foldPath. -/
def opening (shape : TreeShape) (leaf : Location → Node) (seed : Node) (target p : Location) :
    Nat → Option (List Node)
  | 0 => if p = target then some [] else none
  | fuel + 1 =>
    if shape = .ux ∧ p.index = 1 then
      if p = target then some [] else none
    else
      let right := target.index.testBit (target.depth - (p.depth + 1))
      let bit := right.toNat
      (opening shape leaf seed target (child p bit) fuel).map fun path =>
        path ++ [value shape leaf seed (child p (!right).toNat) fuel]

end Fxmss
end Shrincs
