import Scheme.Types

namespace Shrincs.Merkle

/-- Height zero is a leaf. Indices may span a whole FORS forest. -/
abbrev Branch := Nat → Nat → Node → Node → Node

def value (leaf : Nat → Node) (branch : Branch) : Nat → Nat → Node
  | 0, i => leaf i
  | h + 1, i => branch (h+1) i (value leaf branch h (2*i)) (value leaf branch h (2*i+1))

def path (leaf : Nat → Node) (branch : Branch) (level index : Nat) : Nat → List Node
  | 0 => []
  | n+1 =>
    let sibling := if index % 2 = 0 then index+1 else index-1
    value leaf branch level sibling :: path leaf branch (level+1) (index/2) n

def climb (branch : Branch) (level index : Nat) (node : Node) : List Node → Node
  | [] => node
  | sibling :: rest =>
    let parent := branch (level+1) (index/2)
    let next := if index % 2 = 0 then parent node sibling else parent sibling node
    climb branch (level+1) (index/2) next rest

@[simp] theorem path_length (leaf branch level index n) :
    (path leaf branch level index n).length = n := by
  induction n generalizing level index <;> simp [path, *]

end Shrincs.Merkle
