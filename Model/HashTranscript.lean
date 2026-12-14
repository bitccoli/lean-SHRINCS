import Model.SufCma
import Proofs.WotsBinding
import Proofs.Address

namespace Shrincs.Security

variable [HashSemantics]
open Stateless
deriving instance DecidableEq for Position

inductive WotsKey where
  | sf (p : Position)
  | sl (p : Position) (keypair : UInt32)
  deriving DecidableEq

def WotsKey.digits : WotsKey → Node → List Nat
  | .sf _, word => (wotsDigits word).getD []
  | .sl .., word => twDigits word

def WotsKey.step (seed : Node) : WotsKey → Nat → Nat → Node → Id Node
  | .sf p => Binding.chain seed p
  | .sl p i => chainStep seed ⟨p,i.toNat⟩

abbrev Address := SizedBytes 22

def WotsKey.address : WotsKey → Address
  | .sf p => ⟨addressBytes p .wotsPk,rfl⟩
  | .sl p i => ⟨statelessAddressBytes p (.wotsPk i),rfl⟩

omit [HashSemantics] in
theorem WotsKey.address_inj {k j : WotsKey} (eq : k.address = j.address) : k = j := by
  have addr := congrArg Subtype.val eq
  cases k <;> cases j
  · exact congrArg WotsKey.sf (statefulAddress_injective addr).1
  · exact False.elim (address_domains_disjoint _ _ _ _ addr)
  · exact False.elim (address_domains_disjoint _ _ _ _ addr.symm)
  · obtain ⟨p,i⟩ := statelessAddress_injective addr
    cases p; cases i; rfl

/-- Merkle and FORS addresses exclude both WOTS public-key compression domains. -/
abbrev RawAddress := {a : Address // ∀ k : WotsKey, a ≠ k.address}

def sfMerkle (p : Position) : RawAddress := ⟨⟨addressBytes p .tree,rfl⟩, by
  intro k eq
  have addr := congrArg Subtype.val eq
  cases k with
  | sf q => cases (statefulAddress_injective addr).2
  | sl q i => exact address_domains_disjoint _ _ _ _ addr⟩

def slMerkle (p : Position) (role : StatelessRole) (hr : ∀ i, role ≠ .wotsPk i) : RawAddress :=
  ⟨⟨statelessAddressBytes p role,rfl⟩, by
    intro k eq
    have addr := congrArg Subtype.val eq
    cases k with
    | sf q => exact address_domains_disjoint _ _ _ _ addr.symm
    | sl q i => exact hr i (statelessAddress_injective addr).2⟩

structure RawBlock where
  address : RawAddress
  payload : List Node
  deriving DecidableEq

structure Block where
  address : Address
  payload : List Node
  deriving DecidableEq

def Block.bytes (seed : Node) (b : Block) :=
  paddedSeed seed ++ b.address.val ++ b.payload.flatMap Subtype.val

omit [HashSemantics] in
theorem Block.bytes_injective (seed : Node) {a b : Block} (eq : a.bytes seed = b.bytes seed) : a = b := by
  unfold Block.bytes at eq
  simp only [List.append_assoc] at eq
  obtain ⟨addr,payload⟩ := List.append_inj (List.append_cancel_left eq) (a.address.property.trans b.address.property.symm)
  have ha : a.address = b.address := Subtype.ext addr
  have hp := Binding.tips_inj payload
  cases a; cases b; congr

def Block.hash (seed : Node) (b : Block) := Binding.Hash16 (b.bytes seed)

inductive Call where
  | raw (block : RawBlock)
  | chains (key : WotsKey) (word : Node) (values : List Node)
  deriving DecidableEq

def Call.block (seed : Node) : Call → Block
  | .raw b => ⟨b.address.val,b.payload⟩
  | .chains k w vs => ⟨k.address, WotsC.endpoints (k.step seed) 0 (k.digits w) vs⟩

def Call.output (seed : Node) (c : Call) := (c.block seed).hash seed

def Call.inputs : Call → List Node
  | .raw b => b.payload
  | .chains _ w vs => w :: vs

inductive Op where
  | hash (address : RawAddress) (reverse : Bool := false)
  | wots (key : WotsKey)
  deriving DecidableEq

def zeroNode : Node := ⟨List.replicate 16 0,by simp⟩

def Op.call : Op → List Node → Call
  | .hash a rev, xs => .raw ⟨a,if rev then xs.reverse else xs⟩
  | .wots k, xs => .chains k (xs.headD zeroNode) xs.tail

mutual
  inductive Tree (α : Type) where
    | input (x : α)
    | gate (op : Op) (xs : Forest α)
  inductive Forest (α : Type) where
    | nil
    | cons (x : Tree α) (xs : Forest α)
end

def Forest.ofList (xs : List (Tree α)) := xs.foldr Forest.cons Forest.nil

structure Evaluation where
  value : Node
  calls : List Call

mutual
  def Tree.eval (seed : Node) : Tree Node → Evaluation
    | .input x => ⟨x,[]⟩
    | .gate op xs =>
      let (values, calls) := xs.eval seed
      let q := op.call values
      ⟨q.output seed, q :: calls⟩
  def Forest.eval (seed : Node) : Forest Node → List Node × List Call
    | .nil => ([],[])
    | .cons x xs =>
      let hd := x.eval seed
      let tl := xs.eval seed
      (hd.value :: tl.1,hd.calls ++ tl.2)
end

mutual
  def Tree.shape : Tree α → Tree Unit
    | .input _ => .input ()
    | .gate op xs => .gate op xs.shape
  def Forest.shape : Forest α → Forest Unit
    | .nil => .nil
    | .cons x xs => .cons x.shape xs.shape
end

mutual
  def Tree.leaves : Tree α → List α
    | .input x => [x]
    | .gate _ xs => xs.leaves
  def Forest.leaves : Forest α → List α
    | .nil => []
    | .cons x xs => x.leaves ++ xs.leaves
end

def packed (op : Op) (xs : List (Tree α)) : Tree α := .gate op (Forest.ofList xs)

@[simp] theorem ofList_eval (xs : List (Tree Node)) (seed) :
    ((Forest.ofList xs).eval seed).1 = xs.map (fun x => (x.eval seed).value) := by
  induction xs <;> simp_all [Forest.ofList,Forest.eval]

@[simp] theorem packed_value (op xs seed) :
    ((packed op xs).eval seed).value = (op.call (xs.map fun x => (x.eval seed).value)).output seed := by
  simp [packed, Tree.eval]

omit [HashSemantics] in
@[simp] theorem ofList_leaves (xs : List (Tree α)) :
    (Forest.ofList xs).leaves = xs.flatMap Tree.leaves := by
  induction xs <;> simp_all [Forest.ofList,Forest.leaves]

omit [HashSemantics] in
@[simp] theorem ofList_shape (xs : List (Tree α)) :
    (Forest.ofList xs).shape = Forest.ofList (xs.map Tree.shape) := by
  induction xs <;> simp_all [Forest.ofList,Forest.shape]

end Shrincs.Security
