import Proofs.SignCache

namespace Shrincs.Security.Work
open Shared Replay Oracle

private theorem ux_left_value_inputs (H : Bytes → Digest)
    (k : StatefulSecretKey) (role : Phase) (d fuel : Nat) :
    inputs H (fxValue (query role) k ⟨d+1,0⟩ fuel) ⊆
      inputs H (fxValue (query role) k ⟨d,0⟩ (fuel+1)) := by
  intro a member
  simp only [fxValue,show (⟨d,0⟩ : Location).index = 1 ↔ False by simp,
    and_false,ite_false,inputs_bind] at *
  exact List.mem_append_left _ member

private theorem ux_left_spine_inputs (H : Bytes → Digest)
    (k : StatefulSecretKey) (role : Phase) (d fuel : Nat) :
    inputs H (fxValue (query role) k ⟨d,0⟩ fuel) ⊆
      inputs H (fxValue (query role) k Fxmss.root (d+fuel)) := by
  induction d generalizing fuel with
  | zero => simpa [Fxmss.root] using (List.Subset.refl _)
  | succ d ih =>
      have step := ux_left_value_inputs H k role d fuel
      have tail := ih (fuel+1)
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using List.Subset.trans step tail

private theorem ux_right_value_eq_leaf (H : Bytes → Digest)
    (k : StatefulSecretKey) (shape : k.layout.shape = .ux)
    (role : Phase) (d fuel : Nat) :
    fxValue (query role) k ⟨d+1,1⟩ fuel =
      sfLeaf (query role) k ⟨d+1,1⟩ := by
  cases fuel with
  | zero => rfl
  | succ n => simp [fxValue,shape]

private theorem ux_right_leaf_inputs (H : Bytes → Digest)
    (k : StatefulSecretKey) (shape : k.layout.shape = .ux)
    (role : Phase) (d fuel : Nat) :
    inputs H (sfLeaf (query role) k ⟨d+1,1⟩) ⊆
      inputs H (fxValue (query role) k ⟨d,0⟩ (fuel+1)) := by
  intro a member
  have right := ux_right_value_eq_leaf H k shape role d fuel
  simp only [fxValue,show (⟨d,0⟩ : Location).index = 1 ↔ False by simp,
    and_false,ite_false,inputs_bind] at *
  exact List.mem_append_right _ (List.mem_append_left _ (right ▸ member))

/-- Every selected depth-eight UXMSS leaf is a key-generation subtree node,
    including the final leftmost leaf. -/
theorem ux_selected_leaf_inputs (H : Bytes → Digest)
    (k : StatefulSecretKey)
    (shape : k.layout.shape = .ux) (depth : k.layout.depth = 8)
    (role : Phase) (q : Nat) (loc : Location)
    (selected : k.layout.select q = some loc) :
    inputs H (sfLeaf (query role) k loc) ⊆
      inputs H (fxValue (query role) k Fxmss.root k.layout.depth) := by
  have small : q < 9 := by
    by_cases h : q < 9
    · exact h
    · simp [Layout.select,Layout.capacity,shape,depth,h] at selected
  by_cases last : q = 8
  · have locEq : loc = ⟨8,0⟩ := by
      simpa [Layout.select,Layout.capacity,shape,depth,last] using selected.symm
    subst loc
    have spine := ux_left_spine_inputs H k role 8 0
    simpa [depth,fxValue] using spine
  · have below : q ≤ 7 := by omega
    have locEq : loc = ⟨q+1,1⟩ := by
      simpa [Layout.select,Layout.capacity,shape,depth,small,last] using selected.symm
    subst loc
    have right := ux_right_leaf_inputs H k shape role q (7-q)
    have spine := ux_left_spine_inputs H k role q (8-q)
    have remain : (7-q)+1 = 8-q := by omega
    have total : q+(8-q)=8 := by omega
    rw [total,←remain] at spine
    simpa only [depth] using List.Subset.trans right spine

theorem ux_selected_chains_reuse_tree (H : Bytes → Digest)
    (r role : Phase) (k : StatefulSecretKey)
    (shape : k.layout.shape = .ux) (depth : k.layout.depth = 8)
    (q : Nat) (loc : Location) (selected : k.layout.select q = some loc)
    (digits : List Nat) (width : digits.length = 32)
    (bounds : ∀ d ∈ digits, d ≤ 15) :
    inputs H (Oracle.chains (Oracle.sfSecret (query r) k loc.position)
      (Oracle.sfStep (query r) k.publicKey.seed loc.position) 0 digits) ⊆
      inputs H (Oracle.fxValue (query role) k Fxmss.root k.layout.depth) :=
  List.Subset.trans
    (signing_chains_reuse_leaf H r role k loc digits width bounds)
    (ux_selected_leaf_inputs H k shape depth role q loc selected)

end Shrincs.Security.Work
