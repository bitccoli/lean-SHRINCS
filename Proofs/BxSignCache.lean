import Proofs.SignCache

namespace Shrincs.Security.Work
open Shared Replay Oracle
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- A root-to-leaf path in a full FXMSS tree. -/
def bxChildPath (p : Location) : List Bool → Location
  | [] => p
  | bit :: rest => bxChildPath (Fxmss.child p bit.toNat) rest

def bxPathValue : List Bool → Nat
  | [] => 0
  | bit :: rest => bit.toNat * 2 ^ rest.length + bxPathValue rest

theorem bxChildPath_position (p : Location) (bits : List Bool) :
    bxChildPath p bits =
      ⟨p.depth + bits.length, p.index * 2 ^ bits.length + bxPathValue bits⟩ := by
  induction bits generalizing p with
  | nil => simp [bxChildPath,bxPathValue]
  | cons bit rest ih =>
      rw [bxChildPath,ih]
      cases bit <;>
        simp [Fxmss.child,bxPathValue,Nat.pow_succ,Nat.add_mul,
          Nat.mul_assoc,Nat.mul_comm,Nat.add_assoc,
          Nat.add_comm,Nat.add_left_comm]

theorem bxPathValue_surjective (n q : Nat) (small : q < 2 ^ n) :
    ∃ bits : List Bool, bits.length = n ∧ bxPathValue bits = q := by
  induction n generalizing q with
  | zero =>
      have q0 : q = 0 := by simp at small; omega
      subst q
      exact ⟨[],rfl,rfl⟩
  | succ n ih =>
      have power : 2 ^ (n+1) = 2 ^ n * 2 := by simp [Nat.pow_succ]
      rw [power] at small
      by_cases low : q < 2 ^ n
      · obtain ⟨bits,len,value⟩ := ih q low
        refine ⟨false::bits,by simp [len],?_⟩
        simp [bxPathValue,len,value]
      · have high : q - 2 ^ n < 2 ^ n := by omega
        obtain ⟨bits,len,value⟩ := ih (q - 2 ^ n) high
        refine ⟨true::bits,by simp [len],?_⟩
        simp [bxPathValue,len,value]
        omega

theorem bx_leaf_has_path (depth q : Nat) (small : q < 2 ^ depth) :
    ∃ bits : List Bool, bits.length = depth ∧
      bxChildPath Fxmss.root bits = ⟨depth,q⟩ := by
  obtain ⟨bits,len,value⟩ := bxPathValue_surjective depth q small
  refine ⟨bits,len,?_⟩
  rw [bxChildPath_position,len,value]
  simp [Fxmss.root]

/-- Every BXMSS reservation selects one of the represented root-to-leaf
    paths, for any supported depth. -/
theorem bx_selected_has_path (layout : Layout)
    (shape : layout.shape = .bx) (q : Nat) (loc : Location)
    (selected : layout.select q = some loc) :
    ∃ bits : List Bool, bits.length = layout.depth ∧
      bxChildPath Fxmss.root bits = loc := by
  unfold Layout.select at selected
  split at selected
  · rename_i usable
    have small : q < 2 ^ layout.depth := by
      simpa only [Layout.capacity,shape] using usable
    simp only [shape] at selected
    cases selected
    exact bx_leaf_has_path layout.depth q small
  · cases selected

/-- A BXMSS keygen tree contains the complete WOTS+C leaf at every path of
    the declared length, with no assumption about the hash outputs. -/
theorem bx_leaf_reuses_tree (H : Bytes → Digest) (r q : Phase)
    (k : StatefulSecretKey) (shape : k.layout.shape = .bx)
    (p : Location) (bits : List Bool) :
    inputs H (sfLeaf (query r) k (bxChildPath p bits)) ⊆
      inputs H (fxValue (query q) k p bits.length) := by
  induction bits generalizing p with
  | nil =>
      change inputs H (sfLeaf (query r) k p) ⊆
        inputs H (sfLeaf (query q) k p)
      intro a member
      rw [← (same_leaf H r q k p).2]
      exact member
  | cons bit rest ih =>
      have notUx : ¬ (k.layout.shape = .ux ∧ p.index = 1) := by
        simp [shape]
      simp only [bxChildPath,List.length_cons,fxValue,notUx,ite_false]
      have child := ih (Fxmss.child p bit.toNat)
      intro a member
      have inChild := child member
      simp only [inputs_bind,List.mem_append]
      cases bit with
      | false => exact Or.inl inChild
      | true => exact Or.inr (Or.inl inChild)

/-- Shortened chains at any BXMSS leaf on a bit path replay keygen inputs. -/
theorem bx_chains_reuse_tree (H : Bytes → Digest) (r q : Phase)
    (k : StatefulSecretKey) (shape : k.layout.shape = .bx)
    (p : Location) (bits : List Bool) (digits : List Nat)
    (width : digits.length = 32) (bounds : ∀ d ∈ digits, d ≤ 15) :
    inputs H (chains (sfSecret (query r) k (bxChildPath p bits).position)
      (sfStep (query r) k.publicKey.seed (bxChildPath p bits).position) 0 digits) ⊆
    inputs H (fxValue (query q) k p bits.length) := by
  have first := signing_chains_reuse_leaf H r q k
    (bxChildPath p bits) digits width bounds
  have second := bx_leaf_reuses_tree H r q k shape p bits
  intro a member
  exact second (first member)

/-- Every reserved BXMSS leaf replays its shortened chains from the tree
    constructed at key generation. -/
theorem bx_selected_chains_reuse_tree (H : Bytes → Digest) (r q : Phase)
    (k : StatefulSecretKey) (shape : k.layout.shape = .bx)
    (counter : Nat) (loc : Location)
    (selected : k.layout.select counter = some loc)
    (digits : List Nat) (width : digits.length = 32)
    (bounds : ∀ d ∈ digits, d ≤ 15) :
    inputs H (chains (sfSecret (query r) k loc.position)
      (sfStep (query r) k.publicKey.seed loc.position) 0 digits) ⊆
    inputs H (fxValue (query q) k Fxmss.root k.layout.depth) := by
  obtain ⟨bits,len,path⟩ := bx_selected_has_path k.layout shape
    counter loc selected
  rw [← path,← len]
  exact bx_chains_reuse_tree H r q k shape Fxmss.root bits digits width bounds

end Shrincs.Security.Work
