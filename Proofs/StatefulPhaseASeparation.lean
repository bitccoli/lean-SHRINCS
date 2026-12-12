import Proofs.SeedHmacCoupling
import Proofs.UxSignResampling

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- The two HMAC pads occupy byte 48 and HMAC inputs have at least 89 bytes
    in a stateful signing request. -/
def StatefulHmacBlock (a : Bytes) : Prop :=
  89 ≤ a.length ∧ (a[48]? = some 201 ∨ a[48]? = some 163)

theorem stateful_hmac_inner_block (prf seed : Node) (p : Position) (f : Bytes) :
    StatefulHmacBlock
      (((prf.val ++ List.replicate 48 255).map (· ^^^ 0x36)) ++
        seed.val ++ p.bytes ++ f) := by
  constructor
  · have hp : p.bytes.length = 9 := by
      simp [Position.bytes,LeanSVM.Sha256.u64ToBeBytes]
    simp only [List.length_append,List.length_map,List.length_replicate,
      prf.property,seed.property,hp]
    omega
  · left
    have hkey : ((prf.val ++ List.replicate 48 255).map (· ^^^ 0x36)).length = 64 := by
      simp [prf.property]
    simp only [List.append_assoc]
    rw [List.getElem?_append_left (by omega),List.getElem?_map,
      List.getElem?_append_right (by simp [prf.property])]
    simp [prf.property]

theorem stateful_hmac_outer_block (prf : Node) (inner : Digest) :
    StatefulHmacBlock
      (((prf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner.val) := by
  constructor
  · simp [prf.property,inner.property]
  · right
    have hkey : ((prf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)).length = 64 := by
      simp [prf.property]
    rw [List.getElem?_append_left (by omega),List.getElem?_map,
      List.getElem?_append_right (by simp [prf.property])]
    simp [prf.property]

theorem msg_inner_not_hmac_block (r seed sfRoot : Node) (p : Position) (f : Bytes)
    (notInner : p.height ≠ 201) (notOuter : p.height ≠ 163) :
    ¬ StatefulHmacBlock (r.val ++ seed.val ++ sfRoot.val ++ p.bytes ++ f) := by
  intro ⟨_,h48⟩
  have hpre : (r.val ++ seed.val ++ sfRoot.val).length = 48 := by
    simp [r.property,seed.property,sfRoot.property]
  rcases h48 with h48 | h48
  · rw [List.append_assoc,List.getElem?_append_right (by omega),hpre] at h48
    simp [Position.bytes] at h48
    exact notInner h48
  · rw [List.append_assoc,List.getElem?_append_right (by omega),hpre] at h48
    simp [Position.bytes] at h48
    exact notOuter h48

theorem selected_depth_le (layout : Layout) (counter : Nat) (loc : Location)
    (selected : layout.select counter = some loc) :
    loc.depth ≤ layout.depth := by
  unfold Layout.select at selected
  split at selected
  · rename_i usable
    cases shape : layout.shape with
    | ux =>
        simp only [shape,Layout.capacity] at usable selected
        split at selected <;> cases selected <;> simp_all <;> omega
    | bx =>
        simp only [shape] at selected
        cases selected
        exact Nat.le_refl _
  · cases selected

theorem selected_height_not_hmac_pad (layout : Layout)
    (maxDepth : layout.depth ≤ 8) (counter : Nat) (loc : Location)
    (selected : layout.select counter = some loc) :
    loc.position.height ≠ 201 ∧ loc.position.height ≠ 163 := by
  have depthBound := selected_depth_le layout counter loc selected
  have nearTop : 247 ≤ 255 - loc.depth ∧ 255 - loc.depth < 256 := by omega
  constructor
  · intro eq
    have natEq := congrArg UInt8.toNat eq
    simp only [Location.position,UInt8.toNat_ofNat',Nat.mod_eq_of_lt nearTop.2] at natEq
    have numeral : (201 : UInt8).toNat = 201 := by decide
    rw [numeral] at natEq
    omega
  · intro eq
    have natEq := congrArg UInt8.toNat eq
    simp only [Location.position,UInt8.toNat_ofNat',Nat.mod_eq_of_lt nearTop.2] at natEq
    have numeral : (163 : UInt8).toNat = 163 := by decide
    rw [numeral] at natEq
    omega

theorem selected_msg_inner_not_hmac_block (layout : Layout)
    (maxDepth : layout.depth ≤ 8) (counter : Nat) (loc : Location)
    (selected : layout.select counter = some loc)
    (r seed sfRoot : Node) (f : Bytes) :
    ¬ StatefulHmacBlock
      (r.val ++ seed.val ++ sfRoot.val ++ loc.position.bytes ++ f) := by
  obtain ⟨inner,outer⟩ := selected_height_not_hmac_pad layout
    maxDepth counter loc selected
  exact msg_inner_not_hmac_block r seed sfRoot loc.position f inner outer

theorem msg_outer_not_hmac_block (r seed : Node) (inner : Digest) (p : Position) :
    ¬ StatefulHmacBlock (r.val ++ seed.val ++ inner.val ++ p.bytes) := by
  intro ⟨long,_⟩
  have hlen : (r.val ++ seed.val ++ inner.val ++ p.bytes).length = 73 := by
    simp [r.property,seed.property,inner.property,Position.bytes,
      LeanSVM.Sha256.u64ToBeBytes]
  omega

theorem grind_not_hmac_block (seed : Node) (p : Position)
    (d : Digest) (c : UInt16) :
    ¬ StatefulHmacBlock (grindInput seed p d c) := by
  intro ⟨_,h48⟩
  have hpad : (paddedSeed seed).length = 64 := by
    simp [paddedSeed,seed.property]
  have zero : (grindInput seed p d c)[48]? = some 0 := by
    unfold grindInput
    simp only [List.append_assoc]
    rw [List.getElem?_append_left (by omega)]
    unfold paddedSeed
    rw [List.getElem?_append_right (by simp [seed.property])]
    simp [seed.property]
  rcases h48 with h48 | h48 <;> rw [zero] at h48 <;> cases h48

end Shrincs.Security.ROM.FirstHidden
