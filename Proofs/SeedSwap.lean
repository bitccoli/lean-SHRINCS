import Proofs.PairedPrivateCache
import Proofs.StatelessAliasClassification

namespace Shrincs.Security.ROM.FirstHidden

/-- The 48-byte pad field after the first key word. -/
def secretPad (a : Bytes) : Bytes := (a.drop 16).take 48

def isHmacInnerPad (a : Bytes) : Bool :=
  secretPad a == List.replicate 48 (54 : UInt8) ||
  secretPad a == List.replicate 48 (201 : UInt8)

def isHmacOuterPad (a : Bytes) : Bool :=
  secretPad a == List.replicate 48 (92 : UInt8) ||
  secretPad a == List.replicate 48 (163 : UInt8)

def isPrfTag (a : Bytes) : Bool :=
  a[73]? == some (5 : UInt8) ||
  a[73]? == some (6 : UInt8) ||
  a[73]? == some (21 : UInt8)

/-- A raw input shape that can carry a signer secret. The HMAC inner minimum
    is 64 + 25 bytes; an HMAC outer input is exactly 64 + 32 bytes. -/
def IsSeedBearing (a : Bytes) : Prop :=
  (89 ≤ a.length ∧ isHmacInnerPad a = true) ∨
  (a.length = 96 ∧ isHmacOuterPad a = true) ∨
  (a.length = 102 ∧ secretPad a = List.replicate 48 0 ∧
    isPrfTag a = true)

/-- Replace the seed word only for one of the three private input shapes. -/
def swapSecret (sk₂ prf₂ : Node) (a : Bytes) : Bytes :=
  if 89 ≤ a.length ∧ isHmacInnerPad a = true then
    prf₂.val.map (· ^^^ 0x36) ++ a.drop 16
  else if a.length = 96 ∧ isHmacOuterPad a = true then
    prf₂.val.map (· ^^^ 0x5c) ++ a.drop 16
  else if a.length = 102 ∧ secretPad a = List.replicate 48 0 ∧
      isPrfTag a = true then
    a.take 86 ++ sk₂.val
  else a

theorem swapSecret_of_not_seed_bearing (sk₂ prf₂ : Node) (a : Bytes)
    (notBearing : ¬ IsSeedBearing a) :
    swapSecret sk₂ prf₂ a = a := by
  simp only [IsSeedBearing,not_or] at notBearing
  unfold swapSecret
  repeat (split <;> simp_all)

/-- With only a 64-byte lower bound, a selection-outer-shaped input can be
    mistaken for an HMAC inner input even when the public seed is nonzero. -/
theorem broad_hmac_pad_false_positive :
    let r : Node := ⟨List.replicate 16 0,by simp⟩
    let seed : Node := ⟨List.replicate 16 54,by simp⟩
    let inner : Digest := ⟨List.replicate 32 54,by simp⟩
    let a := r.val ++ seed.val ++ inner.val ++ [0,0,0,0]
    seed.val ≠ List.replicate 16 0 ∧
      64 ≤ a.length ∧ isHmacInnerPad a = true ∧
      ¬ IsSeedBearing a := by
  simp [IsSeedBearing,secretPad,isHmacInnerPad,isHmacOuterPad,
    isPrfTag]

theorem sl_hmac_inner_pad (prf : Node) (tail : Bytes) :
    secretPad (((prf.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++ tail) =
      List.replicate 48 54 := by
  simp [secretPad,List.map_append,prf.property]

theorem sl_hmac_outer_pad (prf : Node) (tail : Bytes) :
    secretPad (((prf.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++ tail) =
      List.replicate 48 92 := by
  simp [secretPad,List.map_append,prf.property]

theorem sf_hmac_inner_pad (prf : Node) (tail : Bytes) :
    secretPad (((prf.val ++ List.replicate 48 255).map (· ^^^ 0x36)) ++ tail) =
      List.replicate 48 201 := by
  simp [secretPad,List.map_append,prf.property]

theorem sf_hmac_outer_pad (prf : Node) (tail : Bytes) :
    secretPad (((prf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ tail) =
      List.replicate 48 163 := by
  simp [secretPad,List.map_append,prf.property]

theorem swapSecret_slHmacInner (sk₂ prf₁ prf₂ : Node)
    (tail : Bytes) (minimum : 25 ≤ tail.length) :
    swapSecret sk₂ prf₂
      (((prf₁.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++ tail) =
      ((prf₂.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++ tail := by
  have pad := sl_hmac_inner_pad prf₁ tail
  have length : 89 ≤
      (((prf₁.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++ tail).length := by
    simp only [List.length_append,List.length_map,List.length_replicate,
      prf₁.property]
    omega
  have innerPad : isHmacInnerPad
      (((prf₁.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++ tail) = true := by
    simp only [isHmacInnerPad,pad]
    simp
  have drop :
      ((((prf₁.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++ tail).drop 16) =
        (List.replicate 48 0).map (· ^^^ 0x36) ++ tail := by
    simp [List.map_append,prf₁.property]
  unfold swapSecret
  simp only [length,innerPad,and_self,ite_true]
  rw [drop]
  simp only [List.map_append,List.append_assoc]

theorem swapSecret_sfHmacInner (sk₂ prf₁ prf₂ : Node)
    (tail : Bytes) (minimum : 25 ≤ tail.length) :
    swapSecret sk₂ prf₂
      (((prf₁.val ++ List.replicate 48 255).map (· ^^^ 0x36)) ++ tail) =
      ((prf₂.val ++ List.replicate 48 255).map (· ^^^ 0x36)) ++ tail := by
  have pad := sf_hmac_inner_pad prf₁ tail
  have length : 89 ≤
      (((prf₁.val ++ List.replicate 48 255).map (· ^^^ 0x36)) ++ tail).length := by
    simp only [List.length_append,List.length_map,List.length_replicate,
      prf₁.property]
    omega
  have innerPad : isHmacInnerPad
      (((prf₁.val ++ List.replicate 48 255).map (· ^^^ 0x36)) ++ tail) = true := by
    simp only [isHmacInnerPad,pad]
    simp
  have drop :
      ((((prf₁.val ++ List.replicate 48 255).map (· ^^^ 0x36)) ++ tail).drop 16) =
        (List.replicate 48 255).map (· ^^^ 0x36) ++ tail := by
    simp [List.map_append,prf₁.property]
  unfold swapSecret
  simp only [length,innerPad,and_self,ite_true]
  rw [drop]
  simp only [List.map_append,List.append_assoc]

theorem swapSecret_slHmacOuter (sk₂ prf₁ prf₂ : Node) (inner : Digest) :
    swapSecret sk₂ prf₂
      (((prf₁.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++ inner.val) =
      ((prf₂.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++ inner.val := by
  have pad := sl_hmac_outer_pad prf₁ inner.val
  have length :
      (((prf₁.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++ inner.val).length = 96 := by
    simp [prf₁.property,inner.property]
  have notInner : isHmacInnerPad
      (((prf₁.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++ inner.val) = false := by
    simp only [isHmacInnerPad,pad]
    decide
  have outerPad : isHmacOuterPad
      (((prf₁.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++ inner.val) = true := by
    simp only [isHmacOuterPad,pad]
    simp
  have drop :
      ((((prf₁.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++ inner.val).drop 16) =
        (List.replicate 48 0).map (· ^^^ 0x5c) ++ inner.val := by
    simp [List.map_append,prf₁.property]
  unfold swapSecret
  simp only [notInner,Bool.false_eq_true,and_false,ite_false,
    length,outerPad,and_self,ite_true]
  rw [drop]
  simp only [List.map_append,List.append_assoc]

theorem swapSecret_sfHmacOuter (sk₂ prf₁ prf₂ : Node) (inner : Digest) :
    swapSecret sk₂ prf₂
      (((prf₁.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner.val) =
      ((prf₂.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner.val := by
  have pad := sf_hmac_outer_pad prf₁ inner.val
  have length :
      (((prf₁.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner.val).length = 96 := by
    simp [prf₁.property,inner.property]
  have notInner : isHmacInnerPad
      (((prf₁.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner.val) = false := by
    simp only [isHmacInnerPad,pad]
    decide
  have outerPad : isHmacOuterPad
      (((prf₁.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner.val) = true := by
    simp only [isHmacOuterPad,pad]
    simp
  have drop :
      ((((prf₁.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner.val).drop 16) =
        (List.replicate 48 255).map (· ^^^ 0x5c) ++ inner.val := by
    simp [List.map_append,prf₁.property]
  unfold swapSecret
  simp only [notInner,Bool.false_eq_true,and_false,ite_false,
    length,outerPad,and_self,ite_true]
  rw [drop]
  simp only [List.map_append,List.append_assoc]

theorem addressed_prf_pad (seed sk : Node) (addr : Bytes) :
    secretPad (paddedSeed seed ++ addr ++ sk.val) =
      List.replicate 48 0 := by
  simp [secretPad,paddedSeed,seed.property]

theorem packAddress_length (p : Position) (fields : AddressFields) :
    (packAddress p fields).length = 22 := by
  simp [packAddress,Position.bytes,LeanSVM.Sha256.u64ToBeBytes,
    LeanSVM.Sha256.u32ToBeBytes]

theorem addressed_prf_tag (seed sk : Node) (p : Position)
    (fields : AddressFields) :
    (paddedSeed seed ++ packAddress p fields ++ sk.val)[73]? =
      some fields.tag := by
  have hpad : (paddedSeed seed).length = 64 := by
    simp [paddedSeed,seed.property]
  have hp : p.bytes.length = 9 := by
    simp [Position.bytes,LeanSVM.Sha256.u64ToBeBytes]
  rw [List.append_assoc,List.getElem?_append_right (by omega)]
  unfold packAddress
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega)]
  simp [hpad,hp]

theorem swapSecret_prf (seed sk₁ sk₂ prf₂ : Node)
    (p : Position) (fields : AddressFields)
    (htag : fields.tag = 5 ∨ fields.tag = 6 ∨ fields.tag = 21) :
    swapSecret sk₂ prf₂
      (paddedSeed seed ++ packAddress p fields ++ sk₁.val) =
      paddedSeed seed ++ packAddress p fields ++ sk₂.val := by
  let a := paddedSeed seed ++ packAddress p fields ++ sk₁.val
  have pad : secretPad a = List.replicate 48 0 :=
    addressed_prf_pad seed sk₁ (packAddress p fields)
  have length : a.length = 102 := by
    simp [a,paddedSeed,seed.property,sk₁.property,packAddress_length]
  have tag : a[73]? = some fields.tag :=
    addressed_prf_tag seed sk₁ p fields
  have prfTag : isPrfTag a = true := by
    rcases htag with h | h | h
    · simp [isPrfTag,tag,h]
    · simp [isPrfTag,tag,h]
    · simp [isPrfTag,tag,h]
  have notInner : isHmacInnerPad a = false := by
    simp only [isHmacInnerPad,pad]
    decide
  have notOuter : isHmacOuterPad a = false := by
    simp only [isHmacOuterPad,pad]
    decide
  have take : a.take 86 = paddedSeed seed ++ packAddress p fields := by
    have prefixLength : (paddedSeed seed ++ packAddress p fields).length = 86 := by
      simp [paddedSeed,seed.property,packAddress_length]
    change ((paddedSeed seed ++ packAddress p fields) ++ sk₁.val).take 86 = _
    rw [← prefixLength]
    exact List.take_append_length
  dsimp only [a] at pad length prfTag notInner notOuter take
  unfold swapSecret
  simp only [notInner,Bool.false_eq_true,and_false,ite_false,
    notOuter,length,pad,prfTag,and_self,ite_true]
  rw [take]

end Shrincs.Security.ROM.FirstHidden
