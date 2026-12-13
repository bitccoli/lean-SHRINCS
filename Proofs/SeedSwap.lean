import Proofs.PairedPrivateCache
import Proofs.StatelessAliasClassification

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000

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

theorem sl_hmac_inner_seed_bearing (prf : Node) (tail : Bytes)
    (minimum : 25 ≤ tail.length) :
    IsSeedBearing
      (((prf.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++ tail) := by
  left
  constructor
  · simp only [List.length_append,List.length_map,List.length_replicate,
      prf.property]
    omega
  · simp only [isHmacInnerPad,sl_hmac_inner_pad]
    decide

theorem sf_hmac_inner_seed_bearing (prf : Node) (tail : Bytes)
    (minimum : 25 ≤ tail.length) :
    IsSeedBearing
      (((prf.val ++ List.replicate 48 255).map (· ^^^ 0x36)) ++ tail) := by
  left
  constructor
  · simp only [List.length_append,List.length_map,List.length_replicate,
      prf.property]
    omega
  · simp only [isHmacInnerPad,sf_hmac_inner_pad]
    decide

theorem sl_hmac_outer_seed_bearing (prf : Node) (inner : Digest) :
    IsSeedBearing
      (((prf.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++ inner.val) := by
  right; left
  constructor
  · simp [prf.property,inner.property]
  · simp only [isHmacOuterPad,sl_hmac_outer_pad]
    decide

theorem sf_hmac_outer_seed_bearing (prf : Node) (inner : Digest) :
    IsSeedBearing
      (((prf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner.val) := by
  right; left
  constructor
  · simp [prf.property,inner.property]
  · simp only [isHmacOuterPad,sf_hmac_outer_pad]
    decide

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

theorem addressed_prf_seed_bearing (seed sk : Node)
    (p : Position) (fields : AddressFields)
    (htag : fields.tag = 5 ∨ fields.tag = 6 ∨ fields.tag = 21) :
    IsSeedBearing (paddedSeed seed ++ packAddress p fields ++ sk.val) := by
  right; right
  refine ⟨?_,addressed_prf_pad seed sk _,?_⟩
  · simp [paddedSeed,seed.property,sk.property,packAddress_length]
  · have tag := addressed_prf_tag seed sk p fields
    simp only [isPrfTag]
    rw [tag]
    rcases htag with h | h | h
    · simp [h]
    · simp [h]
    · simp [h]

/-- Both secret-bearing source-expression constructors used by keygen obey
    the raw-key swap equation. -/
theorem sfSecretOrigin_eval_swap (seed sk₁ sk₂ prf₂ : Node)
    (layout : Layout) (p : Position) (chain : Nat)
    (pastL pastR : Trace) :
    let frameL : StatefulSecretKey :=
      ⟨sk₁,prf₂,layout,⟨seed,seed,seed⟩⟩
    let frameR : StatefulSecretKey :=
      ⟨sk₂,prf₂,layout,⟨seed,seed,seed⟩⟩
    (sfSecretOrigin frameR p chain).eval frameR pastR =
      swapSecret sk₂ prf₂
        ((sfSecretOrigin frameL p chain).eval frameL pastL) := by
  change paddedSeed seed ++
      packAddress p (StatefulRole.prf layout.shape.tag layout.depth.toUInt8 chain.toUInt32).fields ++
      sk₂.val =
    swapSecret sk₂ prf₂ (paddedSeed seed ++
      packAddress p (StatefulRole.prf layout.shape.tag layout.depth.toUInt8 chain.toUInt32).fields ++
      sk₁.val)
  symm
  exact swapSecret_prf seed sk₁ sk₂ prf₂ p _ (Or.inr (Or.inr rfl))

theorem slSecretOrigin_eval_swap (seed sk₁ sk₂ prf₂ : Node)
    (layout : Layout) (site : Stateless.Site) (chain : Nat)
    (pastL pastR : Trace) :
    let frameL : StatefulSecretKey :=
      ⟨sk₁,prf₂,layout,⟨seed,seed,seed⟩⟩
    let frameR : StatefulSecretKey :=
      ⟨sk₂,prf₂,layout,⟨seed,seed,seed⟩⟩
    (slSecretOrigin site chain).eval frameR pastR =
      swapSecret sk₂ prf₂
        ((slSecretOrigin site chain).eval frameL pastL) := by
  change paddedSeed seed ++
      packAddress site.position
        (StatelessRole.wotsPrf site.keypair.toUInt32 chain.toUInt32).fields ++ sk₂.val =
    swapSecret sk₂ prf₂ (paddedSeed seed ++
      packAddress site.position
        (StatelessRole.wotsPrf site.keypair.toUInt32 chain.toUInt32).fields ++ sk₁.val)
  symm
  exact swapSecret_prf seed sk₁ sk₂ prf₂ site.position _ (Or.inl rfl)

/-- Every addressed non-PRF input, regardless of its operand length or
    values, is outside the seed-bearing byte class. -/
theorem addressed_nonprf_not_seed_bearing (seed : Node)
    (p : Position) (fields : AddressFields) (tail : Bytes)
    (not5 : fields.tag ≠ 5) (not6 : fields.tag ≠ 6)
    (not21 : fields.tag ≠ 21) :
    ¬ IsSeedBearing
      (paddedSeed seed ++ packAddress p fields ++ tail) := by
  let a := paddedSeed seed ++ packAddress p fields ++ tail
  have pad : secretPad a = List.replicate 48 0 := by
    simp [a,secretPad,paddedSeed,seed.property]
  have tag : a[73]? = some fields.tag := by
    let dummy : Node := ⟨List.replicate 16 0,by simp⟩
    have prefixLength : (paddedSeed seed ++ packAddress p fields).length = 86 := by
      simp [paddedSeed,seed.property,packAddress_length]
    have tailEq : a[73]? =
        (paddedSeed seed ++ packAddress p fields)[73]? := by
      change ((paddedSeed seed ++ packAddress p fields) ++ tail)[73]? = _
      exact List.getElem?_append_left (by omega)
    have dummyEq :
        (paddedSeed seed ++ packAddress p fields ++ dummy.val)[73]? =
        (paddedSeed seed ++ packAddress p fields)[73]? := by
      change ((paddedSeed seed ++ packAddress p fields) ++ dummy.val)[73]? = _
      exact List.getElem?_append_left (by omega)
    exact tailEq.trans (dummyEq.symm.trans
      (addressed_prf_tag seed dummy p fields))
  have noInner : isHmacInnerPad a = false := by
    simp [isHmacInnerPad,pad]
  have noOuter : isHmacOuterPad a = false := by
    simp [isHmacOuterPad,pad]
  have noPrf : isPrfTag a = false := by
    simp [isPrfTag,tag,not5,not6,not21]
  intro bearing
  rcases bearing with ⟨_,inner⟩ | ⟨_,outer⟩ | ⟨_,_,prf⟩
  · rw [noInner] at inner; cases inner
  · rw [noOuter] at outer; cases outer
  · rw [noPrf] at prf; cases prf

theorem sfStep_not_seed_bearing (seed : Node) (p : Position)
    (chain step : UInt32) (tail : Bytes) :
    ¬ IsSeedBearing (paddedSeed seed ++
      addressBytes p (.chain chain step) ++ tail) := by
  exact addressed_nonprf_not_seed_bearing seed p _ tail
    (by simp [StatefulRole.fields]) (by simp [StatefulRole.fields])
    (by simp [StatefulRole.fields])

theorem sfLeaf_not_seed_bearing (seed : Node) (p : Position)
    (tail : Bytes) :
    ¬ IsSeedBearing (paddedSeed seed ++ addressBytes p .wotsPk ++ tail) := by
  exact addressed_nonprf_not_seed_bearing seed p _ tail
    (by simp [StatefulRole.fields]) (by simp [StatefulRole.fields])
    (by simp [StatefulRole.fields])

theorem sfParent_not_seed_bearing (seed : Node) (p : Position)
    (tail : Bytes) :
    ¬ IsSeedBearing (paddedSeed seed ++ addressBytes p .tree ++ tail) := by
  exact addressed_nonprf_not_seed_bearing seed p _ tail
    (by simp [StatefulRole.fields]) (by simp [StatefulRole.fields])
    (by simp [StatefulRole.fields])

theorem slStep_not_seed_bearing (seed : Node) (site : Stateless.Site)
    (chain step : UInt32) (tail : Bytes) :
    ¬ IsSeedBearing (paddedSeed seed ++ statelessAddressBytes site.position
      (.chain site.keypair.toUInt32 chain step) ++ tail) := by
  exact addressed_nonprf_not_seed_bearing seed site.position _ tail
    (by simp [StatelessRole.fields]) (by simp [StatelessRole.fields])
    (by simp [StatelessRole.fields])

theorem slLeaf_not_seed_bearing (seed : Node) (site : Stateless.Site)
    (tail : Bytes) :
    ¬ IsSeedBearing (paddedSeed seed ++ statelessAddressBytes site.position
      (.wotsPk site.keypair.toUInt32) ++ tail) := by
  exact addressed_nonprf_not_seed_bearing seed site.position _ tail
    (by simp [StatelessRole.fields]) (by simp [StatelessRole.fields])
    (by simp [StatelessRole.fields])

theorem slParent_not_seed_bearing (seed : Node) (p : Position)
    (height index : UInt32) (tail : Bytes) :
    ¬ IsSeedBearing (paddedSeed seed ++ statelessAddressBytes p
      (.xmss height index) ++ tail) := by
  exact addressed_nonprf_not_seed_bearing seed p _ tail
    (by simp [StatelessRole.fields]) (by simp [StatelessRole.fields])
    (by simp [StatelessRole.fields])

theorem grind_not_seed_bearing (seed : Node) (p : Position)
    (digest : Digest) (counter : UInt16) :
    ¬ IsSeedBearing (grindInput seed p digest counter) := by
  have pad : secretPad (grindInput seed p digest counter) =
      List.replicate 48 0 := by
    simp [grindInput,secretPad,paddedSeed,seed.property]
  have long : (grindInput seed p digest counter).length = 116 := by
    simp [grindInput,paddedSeed,seed.property,digest.property]
  intro bearing
  rcases bearing with ⟨_,inner⟩ | ⟨outer,_⟩ | ⟨prf,_,_⟩
  · simp [isHmacInnerPad,pad] at inner
  · omega
  · omega

/-- The stateless selection-outer descriptor is 68 bytes, so it cannot be
    mistaken for any secret-bearing input, regardless of the public seed. -/
theorem selection_outer_not_seed_bearing
    (r seed : Node) (inner : Digest) :
    ¬ IsSeedBearing
      (r.val ++ seed.val ++ inner.val ++ [0,0,0,0]) := by
  have length : (r.val ++ seed.val ++ inner.val ++ [0,0,0,0]).length = 68 := by
    simp [r.property,seed.property,inner.property]
  intro bearing
  rcases bearing with ⟨long,_⟩ | ⟨outer,_⟩ | ⟨prf,_⟩ <;>
    rw [length] at * <;> omega

/-- The stateful message-hash outer descriptor is 73 bytes. -/
theorem message_outer_not_seed_bearing
    (r seed : Node) (inner : Digest) (p : Position) :
    ¬ IsSeedBearing (r.val ++ seed.val ++ inner.val ++ p.bytes) := by
  have length : (r.val ++ seed.val ++ inner.val ++ p.bytes).length = 73 := by
    simp [r.property,seed.property,inner.property,Position.bytes,
      LeanSVM.Sha256.u64ToBeBytes]
  intro bearing
  rcases bearing with ⟨long,_⟩ | ⟨outer,_⟩ | ⟨prf,_⟩ <;>
    rw [length] at * <;> omega

theorem selection_inner_byte48 (r seed root : Node) (framed : Bytes) :
    (r.val ++ seed.val ++ root.val ++ framed)[48]? = framed[0]? := by
  have preLength : (r.val ++ seed.val ++ root.val).length = 48 := by
    simp [r.property,seed.property,root.property]
  rw [List.getElem?_append_right (by omega)]
  simp [r.property,seed.property,root.property]

theorem secretPad_byte32 (a : Bytes) :
    (secretPad a)[32]? = a[48]? := by
  simp [secretPad]

theorem zero_byte48_not_hmac_pad (a : Bytes)
    (zero : a[48]? = some 0) :
    isHmacInnerPad a = false ∧ isHmacOuterPad a = false := by
  have padByte : (secretPad a)[32]? = some 0 :=
    (secretPad_byte32 a).trans zero
  have different (v : UInt8) (nonzero : v ≠ 0) :
      secretPad a ≠ List.replicate 48 v := by
    intro same
    have byte := congrArg (·[32]?) same
    simp [padByte] at byte
    exact nonzero byte.symm
  constructor
  · have h54 : (secretPad a == List.replicate 48 (54 : UInt8)) = false :=
      beq_eq_false_iff_ne.mpr (different 54 (by decide))
    have h201 : (secretPad a == List.replicate 48 (201 : UInt8)) = false :=
      beq_eq_false_iff_ne.mpr (different 201 (by decide))
    simp only [isHmacInnerPad,h54,h201,Bool.false_or]
  · have h92 : (secretPad a == List.replicate 48 (92 : UInt8)) = false :=
      beq_eq_false_iff_ne.mpr (different 92 (by decide))
    have h163 : (secretPad a == List.replicate 48 (163 : UInt8)) = false :=
      beq_eq_false_iff_ne.mpr (different 163 (by decide))
    simp only [isHmacOuterPad,h92,h163,Bool.false_or]

theorem byte48_not_hmac_pad (a : Bytes) (v : UInt8)
    (at48 : a[48]? = some v)
    (ne54 : v ≠ 54) (ne201 : v ≠ 201)
    (ne92 : v ≠ 92) (ne163 : v ≠ 163) :
    isHmacInnerPad a = false ∧ isHmacOuterPad a = false := by
  have padByte : (secretPad a)[32]? = some v :=
    (secretPad_byte32 a).trans at48
  have different (c : UInt8) (ne : v ≠ c) :
      secretPad a ≠ List.replicate 48 c := by
    intro same
    have byte := congrArg (·[32]?) same
    simp [padByte] at byte
    exact ne byte
  constructor
  · have h54 : (secretPad a == List.replicate 48 (54 : UInt8)) = false :=
      beq_eq_false_iff_ne.mpr (different 54 ne54)
    have h201 : (secretPad a == List.replicate 48 (201 : UInt8)) = false :=
      beq_eq_false_iff_ne.mpr (different 201 ne201)
    simp only [isHmacInnerPad,h54,h201,Bool.false_or]
  · have h92 : (secretPad a == List.replicate 48 (92 : UInt8)) = false :=
      beq_eq_false_iff_ne.mpr (different 92 ne92)
    have h163 : (secretPad a == List.replicate 48 (163 : UInt8)) = false :=
      beq_eq_false_iff_ne.mpr (different 163 ne163)
    simp only [isHmacOuterPad,h92,h163,Bool.false_or]

theorem selection_inner_pad_seed (r seed root : Node) (framed : Bytes) :
    (secretPad (r.val ++ seed.val ++ root.val ++ framed)).take 16 =
      seed.val := by
  simp [secretPad,r.property,List.take_take,seed.property]

/-- The framed selection inner input cannot match any seed-bearing shape
    when the public seed is nonzero. Its byte 48 is the framing zero byte. -/
theorem selection_inner_not_seed_bearing
    (r seed root : Node) (framed : Bytes)
    (framing : framed[0]? = some 0)
    (nonzero : seed.val ≠ List.replicate 16 0) :
    ¬ IsSeedBearing (r.val ++ seed.val ++ root.val ++ framed) := by
  let a := r.val ++ seed.val ++ root.val ++ framed
  have byte48 : a[48]? = some 0 := by
    simpa [a] using (selection_inner_byte48 r seed root framed).trans framing
  obtain ⟨notInner,notOuter⟩ := zero_byte48_not_hmac_pad a byte48
  have notPrfPad : secretPad a ≠ List.replicate 48 0 := by
    intro same
    have headEq := congrArg (·.take 16) same
    rw [selection_inner_pad_seed] at headEq
    simp at headEq
    exact nonzero headEq
  intro bearing
  rcases bearing with ⟨_,inner⟩ | ⟨_,outer⟩ | ⟨_,pad,_⟩
  · rw [notInner] at inner
    cases inner
  · rw [notOuter] at outer
    cases outer
  · exact notPrfPad pad

/-- A stateful descriptor at a leaf whose height is outside the four HMAC
    pad bytes is also disjoint from the seed-bearing shapes. -/
theorem message_inner_not_seed_bearing
    (r seed root : Node) (p : Position) (framed : Bytes)
    (nonzero : seed.val ≠ List.replicate 16 0)
    (ne54 : p.height ≠ 54) (ne201 : p.height ≠ 201)
    (ne92 : p.height ≠ 92) (ne163 : p.height ≠ 163) :
    ¬ IsSeedBearing
      (r.val ++ seed.val ++ root.val ++ p.bytes ++ framed) := by
  let a := r.val ++ seed.val ++ root.val ++ p.bytes ++ framed
  have byte48 : a[48]? = some p.height := by
    simpa [a,List.append_assoc,Position.bytes] using
      selection_inner_byte48 r seed root (p.bytes ++ framed)
  have padSeed : (secretPad a).take 16 = seed.val := by
    simpa only [a,List.append_assoc] using
      selection_inner_pad_seed r seed root (p.bytes ++ framed)
  obtain ⟨notInner,notOuter⟩ :=
    byte48_not_hmac_pad a p.height byte48 ne54 ne201 ne92 ne163
  have notPrfPad : secretPad a ≠ List.replicate 48 0 := by
    intro same
    have headEq := congrArg (·.take 16) same
    rw [padSeed] at headEq
    simp at headEq
    exact nonzero headEq
  change ¬ IsSeedBearing a
  intro bearing
  rcases bearing with ⟨_,inner⟩ | ⟨_,outer⟩ | ⟨_,pad,_⟩
  · rw [notInner] at inner
    cases inner
  · rw [notOuter] at outer
    cases outer
  · exact notPrfPad pad

end Shrincs.Security.ROM.FirstHidden
