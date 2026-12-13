import Proofs.SeedFiberCoupling

namespace Shrincs.Security.ROM.FirstHidden

set_option exponentiation.threshold 512

/-- Each 128-bit entropy word has a unique sixteen-byte encoding. -/
theorem seedNode_injective : Function.Injective seedNode := by
  intro a b equal
  apply Fin.ext
  have bytes : beBytes 16 a.val = beBytes 16 b.val :=
    congrArg Subtype.val equal
  have boundA : a.val < 256^16 := by
    have base : SeedRange = 256^16 := by decide
    simpa only [base] using a.isLt
  have boundB : b.val < 256^16 := by
    have base : SeedRange = 256^16 := by decide
    simpa only [base] using b.isLt
  have decoded := congrArg fromBytes bytes
  simpa only [from_beBytes 16 a.val boundA,
    from_beBytes 16 b.val boundB] using decoded

theorem countP_unique {α : Type} [DecidableEq α]
    (xs : List α) (nodup : xs.Nodup) (p : α → Bool)
    (unique : ∀ a b, p a = true → p b = true → a = b) :
    xs.countP p ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le 1
  | cons x rest ih =>
      have hx : x ∉ rest := (List.nodup_cons.mp nodup).1
      have hrest : rest.Nodup := (List.nodup_cons.mp nodup).2
      cases xp : p x with
      | false =>
          simp only [List.countP_cons,xp,Bool.false_eq_true,ite_false]
          exact ih hrest
      | true =>
          have zero : rest.countP p = 0 := by
            apply List.countP_eq_zero.mpr
            intro y mem yes
            exact hx (unique x y xp yes ▸ mem)
          simp only [List.countP_cons,xp,ite_true,zero]
          exact Nat.le_refl 1

/-- A fixed encoded sixteen-byte value matches at most one secret word. -/
theorem seedNode_single_fiber (target : Node) :
    (List.finRange SeedRange).countP
      (fun word => decide (seedNode word = target)) ≤ 1 := by
  apply countP_unique _ (List.nodup_finRange SeedRange) _
  intro a b ha hb
  have ea : seedNode a = target := of_decide_eq_true ha
  have eb : seedNode b = target := of_decide_eq_true hb
  exact seedNode_injective (ea.trans eb.symm)

private theorem xorBytes_injective (mask : UInt8) :
    Function.Injective (fun xs : Bytes => xs.map (· ^^^ mask)) := by
  intro xs ys equal
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y rest => simp at equal
  | cons x rest ih =>
      cases ys with
      | nil => simp at equal
      | cons y ys =>
          simp only [List.map_cons,List.cons.injEq] at equal
          obtain ⟨head,tail⟩ := equal
          have same : x = y := (UInt8.xor_left_inj mask).mp head
          cases same
          cases ih tail
          rfl

/-- HMAC's first sixteen bytes identify the secret PRF word even when the
    remaining input bytes differ between executions. -/
theorem hmac_prefix_seed_unique (mask : UInt8)
    (left right : Node) (tailL tailR : Bytes)
    (equal : left.val.map (· ^^^ mask) ++ tailL =
      right.val.map (· ^^^ mask) ++ tailR) : left = right := by
  have first := congrArg (List.take 16) equal
  simp only [List.take_append, List.length_map,left.property,
    right.property,Nat.sub_self,List.take_zero,List.append_nil] at first
  have takeL : (left.val.map (· ^^^ mask)).take 16 =
      left.val.map (· ^^^ mask) := List.take_of_length_le (by
        simp [left.property])
  have takeR : (right.val.map (· ^^^ mask)).take 16 =
      right.val.map (· ^^^ mask) := List.take_of_length_le (by
        simp [right.property])
  rw [takeL,takeR] at first
  exact Subtype.ext (xorBytes_injective mask first)

/-- An addressed PRF call's final sixteen bytes identify the secret seed
    when its public prefix has the fixed 86-byte SHRINCS framing length. -/
theorem addressed_secret_suffix_unique
    (prefixL prefixR : Bytes) (left right : Node)
    (sizeL : prefixL.length = 86) (sizeR : prefixR.length = 86)
    (equal : prefixL ++ left.val = prefixR ++ right.val) :
    left = right := by
  have suffix := congrArg (List.drop 86) equal
  simp only [List.drop_append,sizeL,sizeR,Nat.sub_self,
    List.drop_zero] at suffix
  have dropL : prefixL.drop 86 = [] := List.drop_eq_nil_of_le (by omega)
  have dropR : prefixR.drop 86 = [] := List.drop_eq_nil_of_le (by omega)
  rw [dropL,dropR,List.nil_append] at suffix
  exact Subtype.ext suffix

/-- The first sixteen raw HMAC bytes leave at most one candidate PRF word
    for either the inner or the outer XOR mask. -/
theorem hmac_prefix_single_fiber (mask : UInt8) (target : Bytes) :
    (List.finRange SeedRange).countP (fun word =>
      decide ((seedNode word).val.map (· ^^^ mask) = target.take 16)) ≤ 1 := by
  apply countP_unique _ (List.nodup_finRange SeedRange) _
  intro a b ha hb
  have ea : (seedNode a).val.map (· ^^^ mask) = target.take 16 :=
    of_decide_eq_true ha
  have eb : (seedNode b).val.map (· ^^^ mask) = target.take 16 :=
    of_decide_eq_true hb
  exact seedNode_injective (Subtype.ext
    (xorBytes_injective mask (ea.trans eb.symm)))

/-- The final sixteen bytes of a fixed-width addressed PRF input leave at
    most one candidate secret seed word. -/
theorem addressed_suffix_single_fiber (target : Bytes) :
    (List.finRange SeedRange).countP (fun word =>
      decide ((seedNode word).val = (target.drop 86).take 16)) ≤ 1 := by
  apply countP_unique _ (List.nodup_finRange SeedRange) _
  intro a b ha hb
  have ea : (seedNode a).val = (target.drop 86).take 16 :=
    of_decide_eq_true ha
  have eb : (seedNode b).val = (target.drop 86).take 16 :=
    of_decide_eq_true hb
  exact seedNode_injective (Subtype.ext (ea.trans eb.symm))

end Shrincs.Security.ROM.FirstHidden
