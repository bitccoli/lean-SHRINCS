import Model.HashTranscript

namespace Shrincs.Security

variable [HashSemantics]
open Stateless

/-- Big-endian positional value of a digit list. -/
def radixValue (base : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => base^ds.length*d + radixValue base ds

omit [HashSemantics] in
theorem radix_digits (x bits n : Nat) :
    radixValue (2^bits) (digits x bits n) = x % (2^bits)^n := by
  induction n with
  | zero => simp [digits,radixValue]; omega
  | succ n ih =>
    have cons : digits x bits (n+1) = ((x >>> (bits*n)) % 2^bits) :: digits x bits n := by
      simp [digits,List.range_succ]
    rw [cons,radixValue,digits_length,ih,Nat.pow_succ,Nat.mod_mul,Nat.shiftRight_eq_div_pow,Nat.pow_mul,Nat.add_comm]

omit [HashSemantics] in
private theorem radix_mono (base : Nat) (xs ys : List Nat) (sz : xs.length = ys.length)
    (le : ∀ z ∈ xs.zip ys, z.1 ≤ z.2) : radixValue base xs ≤ radixValue base ys := by
  induction xs generalizing ys with
  | nil => simp [radixValue]
  | cons x xs ih =>
    cases ys with
    | nil => simp at sz
    | cons y ys =>
      have hl := Nat.succ.inj sz
      simp only [radixValue,hl]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (le (x,y) (by simp)))
        (ih _ hl (fun z hz => le z (by simp [hz])))

omit [HashSemantics] in
private theorem msg_sum (x) : (digits x 4 32).sum ≤ 480 := by
  have aux (xs : List Nat) (h : ∀ d ∈ xs, d ≤ 15) : xs.sum ≤ 15*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := ih (fun d hd => h d (by simp [hd]))
      have := h x (by simp)
      simp only [List.sum_cons,List.length_cons,Nat.mul_succ]; omega
  apply Nat.le_trans (aux _ ?_) (by simp)
  intro d hd
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hd
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

attribute [local irreducible] digits fromBytes radixValue

omit [HashSemantics] in
/-- The checksum encoded as three big-endian nibbles prevents a strictly
    componentwise-increasing change of message at a WOTS-TW site. -/
theorem tw_antichain {u v : Node} (le : ∀ z ∈ (twDigits u).zip (twDigits v), z.1 ≤ z.2) : u = v := by
  let left := digits (fromBytes u.val) 4 32
  let right := digits (fromBytes v.val) 4 32
  have sz : left.length = right.length := by simp [left,right]
  unfold twDigits at le
  rw [List.zip_append sz] at le
  have sums := WotsC.ordered_sums sz (fun z hz => le z (List.mem_append_left _ hz))
  have ck := radix_mono 16 _ _ (show (digits (480-left.sum) 4 3).length =
      (digits (480-right.sum) 4 3).length by simp) (fun z hz => le z (List.mem_append_right _ hz))
  change radixValue (2^4) _ ≤ radixValue (2^4) _ at ck
  rw [radix_digits,radix_digits,Nat.mod_eq_of_lt (by omega : 480-left.sum < 4096),
      Nat.mod_eq_of_lt (by omega : 480-right.sum < 4096)] at ck
  have hl : left.sum ≤ 480 := msg_sum _
  have hr : right.sum ≤ 480 := msg_sum _
  have same := congrArg (radixValue (2^4)) (sums.2 (by omega))
  obtain ⟨ub,ur⟩ := beBytes_read u.val
  obtain ⟨vb,vr⟩ := beBytes_read v.val
  rw [u.property] at ub ur
  rw [v.property] at vb vr
  simp only [left,right,radix_digits,Nat.mod_eq_of_lt ub,Nat.mod_eq_of_lt vb] at same
  exact Subtype.ext (ur.symm.trans ((congrArg (beBytes 16) same).trans vr))

def ValidChains (k : WotsKey) (word : Node) (vs : List Node) :=
  vs.length = (k.digits word).length ∧ match k with
    | .sf _ => (wotsDigits word).isSome = true
    | .sl .. => True

/-- The first presentation is the logged one. The preimage targets exactly its
    disclosed chain value, at the step preceding the logged digit. -/
theorem endpoint_alternative (seed k w vs z ws)
    (a : ValidChains k w vs) (b : ValidChains k z ws) (diff : (w,vs) ≠ (z,ws))
    (eq : WotsC.endpoints (k.step seed) 0 (k.digits w) vs =
      WotsC.endpoints (k.step seed) 0 (k.digits z) ws) :
    Binding.StepCollision (k.step seed) ∨ Binding.StepPreimage (k.step seed) 0 (k.digits w) vs := by
  classical
  have ordered : (∀ t ∈ (k.digits w).zip (k.digits z), t.1 ≤ t.2) → w = z := by
    intro le
    cases k with
    | sl => exact tw_antichain le
    | sf p =>
      obtain ⟨ds,hd⟩ := Option.isSome_iff_exists.mp a.2
      obtain ⟨es,he⟩ := Option.isSome_iff_exists.mp b.2
      simp only [WotsKey.digits,hd,he,Option.getD_some] at le
      exact Binding.decoded_word_unique hd ((WotsC.encoding_antichain hd he le) ▸ he)
  by_cases same : w = z
  · subst z
    exact Or.inl (Binding.equal_digits_fork _ _ _ _ _ a.1 b.1 (fun h => diff (h ▸ rfl)) eq)
  · apply Binding.descending _ _ _ _ _ _ a.1 b.1 _ _ eq
    · cases k with
      | sf p =>
        obtain ⟨ds,hd⟩ := Option.isSome_iff_exists.mp a.2
        simpa only [WotsKey.digits,hd,Option.getD_some] using (WotsC.digit_facts hd).2.2
      | sl p i =>
        intro d hd
        rcases List.mem_append.mp hd with h | h <;> unfold digits at h <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;>
          exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    · apply Classical.byContradiction
      intro h
      exact same (ordered (fun t ht => Nat.le_of_not_gt (fun lt => h ⟨t,ht,lt⟩)))

end Shrincs.Security
