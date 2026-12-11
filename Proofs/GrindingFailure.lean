import Scheme.StatefulSign

namespace Shrincs.Security.Grinding

/-- All equiprobable digit sequences, with multiplicity one per sequence. -/
def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range 16).flatMap fun d => (words n).map (d :: ·)

theorem words_length (n) : (words n).length = 16^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, List.length_flatMap, ih, List.map_const', Nat.pow_succ, Nat.mul_comm]; omega

private theorem sum_scale (f : α → Nat) (xs : List α) (a) :
    (xs.map fun x => a*f x).sum = a*(xs.map f).sum := by
  induction xs <;> simp [*, Nat.mul_add]

private theorem flat_sum (xs : List α) (f : α → List Nat) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs <;> simp [*]

/-- Evaluate the digit-sum generating polynomial at a radix larger than the entire sample space. -/
theorem generating (b n : Nat) :
    ((words n).map fun ds => b^ds.sum).sum = ((List.range 16).map (b^·)).sum^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [words, List.map_flatMap, flat_sum, List.map_map, Function.comp_def, List.sum_cons,
      Nat.pow_add, sum_scale, ih, Nat.pow_succ]
    simpa [Nat.mul_comm] using sum_scale (b^·) (List.range 16) (((List.range 16).map (b^·)).sum^n)

private theorem split_coefficient (b k : Nat) (xs : List Nat) (hb : 0 < b) :
    ∃ hi lo, (xs.map (b^·)).sum = hi*b^(k+2) + xs.count (k+1)*b^(k+1) + lo ∧ lo ≤ xs.length*b^k := by
  induction xs with
  | nil => exact ⟨0,0,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨hi,lo,eq,small⟩ := ih
    by_cases mid : x = k+1
    · subst x
      exact ⟨hi,lo,by simp [eq,Nat.succ_mul]; omega, by simp [Nat.succ_mul]; omega⟩
    · have ne : (x == k+1) = false := by simpa using mid
      simp only [List.map_cons, List.sum_cons, List.count_cons, ne, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero, List.length_cons, Nat.succ_mul, eq]
      by_cases h : k+2 ≤ x
      · refine ⟨hi+b^(x-(k+2)),lo,?_,by omega⟩
        rw [Nat.add_mul, ← Nat.pow_add, Nat.sub_add_cancel h]; omega
      · refine ⟨hi,lo+b^x,by omega,?_⟩
        have := Nat.pow_le_pow_right hb (show x ≤ k by omega)
        omega

private theorem coefficient (b k : Nat) (xs : List Nat) (lt : xs.length < b) :
    (xs.map (b^·)).sum / b^(k+1) % b = xs.count (k+1) := by
  obtain ⟨hi,lo,h,small⟩ := split_coefficient b k xs (by omega)
  have low : lo < b^(k+1) := by
    rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.lt_of_le_of_lt small (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (by omega)))
  have hc := List.count_le_length (a := k+1) (l := xs)
  rw [h, Nat.pow_succ b (k+1), Nat.mul_comm (b^(k+1)) b, ← Nat.mul_assoc, ← Nat.add_mul,
    Nat.add_comm _ lo, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt low, Nat.zero_add,
    Nat.mul_comm hi b, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

def space := 2^128
def accepted := 5181241160064611531897369560287267312

theorem count_accept : ((words 32).map List.sum).count 240 = accepted := by
  let b := 2^129
  have digit := coefficient b 239 ((words 32).map List.sum) (by rw [List.length_map, words_length]; decide)
  rw [List.map_map] at digit
  change ((words 32).map (fun ds => b^ds.sum)).sum / b^240 % b = _ at digit
  rw [generating] at digit
  exact digit.symm.trans (by decide)

/-- Count of failing tapes for independent fresh draws, without constructing the tape space. -/
def failedTapes (attempts : Nat) := (space-accepted)^attempts

theorem grind_none_iff (test : UInt16 → Option (List Nat)) (start fuel : Nat) :
    WotsC.grind test start fuel = none ↔ ∀ j < fuel, test (start+j).toUInt16 = none := by
  induction fuel generalizing start with
  | zero => simp [WotsC.grind]
  | succ n ih =>
    simp only [WotsC.grind]
    cases h : test start.toUInt16 with
    | none =>
      rw [ih]; constructor
      · intro all j hj
        cases j with
        | zero => simpa using h
        | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using all j (by omega)
      · intro all j hj
        simpa [Nat.add_assoc, Nat.add_comm 1] using all (j+1) (by omega)
    | some ds =>
      simp only [reduceCtorEq, false_iff]
      intro all
      have := all 0 (by omega)
      simp [h] at this

/-- Pair consecutive high and low nibbles in BIP order. -/
def pack : List Nat → Bytes
  | a :: b :: ds => (16*a+b).toUInt8 :: pack ds
  | _ => []

private theorem pack_spec {ds : List Nat} (len : ds.length = 2*n) (bound : ∀ d ∈ ds, d < 16) :
    (pack ds).length = n ∧ (pack ds).flatMap (fun b => [b.toNat/16,b.toNat%16]) = ds := by
  induction n generalizing ds with
  | zero => simp_all [pack]
  | succ n ih =>
    cases ds with
    | nil => simp at len
    | cons a ds => cases ds with
      | nil => simp at len; omega
      | cons b ds =>
        have ha := bound a (by simp)
        have hb := bound b (by simp)
        obtain ⟨hl,hd⟩ := ih (ds := ds) (by simp at len; omega) (fun d h => bound d (by simp [h]))
        simp [pack,hl,hd,Nat.mod_eq_of_lt (show 16*a+b < 256 by omega)]
        omega

theorem mem_words {ds n} : ds ∈ words n ↔ ds.length = n ∧ ∀ d ∈ ds, d < 16 := by
  induction n generalizing ds with
  | zero => cases ds <;> simp [words]
  | succ n ih =>
    cases ds with
    | nil => simp [words]
    | cons d ds => simp [words,ih]; grind

private def unpack (bs : Bytes) := bs.flatMap (fun b => [b.toNat/16,b.toNat%16])

private theorem pack_unpack (bs : Bytes) : pack (unpack bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (16*(b.toNat/16)+b.toNat%16).toUInt8 :: pack (unpack bs) = b :: bs
    rw [show 16*(b.toNat/16)+b.toNat%16 = b.toNat by omega,ih]
    simp

theorem bytes_outcome (w : Node) : ∃ ds ∈ words 32, pack ds = w.val := by
  refine ⟨unpack w.val,mem_words.mpr ⟨?_,?_⟩,pack_unpack _⟩
  · simp [unpack,List.length_flatMap,List.map_const',w.property]
  · intro d hd
    obtain ⟨b,_,h⟩ := List.mem_flatMap.mp hd
    have := b.toNat_lt
    simp at h
    rcases h with rfl | rfl <;> omega

/-- Every ideal digit outcome packs to a BIP word with exactly that acceptance decision. -/
theorem bip_word {ds} (hd : ds ∈ words 32) :
    ∃ w : Node, w.val = pack ds ∧ wotsDigits w = (if ds.sum = 240 then some ds else none) := by
  obtain ⟨sz,ds'⟩ := mem_words.mp hd
  obtain ⟨len,dec⟩ := pack_spec (n := 16) sz ds'
  exact ⟨⟨pack ds,len⟩,rfl,by simp [wotsDigits,dec,Params.targetSum]⟩

def draws (domain : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => domain.flatMap fun x => (draws domain n).map (x :: ·)

private theorem step_count (xs : List α) (rest : List (List α)) (p : α → Bool) :
    (xs.flatMap fun x => rest.map (x :: ·)).countP (fun tape => tape.all p) =
      xs.countP p * rest.countP (fun tape => tape.all p) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp [ih,List.countP_map,Function.comp_def,hx,Nat.succ_mul,Nat.add_comm]

theorem draws_all (domain : List α) (p : α → Bool) (n) :
    (draws domain n).countP (fun tape => tape.all p) = (domain.countP p)^n := by
  induction n with
  | zero => simp [draws]
  | succ n ih => rw [draws,step_count,ih,Nat.pow_succ,Nat.mul_comm]

def reject (ds : List Nat) := !(ds.sum == 240)

attribute [local irreducible] words draws

private theorem reject_count (xs : List (List Nat)) :
    xs.countP reject = xs.length - (xs.map List.sum).count 240 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := List.count_le_length (a := 240) (l := xs.map List.sum)
    simp only [List.length_map] at h
    by_cases eq : x.sum = 240 <;> simp [List.countP_cons,reject,eq] at * <;> omega

theorem failure_count (n) :
    (draws (words 32) n).countP (fun tape => tape.all reject) = failedTapes n := by
  rw [draws_all,reject_count,count_accept,words_length]
  rfl

private theorem ratio_compose (f d u s n groups weight : Nat)
    (h : f^n*s ≤ d^n*u) (hu : u^groups*weight < s^groups) (hd : 0 < d) :
    f^(n*groups)*weight < d^(n*groups) := by
  have a := Nat.pow_le_pow_left h groups
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at a
  have b := Nat.mul_lt_mul_of_pos_left hu (Nat.pow_pos (n := n*groups) hd)
  have c := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right weight a) (by simpa [Nat.mul_assoc] using b)
  exact Nat.lt_of_mul_lt_mul_left (a := s^groups) (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using c)

/-- 84,545,204 / 2^32 bounds the failure probability of 256 fresh draws.
    Raising this rational certificate keeps numerical proofs small. -/
theorem block_failure_bound (groups bits : Nat)
    (certificate : 84545204^groups * 2^bits < (2^32)^groups) :
    failedTapes (256*groups) * 2^bits < space^(256*groups) :=
  ratio_compose (space-accepted) space 84545204 (2^32) 256 groups (2^bits)
    (by decide) certificate (by decide)

set_option exponentiation.threshold 100000 in
theorem bip_failure_bound : failedTapes 65536 * 2^1450 < space^65536 :=
  block_failure_bound 256 1450 (by decide)

theorem draws_length (domain : List α) (n) : (draws domain n).length = domain.length^n := by
  induction n with
  | zero => simp [draws]
  | succ n ih =>
    simp [draws,List.length_flatMap,ih,List.map_const',Nat.pow_succ,Nat.mul_comm]

/-- The common-denominator probability statement for ideal, independent counter outputs. -/
theorem ideal_grind_failure :
    (draws (words 32) 65536).countP (fun tape => tape.all reject) * 2^1450 <
      (draws (words 32) 65536).length := by
  rw [failure_count,draws_length,words_length,show 16^32 = space by decide]
  exact bip_failure_bound

/-- The observation tape for exactly the counter traversal in the BIP signer. -/
def observations (oracle : UInt16 → Node) :=
  List.ofFn fun i : Fin 65536 =>
    (oracle i.val.toUInt16).val.flatMap fun b => [b.toNat/16,b.toNat%16]

theorem grind_observations (oracle : UInt16 → Node) :
    WotsC.grind (fun c => wotsDigits (oracle c)) 0 65536 = none ↔
      (observations oracle).all reject = true := by
  rw [grind_none_iff,List.all_eq_true]
  simp only [observations,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff]
  constructor
  · intro h i
    have bad := h i.val i.isLt
    simp only [Nat.zero_add,wotsDigits,Params.targetSum] at bad
    simpa [reject] using (show _ ≠ 240 by split at bad <;> simp_all)
  · intro h j hj
    have bad := h ⟨j,hj⟩
    simp [reject] at bad
    simp [wotsDigits,Params.targetSum,bad]

theorem distinct_grind_inputs (seed p m) (i j : Fin 65536) (ne : i ≠ j) :
    grindInput seed p m i.val.toUInt16 ≠ grindInput seed p m j.val.toUInt16 := by
  intro eq
  have tailEq := (List.append_inj' eq (by rfl)).2
  simp [← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow] at tailEq
  have hi := i.isLt
  have hj := j.isLt
  exact ne (Fin.ext (by omega))

end Shrincs.Security.Grinding
