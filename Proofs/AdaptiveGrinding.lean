import Proofs.GrindingFailure

namespace Shrincs.Security.Grinding

abbrev Tape := List (List Nat)

/-- The known words are chosen before drawing the fresh counter outputs.
    The unused prefix of the random tape keeps the sample space fixed. -/
def complete (known random : Tape) : Tape := known ++ random.drop known.length

/-- Counter order affects which word wins, but exhaustion is invariant under
    grouping the previously observed counters, wherever they occur. -/
theorem grind_partition (oracle : UInt16 → Node) (known fresh : Tape)
    (split : (observations oracle).Perm (known ++ fresh)) :
    WotsC.grind (fun c => wotsDigits (oracle c)) 0 65536 = none ↔
      known.all reject && fresh.all reject := by
  rw [grind_observations, split.all_eq, List.all_append]

/-- Partition the actual BIP observation sequence using any set of counter indices. -/
theorem bip_counter_partition (oracle : UInt16 → Node) (exposed : Fin 65536 → Bool) :
    let digits := fun i : Fin 65536 =>
      (oracle i.val.toUInt16).val.flatMap fun b => [b.toNat/16,b.toNat%16]
    let counters := List.finRange 65536
    (observations oracle).Perm
      (((counters.filter exposed).map digits) ++ ((counters.filter (fun i => !exposed i)).map digits)) := by
  dsimp only
  rw [← List.map_append]
  have perm := (List.filter_append_perm exposed (List.finRange 65536)).symm
  let digits := fun i : Fin 65536 => (oracle i.val.toUInt16).val.flatMap fun b => [b.toNat/16,b.toNat%16]
  have eq : observations oracle = (List.finRange 65536).map digits := by
    simp only [observations,List.finRange,List.map_ofFn,Function.comp_def,digits]
  rw [eq]
  exact perm.map _

private theorem count_drop (domain : List α) (p : List α → Bool) (k n : Nat) :
    (draws domain (k+n)).countP (fun xs => p (xs.drop k)) =
      domain.length^k * (draws domain n).countP p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add,draws,List.countP_flatMap]
    simp [Function.comp_def,List.countP_map,List.map_const',ih,Nat.pow_succ,Nat.mul_left_comm,Nat.mul_assoc]

attribute [local irreducible] words draws

private theorem word_space : (words 32).length = space := (words_length 32).trans (by decide)

theorem suffix_failure_count (slots cap : Nat) (h : cap ≤ slots) :
    (draws (words 32) slots).countP (fun tape => (tape.drop cap).all reject) =
      space^cap * failedTapes (slots-cap) := by
  have eq := count_drop (words 32) (fun t => t.all reject) cap (slots-cap)
  rw [Nat.add_sub_of_le h,word_space,failure_count] at eq
  exact eq

/-- Exact conditional numerator for a single search out of space^slots padded tapes. -/
theorem conditioned_failure_count (slots : Nat) (known : Tape) (h : known.length ≤ slots) :
    (draws (words 32) slots).countP (fun tape => (complete known tape).all reject) =
      if known.all reject then space^known.length * failedTapes (slots-known.length) else 0 := by
  cases hk : known.all reject <;> simp [complete,hk,suffix_failure_count _ _ h]

/-- Each round may choose its exposed words using the entire state accumulated so far.
    Updating the state may inspect all outputs of the completed round. -/
def anyExhausted (known : σ → Tape) (update : σ → Tape → σ) (state : σ) : List Tape → Bool
  | [] => false
  | tape :: rest =>
    let outputs := complete (known state) tape
    outputs.all reject || anyExhausted known update (update state outputs) rest

private theorem anyExhausted_suffix (known : σ → Tape) (update : σ → Tape → σ)
    (cap : Nat) (limited : ∀ s, (known s).length ≤ cap) (state : σ) (tapes : List Tape)
    (h : anyExhausted known update state tapes) :
    tapes.any (fun tape => (tape.drop cap).all reject) := by
  induction tapes generalizing state with
  | nil => cases h
  | cons tape rest ih =>
    rcases Bool.or_eq_true_iff.mp h with now | later
    · apply Bool.or_eq_true_iff.mpr; left
      have tail := (Bool.and_eq_true_iff.mp (List.all_append ▸ now : (known state).all reject &&
        (tape.drop (known state).length).all reject)).2
      exact List.all_eq_true.mpr fun w hw => List.all_eq_true.mp tail w
        ((List.drop_suffix_drop_left tape (limited state)).sublist.subset hw)
    · exact Bool.or_eq_true_iff.mpr (Or.inr (ih _ later))

private theorem any_count (domain : List α) (bad : α → Bool) (n : Nat) :
    (draws domain n).countP (fun tape => tape.any bad) =
      domain.length^n - (domain.length - domain.countP bad)^n := by
  have complement (xs : List α) :
      xs.countP (fun x => !bad x) = xs.length - xs.countP bad := by
    have h := List.length_eq_countP_add_countP bad (l := xs)
    simpa using (show xs.countP (fun x => decide (¬bad x = true)) = xs.length - xs.countP bad by omega)
  have split := List.length_eq_countP_add_countP (fun tape : List α => tape.any bad) (l := draws domain n)
  have good (tape : List α) : decide (¬tape.any bad = true) = tape.all (fun x => !bad x) := by
    induction tape <;> simp_all
  simp only [good,draws_all,complement,draws_length] at split
  omega

/-- Worst-case number of experiments with at least one exhaustion. Every round
    uses a fresh independent tape. Prior outputs for that round can be arbitrary. -/
theorem adaptive_failure_bound (slots cap rounds : Nat) (hcap : cap ≤ slots)
    (known : σ → Tape) (update : σ → Tape → σ) (state : σ) (limited : ∀ s, (known s).length ≤ cap) :
    let domain := draws (words 32) slots
    let total := space^slots
    let failing := space^cap * failedTapes (slots-cap)
    (draws domain rounds).countP (anyExhausted known update state) ≤
      total^rounds - (total-failing)^rounds := by
  apply Nat.le_trans (List.countP_mono_left (fun ts _ => anyExhausted_suffix known update cap limited state ts))
  rw [any_count,draws_length,word_space,suffix_failure_count _ _ hcap]
  exact Nat.le_refl _

private theorem union_power (good bad n : Nat) :
    ((good+bad)^n - good^n)*(good+bad) ≤ (good+bad)^n*(n*bad) := by
  let d := good+bad
  change (d^n - good^n)*d ≤ d^n*(n*bad)
  induction n with
  | zero => simp
  | succ n ih =>
    have g := Nat.pow_le_pow_left (Nat.le_add_right good bad) n
    change good^n ≤ d^n at g
    have diff : d^(n+1) - good^(n+1) = (d^n-good^n)*d + good^n*bad := by
      rw [Nat.pow_succ,Nat.pow_succ,Nat.sub_mul]
      have eq : good^n*d = good^n*good + good^n*bad := Nat.mul_add ..
      have ge := Nat.mul_le_mul_right d g
      omega
    rw [diff,Nat.add_mul]
    have first := Nat.mul_le_mul_right d ih
    have second := Nat.mul_le_mul_right d (Nat.mul_le_mul_right bad g)
    calc
      _ ≤ d^n*(n*bad)*d + d^n*bad*d := Nat.add_le_add first second
      _ = _ := by simp only [Nat.pow_succ,Nat.succ_mul,Nat.mul_add]; ac_rfl

/-- The union bound in integer form. Dividing by the number of campaigns and
    by space^(slots-cap) gives rounds*((space-accepted)/space)^(slots-cap). -/
theorem adaptive_union_bound (slots cap rounds : Nat) (hcap : cap ≤ slots)
    (known : σ → Tape) (update : σ → Tape → σ) (state : σ) (limited : ∀ s, (known s).length ≤ cap) :
    let campaigns := draws (draws (words 32) slots) rounds
    campaigns.countP (anyExhausted known update state) * space^(slots-cap) ≤
      campaigns.length * (rounds * failedTapes (slots-cap)) := by
  dsimp only
  let d := space^slots
  let f := space^cap * failedTapes (slots-cap)
  have hf : f ≤ d := by
    dsimp only [f]
    rw [← suffix_failure_count _ _ hcap]
    simpa only [draws_length,word_space,d] using
      (List.countP_le_length (p := fun tape : Tape => (tape.drop cap).all reject) (l := draws (words 32) slots))
  have u := union_power (d-f) f rounds
  rw [Nat.sub_add_cancel hf] at u
  have a := adaptive_failure_bound slots cap rounds hcap known update state limited
  have bound := Nat.le_trans (Nat.mul_le_mul_right d a) u
  have factor : d = space^cap * space^(slots-cap) := by
    dsimp [d]; rw [← Nat.pow_add,Nat.add_sub_of_le hcap]
  rw [draws_length,draws_length,word_space]
  apply Nat.le_of_mul_le_mul_left (c := space^cap) _ (Nat.pow_pos (by decide : 0 < space))
  change _ ≤ space^cap * (d^rounds * (rounds * failedTapes (slots-cap)))
  calc
    _ = _ * d := by rw [factor]; ac_rfl
    _ ≤ d^rounds * (rounds * f) := bound
    _ = _ := by dsimp only [f]; ac_rfl

set_option exponentiation.threshold 2000 in
theorem fresh_after_1024 : failedTapes 64512 * 2^1428 < space^64512 := by
  simpa only [show 256*252 = 64512 by decide] using block_failure_bound 252 1428 (by decide)

private theorem scale_union {count total denominator failures rounds budget weight : Nat}
    (bound : count * denominator ≤ total * (rounds * failures))
    (limit : rounds ≤ budget) (single : failures * (budget * weight) < denominator)
    (positive : 0 < total) : count * weight < total := by
  have coarse := Nat.le_trans bound (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right failures limit))
  have strict := Nat.mul_lt_mul_of_pos_left single positive
  have scaled := Nat.mul_le_mul_right weight coarse
  have lt : denominator * (count*weight) < denominator * total := by
    calc
      _ = (count*denominator)*weight := by ac_rfl
      _ ≤ (total*(budget*failures))*weight := scaled
      _ = total * (failures*(budget*weight)) := by ac_rfl
      _ < total*denominator := strict
      _ = _ := Nat.mul_comm ..
  exact Nat.lt_of_mul_lt_mul_left lt

set_option exponentiation.threshold 100000 in
/-- At most 2^32 searches, each with at most 1,024 previously exposed counters. -/
theorem bip_adaptive_example (rounds : Nat) (limit : rounds ≤ 2^32)
    (known : σ → Tape) (update : σ → Tape → σ) (state : σ) (limited : ∀ s, (known s).length ≤ 1024) :
    let campaigns := draws (draws (words 32) 65536) rounds
    campaigns.countP (anyExhausted known update state) * 2^1396 < campaigns.length := by
  have bound := adaptive_union_bound 65536 1024 rounds (by decide) known update state limited
  apply scale_union bound limit
  · have coeff : (2:Nat)^1428 = 2^32 * 2^1396 := Nat.pow_add 2 32 1396
    simpa only [show 65536-1024 = 64512 by decide, ← coeff] using fresh_after_1024
  · rw [draws_length,draws_length,word_space]
    exact Nat.pow_pos (n := rounds) (Nat.pow_pos (n := 65536) (by decide : 0 < space))

end Shrincs.Security.Grinding
