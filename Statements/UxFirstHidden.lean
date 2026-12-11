import Statements.HiddenBudget
import Statements.BitcoinProfiles
import Proofs.KeygenAddresses

namespace Shrincs.Security.ROM.FirstHidden
open Shared Grinding
open Profiles (ux stateful)
set_option exponentiation.threshold 512
attribute [local irreducible] game DigestSpace.domain draws experiments

abbrev uxQueryCap : Nat := 697659
abbrev uxOperandCap : Nat := 2^19

/-- Arithmetic for a future causal fiber argument over the 292,368 actual
    UXMSS keygen draws and the two secret seed coordinates. This does not
    assert the missing adaptive coupling: it checks the union bound's budget
    once that coupling supplies at most one 128-bit fiber per query and slot. -/
theorem ux_keygen_fiber_budget :
    (Work.uxKeygenDraws + 2) * uxQueryCap ≤ 2^38 := by
  decide

theorem ux_keygen_fiber_target :
    (Work.uxKeygenDraws + 2) * uxQueryCap * 2^90 ≤ 2^128 := by
  rw [show (2 : Nat)^128 = 2^38 * 2^90 by rfl]
  exact Nat.mul_le_mul_right _ ux_keygen_fiber_budget

/-- Retain public opportunities up to and including the first match. Each
    opportunity is recorded before its query is answered. -/
def throughFirst : List Opportunity → List Opportunity
  | [] => []
  | row::rest => row :: if namesHidden row then [] else throughFirst rest

theorem throughFirst_length (rs : List Opportunity) : (throughFirst rs).length ≤ rs.length := by
  induction rs with
  | nil => simp [throughFirst]
  | cons x xs ih => cases h : namesHidden x <;> simp [throughFirst,h,ih]

theorem throughFirst_any (rs : List Opportunity) :
    (throughFirst rs).any namesHidden = rs.any namesHidden := by
  induction rs with
  | nil => rfl
  | cons x xs ih => cases h : namesHidden x <;> simp [throughFirst,h,ih]

/-- A prefix-only sample over all tapes. The cap makes this an event on
    the whole population, with budget-admitted winning hits as a subset. -/
def uxRows (A : Adversary n) (w : Trial n) :=
  (throughFirst (actualRows ux stateful A w.1 w.2.1 w.2.2)).take uxQueryCap

def uxWorlds (n : Nat) : List (Trial n) :=
  (experiments n uxQueryCap).map fun ((e,r),ds) => (e,r,ds)

theorem uxWorlds_length (n : Nat) : (uxWorlds n).length = total n uxQueryCap := by
  rw [uxWorlds,List.length_map,experiment_count]

def uxPrefixHit (A : Adversary n) (w : Trial n) := (uxRows A w).any namesHidden

def uxAdmitted (A : Adversary n) (w : Trial n) :=
  onTape (game ux stateful A w.1 w.2.1) (fun out _ last =>
    match out.2 with
    | none => false
    | some (t,x,_) => @within (world last) stateful out.1 t x) w.2.2

def uxAdmittedHit (A : Adversary n) (w : Trial n) :=
  uxAdmitted A w && actualHit ux stateful A w.1 w.2.1 w.2.2

def uxWinHit (A : Adversary n) (w : Trial n) :=
  won ux stateful A w.1 w.2.1 w.2.2 && actualHit ux stateful A w.1 w.2.1 w.2.2

theorem ux_winHit_admitted (A : Adversary n) (w : Trial n) :
    uxWinHit A w = true → uxAdmittedHit A w = true := by
  rcases w with ⟨e,r,ds⟩
  intro hit
  obtain ⟨win,hidden⟩ := Bool.and_eq_true_iff.mp hit
  refine Bool.and_eq_true_iff.mpr ⟨?_,hidden⟩
  simp only [won,onTape] at win
  simp only [uxAdmitted,onTape]
  cases h : (game ux stateful A e r).sample ⟨[],ds⟩ with
  | none => simp [h] at win
  | some res =>
    obtain ⟨⟨pk,out⟩,tr,last⟩ := res
    rcases out with _ | ⟨t,x,ok⟩
    · simp [h,accepted] at win
    cases ok with
    | false => simp [h,accepted] at win
    | true =>
      simp only [h,accepted,Option.any_some,Bool.and_eq_true] at win
      simpa only [h,Option.any_some] using win.1

theorem ux_admittedHit_prefix (A : Adversary n) (w : Trial n) :
    uxAdmittedHit A w = true → uxPrefixHit A w = true := by
  rcases w with ⟨e,r,ds⟩
  intro hit
  obtain ⟨admitted,hidden⟩ := Bool.and_eq_true_iff.mp hit
  have cap : Work.drawCap ux stateful = uxQueryCap := by decide
  simp only [uxAdmitted,onTape] at admitted
  simp only [actualHit] at hidden
  cases h : (game ux stateful A e r).sample ⟨[],ds⟩ with
  | none => simp [h] at hidden
  | some res =>
    obtain ⟨⟨pk,out⟩,tr,last⟩ := res
    rcases out with _ | ⟨t,x,ok⟩
    · simp [h] at admitted
    simp only [h,Option.any_some] at admitted hidden
    have len := admitted_rows h admitted
    rw [cap] at len
    rw [uxPrefixHit,uxRows,List.take_of_length_le (Nat.le_trans (throughFirst_length _) len),throughFirst_any]
    simp only [actualRows,h]
    exact hit_has_opportunity _ _ _ _ hidden

theorem ux_winHit_prefix (A : Adversary n) (w : Trial n) :
    uxWinHit A w = true → uxPrefixHit A w = true :=
  fun won => ux_admittedHit_prefix A w (ux_winHit_admitted A w won)

/-- A list of cohorts indexed by the public bytes about to be queried.
    It includes all completed samples, including failed forgery attempts. -/
def uxGroups (A : Adversary n) := groups ((uxWorlds n).flatMap (uxRows A))

private theorem rows_cap (A : Adversary n) (ws : List (Trial n)) :
    (ws.flatMap (uxRows A)).length ≤ ws.length * uxQueryCap := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have le : (uxRows A w).length ≤ uxQueryCap := by simp [uxRows,Nat.min_le_left]
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

private theorem ux_subset_certificate (A : Adversary n) (ws : List (Trial n))
    (fibers : Density (groups (ws.flatMap (uxRows A))) uxOperandCap) :
    ws.countP (uxPrefixHit A) * 2^89 ≤ ws.length := by
  have covered := exposure_bound ws (uxRows A) (uxPrefixHit A) (fun _ _ h => h)
  have bounded := Nat.le_trans (Nat.mul_le_mul_right _ covered) (density_bound _ _ _ fibers)
  have cap := rows_cap A ws
  rw [← group_size (ws.flatMap (uxRows A))] at cap
  have mul := Nat.le_trans bounded (Nat.mul_le_mul_right uxOperandCap cap)
  apply Nat.le_of_mul_le_mul_right (c := 2^39) _ (by decide)
  have lhs (x : Nat) : x * 2^89 * 2^39 = x * 2^128 := by rw [Nat.mul_assoc]
  rw [lhs]
  refine Nat.le_trans mul ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (show uxQueryCap*uxOperandCap ≤ 2^39 by decide)

/-- Numerical first-hit certificate in the ideal hash experiment, assuming
    concentration of the stopped query opportunities before win selection. -/
theorem ux_prefix_certificate (A : Adversary n)
    (fibers : Density (uxGroups A) uxOperandCap) :
    (uxWorlds n).countP (uxPrefixHit A) * 2^89 ≤ (uxWorlds n).length :=
  ux_subset_certificate A _ fibers

theorem ux_admitted_certificate (A : Adversary n)
    (fibers : Density (uxGroups A) uxOperandCap) :
    (uxWorlds n).countP (uxAdmittedHit A) * 2^89 ≤ total n uxQueryCap := by
  rw [← uxWorlds_length]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left (fun w _ => ux_admittedHit_prefix A w)))
    (ux_prefix_certificate A fibers)

theorem ux_winning_certificate (A : Adversary n)
    (fibers : Density (uxGroups A) uxOperandCap) :
    (uxWorlds n).countP (uxWinHit A) * 2^89 ≤ total n uxQueryCap := by
  rw [← uxWorlds_length]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left (fun w _ => ux_winHit_prefix A w)))
    (ux_prefix_certificate A fibers)

/-- Exact independent-operand benchmark with the same numerical work cap.
    Arbitrary adaptive equality guesses are allowed. -/
theorem ux_independent_certificate (p : Concrete.Guesser) :
    (draws DigestSpace.domain uxOperandCap).countP
        (fun ds => Concrete.guessHit (ds.map truncate16) uxQueryCap p) * 2^89 ≤
      DigestSpace.domain.length^uxOperandCap := by
  have h := Concrete.hidden_guesses p uxQueryCap uxOperandCap
  apply Nat.le_of_mul_le_mul_right (c := 2^39) _ (by decide)
  rw [Nat.mul_assoc,show (2:Nat)^89 * 2^39 = 2^128 by rfl]
  exact Nat.le_trans h (Nat.mul_le_mul_left (DigestSpace.domain.length^uxOperandCap)
    (show uxQueryCap*uxOperandCap ≤ 2^39 by decide))

/-- The tape includes the unused suffix, so this event covers collisions
    among all consumed fresh draws. -/
def uxTapeCollision (w : Trial n) : Bool :=
  decide (¬ (w.2.2.map truncate16).Nodup)

def uxCollisionFreeGroups (A : Adversary n) :=
  groups (((uxWorlds n).filter (fun w => !uxTapeCollision w)).flatMap (uxRows A))

theorem ux_tape_collision (n : Nat) :
    (uxWorlds n).countP uxTapeCollision * 2^89 ≤ (uxWorlds n).length := by
  have one := Probability.duplicate_game DigestSpace.domain truncate16 uxQueryCap (2^128)
    DigestSpace.prefix_fiber
  rw [DigestSpace.domain_length] at one
  let event : List Digest → Bool := fun ds => decide (¬ (ds.map truncate16).Nodup)
  let count := (draws DigestSpace.domain uxQueryCap).countP event
  let mass := DigestSpace.domain.length^uxQueryCap
  have perTape : count * 2^89 ≤ mass := by
    apply Nat.le_of_mul_le_mul_right (c := 2^256) _ (by decide)
    have h := Nat.mul_le_mul_right (2^89) one
    change count*2^256*2^89 ≤ (2^256)^uxQueryCap * (uxQueryCap*(uxQueryCap*2^128))*2^89 at h
    rw [Nat.mul_right_comm count]
    refine Nat.le_trans h ?_
    change _ ≤ DigestSpace.domain.length^uxQueryCap * 2^256
    rw [DigestSpace.domain_length,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (show uxQueryCap*(uxQueryCap*2^128)*2^89 ≤ 2^256 by decide)
  have counts : (uxWorlds n).countP uxTapeCollision = (tapes n).length * count := by
    unfold uxWorlds
    rw [List.countP_map]
    simp only [Function.comp_def]
    unfold experiments
    rw [List.countP_flatMap]
    have repeat_count (xs : List (Coins n)) :
        (xs.map (fun _ => count)).sum = xs.length*count := by
      induction xs with
      | nil => simp
      | cons er xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
    simpa only [List.countP_map,Function.comp_def,uxTapeCollision] using repeat_count (tapes n)
  rw [counts,uxWorlds_length,total,← sample_count,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ perTape

/-- Conditional certificate with the birthday loss discharged. The remaining
    premise concerns the stopped, collision-free query opportunities. -/
theorem ux_collision_free_certificate (A : Adversary n)
    (fibers : Density (uxCollisionFreeGroups A) uxOperandCap) :
    (uxWorlds n).countP (uxAdmittedHit A) * 2^88 ≤ total n uxQueryCap := by
  let ws := uxWorlds n
  let bad := uxTapeCollision (n := n)
  have split_count (xs : List (Trial n)) :
      xs.countP (uxPrefixHit A) ≤ xs.countP bad +
        (xs.filter (fun w => !bad w)).countP (uxPrefixHit A) := by
    induction xs with
    | nil => simp
    | cons w xs ih =>
      cases e : bad w <;> cases h : uxPrefixHit A w <;> simp [e,h] <;> omega
  have good := ux_subset_certificate A (ws.filter (fun w => !bad w)) fibers
  have bads := ux_tape_collision n
  have all := Nat.le_trans (List.countP_mono_left (fun w _ => ux_admittedHit_prefix A w)) (split_count ws)
  have totalBound := Nat.le_trans (Nat.mul_le_mul_right (2^89) all)
    (show _ ≤ ws.length + ws.length from by
      rw [Nat.add_mul]
      exact Nat.add_le_add bads (Nat.le_trans good (List.length_filter_le ..)))
  have doubled : ws.countP (uxAdmittedHit A) * 2^88 * 2 ≤ ws.length * 2 := by
    rw [Nat.mul_assoc,show (2:Nat)^88 * 2 = 2^89 by rfl,Nat.mul_two]
    exact totalBound
  rw [← uxWorlds_length]
  exact Nat.le_of_mul_le_mul_right (c := 2) doubled (by decide)


end Shrincs.Security.ROM.FirstHidden
