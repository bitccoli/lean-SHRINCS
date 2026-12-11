import Model.BudgetedAdversary
import Proofs.PrimitiveReduction
import Proofs.OracleRefinement

namespace Shrincs.Security.Concrete
open Shared DigestSpace
set_option exponentiation.threshold 512
attribute [local irreducible] domain Grinding.draws sha256 tapes samples

/-- Cold compression allowances for the challenger, separate from the
    adversary's direct plus final-verification budget. -/
structure Challenger where
  keygen : Nat
  signing : Nat

def targetCount (b : Budget) := 2 + 9216*(b.stateful+b.stateless)
def drawBudget (b : Budget) (c : Challenger) :=
  b.hash+c.keygen+c.signing+134659*(1+b.stateful+b.stateless)

def allowed (b : Budget) (c : Challenger) (tr : Trace) : Bool :=
  charge .keygen tr ≤ c.keygen && charge .signing tr ≤ c.signing &&
    charge .direct tr + charge .verification tr ≤ b.hash

def rawArchive (tr : Trace) (pk : StatefulPublicKey) (t : Transcript) (x : Triple) (o : Opening) :=
  tr.map Entry.input ++ publicInputs pk t x o

private theorem public_subset (tr pk t x o) : publicInputs pk t x o ⊆ rawArchive tr pk t x o :=
  fun ⦃_⦄ h => List.mem_append_right _ h

theorem archive_budget {l b A e r t x o} (played : @play _ coins l b A e r = some (t,x))
    (budget : within b (keyFromTape l e).publicKey t x = true)
    (opened : opening (keyFromTape l e).publicKey x = some o) (tr c) (work : allowed b c tr = true) :
    (rawArchive tr (keyFromTape l e).publicKey t x o).length ≤ drawBudget b c := by
  have replay := replay_budget played budget opened
  have tot := charge_partition tr
  have raw (ts : Trace) : ts.length ≤ chargeAll ts := by
    induction ts with
    | nil => exact Nat.le_refl 0
    | cons e es ih =>
      change es.length+1 ≤ Cost.blocks e.input.length + chargeAll es
      unfold Cost.blocks; omega
  have lim := raw tr
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at work
  simp only [rawArchive,List.length_append,List.length_map,drawBudget]; omega

/-- Before root comparison, the candidate supplies an eligible preimage of a
    public target. Its input is the unique observed input producing that prefix. -/
def Recovered (pk : StatefulPublicKey) (t : Transcript) (o : Opening) (bs : List Bytes) :=
  ∃ a ∈ bs, Binding.Hash16 a ∈ exposedTargets pk t ∧ Eligible pk t o a (Binding.Hash16 a) ∧
    ∀ b ∈ bs, Binding.Hash16 b = Binding.Hash16 a → b = a

inductive Event where | overflow | prefixPair | selectorPair | preimage
  deriving DecidableEq

noncomputable def flag (b : Budget) (c : Challenger) (tr : Trace) (pk : StatefulPublicKey)
    (t : Transcript) (x : Triple) (i : Event) : Bool := by
  classical exact within b pk t x && match opening pk x with
  | none => false
  | some o =>
    let bs := rawArchive tr pk t x o
    match i with
    | .overflow => !allowed b c tr
    | .prefixPair => allowed b c tr && decide (PrefixCollision bs)
    | .selectorPair => allowed b c tr && decide (SelectorCollision bs)
    | .preimage => allowed b c tr && decide (Recovered pk t o bs)

private theorem covers {b c tr pk t x} (h : wins b pk t x = true) : ∃ i, flag b c tr pk t x i = true := by
  classical
  have bud := (wins_iff.mp h).1
  obtain ⟨o,op,_,_⟩ := extract_witness h
  by_cases work : allowed b c tr = true
  case neg => exact ⟨.overflow,by simp [flag,bud,op,work]⟩
  let bs := rawArchive tr pk t x o
  have incl : ∀ o', opening pk x = some o' → publicInputs pk t x o' ⊆ bs := by
    intro o' opened; cases op.symm.trans opened; exact public_subset ..
  by_cases col : PrefixCollision bs
  · exact ⟨.prefixPair,by simpa [flag,bud,op,work] using col⟩
  rcases primitive_reduction h incl with clash | sel | ⟨o',op',a,ha,hit,elig⟩
  · contradiction
  · exact ⟨.selectorPair,by simpa [flag,bud,op,work] using sel⟩
  · cases op.symm.trans op'
    have recov : Recovered pk t o bs := ⟨a,ha,hit,elig,fun b hb eq => Classical.byContradiction
      fun ne => col ⟨b,hb,a,ha,ne,eq⟩⟩
    exact ⟨.preimage,by simpa [flag,bud,op,work] using recov⟩

abbrev Coin (n : Nat) := Fin (2^384) × Fin n

noncomputable def event (l : Layout) (b : Budget) (c : Challenger) (A : Adversary n) (i : Event)
    (er : Coin n) : Bool :=
  match play l b A er.1 er.2 with
  | none => false
  | some (t,x) => flag b c ((experiment l b A er.1 er.2).audit sha256).2 (keyFromTape l er.1).publicKey t x i

noncomputable def count (l : Layout) (b : Budget) (c : Challenger) (A : Adversary n) (i : Event) :=
  (tapes n).countP (event l b c A i)

theorem mixed_counts (l b c) (A : Adversary n) :
    winsCount l b A ≤ count l b c A .overflow + count l b c A .preimage +
      count l b c A .prefixPair + count l b c A .selectorPair := by
  let win := fun (er : Coin n) => trial l b A (fun k => wins b k.publicKey) er.1 er.2
  have cover (er : Coin n) (h : win er = true) : ∃ i, event l b c A i er = true := by
    cases p : play l b A er.1 er.2 with
    | none => simp [win,trial,p] at h
    | some pair =>
      obtain ⟨t,x⟩ := pair
      simp only [win,trial,p] at h
      obtain ⟨i,hi⟩ := covers (c := c) (tr := ((experiment l b A er.1 er.2).audit sha256).2) h
      exact ⟨i,by simpa [event,p] using hi⟩
  have union (xs : List (Coin n)) : xs.countP win ≤ xs.countP (event l b c A .overflow) +
      xs.countP (event l b c A .preimage) + xs.countP (event l b c A .prefixPair) +
      xs.countP (event l b c A .selectorPair) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.countP_cons]
      cases h : win a with
      | false => simp; omega
      | true =>
        obtain ⟨i,found⟩ := cover a h
        cases i <;> simp [found] <;> omega
  exact union (tapes n)

def idealPairs {β : Type} [DecidableEq β] (project : Digest → β) (q : Nat) :=
  (Grinding.draws domain q).countP fun xs => decide (¬(xs.map project).Nodup)

private theorem pair_count {β : Type} [DecidableEq β] (project : Digest → β) (q loss : Nat)
    (hf : ∀ y, domain.countP (fun x => decide (project x = y)) ≤ 2^128*loss) :
    idealPairs project q * 2^128 ≤ domain.length^q * (q*q*loss) := by
  have h := Probability.duplicate_game domain project q (2^128*loss) hf
  change idealPairs project q * domain.length ≤ _ at h
  apply Nat.le_of_mul_le_mul_right (c := 2^128) _ (by decide)
  calc
    _ = idealPairs project q * domain.length := by rw [domain_length,Nat.mul_assoc]
    _ ≤ _ := h
    _ = _ := by ac_rfl

theorem prefix_pairs (q) : idealPairs truncate16 q * 2^128 ≤ domain.length^q * (q*q) := by
  simpa using pair_count truncate16 q 1 (by simpa using prefix_fiber)

theorem selector_pairs (q) : idealPairs ForestCoverage.firstAddress q * 2^128 ≤ domain.length^q * (q*q*2^70) :=
  pair_count _ _ _ address_fiber

local instance : BEq Node := instBEqOfDecidableEq

/-- Independent fresh-output benchmark. Each target set is chosen before its
    draw and may depend on the entire history of preceding answers. -/
theorem fresh_targets (targets : σ → List Node) (update : σ → Digest → σ) (s : σ) (q T : Nat)
    (bounded : ∀ x, (targets x).length ≤ T) :
    (Grinding.draws domain q).countP (Probability.hits (fun x d => decide (truncate16 d ∈ targets x)) update s) *
      2^128 ≤ domain.length^q*(q*T) := by
  have h := Probability.target_game domain truncate16 targets update s q T (2^128) bounded prefix_fiber
  apply Nat.le_of_mul_le_mul_right (c := 2^128) _ (by decide)
  rw [Nat.mul_assoc,show 2^128 * 2^128 = domain.length by rw [domain_length]]
  exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))

/-- Excess probabilities have common unit 2^-128. The pair hypotheses compare
    the actual selected raw inputs to an IID tape long enough for every role.
    The preimage hypothesis separately prices recovery of an honest input. -/
structure Excess where
  preimage : Nat
  prefixPair : Nat
  selectorPair : Nat

def numerator (q targets : Nat) := q*targets + q*q + q*q*2^70

structure PrimitiveAssumptions (l : Layout) (b : Budget) (c : Challenger) (A : Adversary n) (ex : Excess) : Prop where
  preimage : count l b c A .preimage * 2^128 ≤ samples n * (drawBudget b c * targetCount b + ex.preimage)
  prefixPair : count l b c A .prefixPair * 2^128 * domain.length^(drawBudget b c) ≤
    samples n * (idealPairs truncate16 (drawBudget b c) * 2^128 + domain.length^(drawBudget b c) * ex.prefixPair)
  selectorPair : count l b c A .selectorPair * 2^128 * domain.length^(drawBudget b c) ≤
    samples n * (idealPairs ForestCoverage.firstAddress (drawBudget b c) * 2^128 +
      domain.length^(drawBudget b c) * ex.selectorPair)

private theorem transfer {real total q ideal bound slack : Nat}
    (h : real*2^128*domain.length^q ≤ total*(ideal*2^128 + domain.length^q*slack))
    (iid : ideal*2^128 ≤ domain.length^q*bound) : real*2^128 ≤ total*(bound+slack) := by
  have pos : 0 < domain.length^q := by rw [domain_length]; exact Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ pos
  apply Nat.le_trans h
  calc
    _ ≤ total*(domain.length^q*bound + domain.length^q*slack) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right iid _)
    _ = _ := by rw [← Nat.mul_add]; ac_rfl

theorem mixed_bound (l b c) (A : Adversary n) (ex : Excess) (h : PrimitiveAssumptions l b c A ex) :
    winsCount l b A * 2^128 ≤ count l b c A .overflow * 2^128 +
      samples n * (numerator (drawBudget b c) (targetCount b) + ex.preimage+ex.prefixPair+ex.selectorPair) := by
  have mix := Nat.mul_le_mul_right (2^128) (mixed_counts l b c A)
  have pre := h.preimage
  have hh := transfer h.prefixPair (prefix_pairs _)
  have hf := transfer h.selectorPair (selector_pairs _)
  simp only [Nat.add_mul] at mix
  apply Nat.le_trans mix
  have bound := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl (count l b c A .overflow * 2^128)) pre) hh) hf
  apply Nat.le_trans bound (Nat.le_of_eq ?_)
  simp only [numerator,Nat.mul_add]
  ac_rfl

/-- Closed-adversary entry point with explicit public-advice, local-work and
    register limits in addition to all four SHA query roles. -/
theorem machine_bound (n l b c code limits ex)
    (h : PrimitiveAssumptions l b c (Machine.adversary (n := n) code limits) ex) :
    let A := Machine.adversary (n := n) code limits
    winsCount l b A * 2^128 ≤ count l b c A .overflow * 2^128 +
      samples n * (numerator (drawBudget b c) (targetCount b) + ex.preimage+ex.prefixPair+ex.selectorPair) :=
  mixed_bound _ _ _ _ _ h

/-- One attempt per path, 2^16 adversarial blocks, 2^21 keygen and 2^23 signing
    blocks. Only the IID contribution is evaluated by this arithmetic theorem. -/
theorem mixed_example :
    let b : Budget := ⟨1,1,2^16⟩
    let c : Challenger := ⟨2^21,2^23⟩
    numerator (drawBudget b c) (targetCount b) * 2^11 < 2^128 := by decide

theorem mixed_example_bound (l) (A : Adversary n) (positive : 0 < n) (ex : Excess)
    (h : PrimitiveAssumptions l ⟨1,1,2^16⟩ ⟨2^21,2^23⟩ A ex) :
    winsCount l ⟨1,1,2^16⟩ A * 2^128 <
      count l ⟨1,1,2^16⟩ ⟨2^21,2^23⟩ A .overflow * 2^128 +
        samples n * (2^117 + ex.preimage + ex.prefixPair + ex.selectorPair) := by
  apply Nat.lt_of_le_of_lt (mixed_bound _ _ _ _ _ h)
  apply Nat.add_lt_add_left
  apply Nat.mul_lt_mul_of_pos_left
  · apply Nat.add_lt_add_right; apply Nat.add_lt_add_right; apply Nat.add_lt_add_right
    decide
  · rw [samples]
    exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) positive

end Shrincs.Security.Concrete
