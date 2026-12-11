import Proofs.TargetOrigins
import Proofs.ROMBound

namespace Shrincs.Security.ROM
open Shared Replay DigestSpace
set_option exponentiation.threshold 512
attribute [local irreducible] game keyFromTape keyProgram Oracle.generateKey Oracle.sign domain Grinding.draws

/-- Information used to reconstruct the guesses from the public verification
    transcript. Secret seeds and honest internal SHA operands are excluded. -/
structure View where
  publicKey : Bytes
  issued : List Triple
  candidate : Triple
  guesses : List Bytes

def viewAt (out : Output) (last : Table) : Option View := do
  let (t,x,_) ← out.2
  return ⟨out.1.bytes,t.issued,x,inputs (world last).digest (inspect out.1 x)⟩

/-- A public candidate supplies, at slot j, an input used by an honest
    producer of an exposed value. Eligibility excludes replay of a logged
    compressed gate and fixes the preceding WOTS address in the chain case. -/
noncomputable def guess (l : Layout) (e : Fin (2^384)) (j : Nat) (out : Output) (last : Table) : Bool := by
  classical
  letI := world last
  exact match out.2 with
  | none => false
  | some (t,x,_) => match opening out.1 x, (inputs evalHash (inspect out.1 x))[j]? with
    | some o,some a => decide (HonestInput (keyProgram l e) t a ∧ Binding.Hash16 a ∈ exposedTargets out.1 t ∧
        Eligible out.1 t o a (Binding.Hash16 a))
    | _,_ => false

theorem eligible_input [HashSemantics] {pk t x o a y} (op : opening pk x = some o) (h : Eligible pk t o a y) :
    a ∈ inputs evalHash (inspect pk x) := by
  rcases h with ⟨c,hc,rfl,_⟩ | ⟨k,w,vs,z,ws,_,hc,_,hm,_⟩
  · exact (inspect_capture op).2 _ hc List.mem_cons_self
  · exact (inspect_capture op).2 _ hc (List.mem_cons_of_mem _ hm)

theorem operand_guess {l b} {A : Adversary n} {e r tape out tr last}
    (run : (game l b A e r).sample ⟨[],tape⟩ = some (out,tr,last)) (event : operand out tr last = true) :
    ∃ j < 134659, guess l e j out last = true := by
  classical
  rcases out with ⟨pk,out⟩
  rcases out with _ | ⟨t,x,ok⟩
  · simp [operand] at event
  cases ok with
  | false => simp [operand] at event
  | true =>
    letI := world last
    obtain ⟨o,op,y,hy,row,prod,eligible,unique⟩ : OperandMatch pk t x tr := by simpa [operand] using event
    have au := sampled_audit run
    change (game l b A e r).audit evalHash = _ at au
    have outEq := congrArg Prod.fst au
    rw [audit_read] at outEq
    change (game l b A e r).read evalHash = (pk,some (t,x,true)) at outEq
    obtain ⟨a,ha,origin,val⟩ := target_origin outEq y hy
    simp only [inputs,au] at ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
    have hlookup (z) (hz : z ∈ tr) : Binding.Hash16 z.input = truncate16 z.output := by
      change truncate16 ((last.answers.lookup z.input).getD _) = _
      rw [(sample_lookup run).1 z hz]; rfl
    have src : f ∈ produces tr y := List.mem_filter.mpr ⟨hf,decide_eq_true ((hlookup _ hf).symm.trans val)⟩
    have same := unique f src
    rw [← same] at eligible
    have mem := eligible_input op eligible
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
    refine ⟨j,Nat.lt_of_lt_of_le hj (inspect_size pk x),?_⟩
    have atSlot := (List.getElem?_eq_some_iff.mpr ⟨hj,eq⟩)
    simp only [guess,op,atSlot,decide_eq_true_eq]
    exact ⟨origin,val ▸ hy,val ▸ eligible⟩

abbrev Coins (n : Nat) := Fin (2^384) × Fin n
abbrev Data (n : Nat) := Coins n × List Digest

def experiments (n q : Nat) := (tapes n).flatMap fun er => (Grinding.draws domain q).map (er,·)

def total (n q : Nat) := samples n * domain.length^q

theorem experiment_count (n q) : (experiments n q).length = total n q := by
  have pairs {α β : Type} (xs : List α) (ys : List β) :
      (xs.flatMap fun x => ys.map (x,·)).length = xs.length * ys.length := by
    simp [List.length_flatMap,List.map_const']
  rw [experiments,pairs,sample_count,Grinding.draws_length,total]

def countEvent (l b) (A : Adversary n) (q)
    (flag : Fin (2^384) → Output → Trace → Table → Bool) :=
  ((tapes n).map fun er => (Grinding.draws domain q).countP (onTape (game l b A er.1 er.2) (flag er.1))).sum

theorem count_flat (l b) (A : Adversary n) (q flag) : countEvent l b A q flag =
    (experiments n q).countP (fun (er,tape) => onTape (game l b A er.1 er.2) (flag er.1) tape) := by
  simp only [countEvent,experiments,List.countP_flatMap,List.countP_map,Function.comp_def]

noncomputable def forgery (l b) (A : Adversary n) (q) :=
  countEvent l b A q (fun _ out _ last => accepted b out last)

private theorem sum_bound {α : Type} (xs : List α) (f g : α → Nat) (d c : Nat)
    (le : ∀ a, f a*d ≤ g a*d+c) : (xs.map f).sum*d ≤ (xs.map g).sum*d + xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.succ_mul]
    have := le x; omega

theorem ensemble (l b) (A : Adversary n) (q) :
    forgery l b A q * domain.length ≤ countEvent l b A q (fun _ => operand) * domain.length +
      total n q * (q*q*(2^128+forestFiber b.stateless)) := by
  have h := sum_bound (tapes n)
    (fun er => (Grinding.draws domain q).countP (onTape (game l b A er.1 er.2) (fun out _ last => accepted b out last)))
    (fun er => (Grinding.draws domain q).countP (onTape (game l b A er.1 er.2) operand))
    domain.length _ (fun er => mixed l b A er.1 er.2 q)
  have len : (tapes n).length = samples n := sample_count n
  simpa only [forgery,countEvent,len,total,Nat.mul_assoc] using h

private theorem union_slots {α : Type} (xs : List α) (w : α → Bool) (h : Nat → α → Bool) (js : List Nat)
    (cover : ∀ a, w a = true → ∃ j ∈ js, h j a = true) :
    xs.countP w ≤ (js.map fun j => xs.countP (h j)).sum := by
  have aux (a : α) : w a = true → js.any (fun j => h j a) = true := fun win => List.any_eq_true.mpr (cover a win)
  apply Nat.le_trans (List.countP_mono_left (fun a _ => aux a))
  clear cover aux
  induction js with
  | nil => simp
  | cons j js ih =>
    have or_le (ls : List α) : ls.countP (fun a => h j a || js.any (fun i => h i a)) ≤
        ls.countP (h j) + ls.countP (fun a => js.any (fun i => h i a)) := by
      induction ls with
      | nil => simp
      | cons a ls tail =>
        cases ha : h j a <;> cases hb : js.any (fun i => h i a) <;> simp [ha,hb,List.countP_cons] <;> omega
    simp only [List.any_cons,List.map_cons,List.sum_cons]
    exact Nat.le_trans (or_le xs) (Nat.add_le_add_left ih _)

def publicMass (l b) (A : Adversary n) (q) (keep : Option View → Bool) :=
  countEvent l b A q (fun _ out _ last => keep (viewAt out last))

/-- A disclosure-conditioned keyed-input prediction hypothesis, with leakage
    per eligible guess in units of 2^-128. The quantifier includes selection
    on the public key, signed triples, candidate and public replay inputs. -/
structure KeyedPrediction (l : Layout) (b : Budget) (A : Adversary n) (q : Nat) (leak : Nat → Nat) : Prop where
  conditional : ∀ j < 134659, ∀ keep : Option View → Bool,
    countEvent l b A q (fun e out _ last => keep (viewAt out last) && guess l e j out last) * 2^128 ≤
      publicMass l b A q keep * (Concrete.targetCount b + leak j)

theorem prediction_bound (l b) (A : Adversary n) (q) (leak : Nat → Nat) (h : KeyedPrediction l b A q leak) :
    countEvent l b A q (fun _ => operand) * 2^128 ≤
      total n q * (134659*Concrete.targetCount b + ((List.range 134659).map leak).sum) := by
  let slot := fun j => countEvent l b A q (fun e out _ last => guess l e j out last)
  have bound (j) (hj : j < 134659) : slot j * 2^128 ≤ total n q * (Concrete.targetCount b + leak j) := by
    have H := h.conditional j hj (fun _ => true)
    have mass : publicMass l b A q (fun _ => true) ≤ total n q := by
      rw [publicMass,count_flat,← experiment_count]
      exact List.countP_le_length
    exact Nat.le_trans (by simpa only [Bool.true_and,slot] using H)
      (Nat.mul_le_mul_right _ mass)
  have cover : countEvent l b A q (fun _ => operand) ≤ ((List.range 134659).map slot).sum := by
    simp only [slot,count_flat]
    apply union_slots
    intro ⟨er,tape⟩ win
    cases run : (game l b A er.1 er.2).sample ⟨[],tape⟩ with
    | none => simp [onTape,run] at win
    | some res =>
      obtain ⟨out,tr,last⟩ := res
      obtain ⟨j,hj,yes⟩ := operand_guess run (by simpa [onTape,run] using win)
      exact ⟨j,List.mem_range.mpr hj,by simpa [onTape,run] using yes⟩
  have sum (js : List Nat) (ok : ∀ j ∈ js, j < 134659) : (js.map slot).sum * 2^128 ≤
      total n q * (js.length * Concrete.targetCount b + (js.map leak).sum) := by
    induction js with
    | nil => simp
    | cons j js ih =>
      have be := bound j (ok _ List.mem_cons_self)
      have tail := ih (fun i hi => ok _ (List.mem_cons_of_mem _ hi))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_mul]
      apply Nat.le_trans (Nat.add_le_add be tail) (Nat.le_of_eq ?_)
      simp only [Nat.mul_add]; ac_rfl
  exact Nat.le_trans (Nat.mul_le_mul_right _ cover) (by simpa only [List.length_range] using sum (List.range _) (fun _ h => List.mem_range.mp h))

end Shrincs.Security.ROM
