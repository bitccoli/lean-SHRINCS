import Proofs.Producer
import Model.BudgetedAdversary
import Proofs.HiddenGuesses

namespace Shrincs.Security.ROM
open Shared DigestSpace
set_option exponentiation.threshold 512
attribute [local irreducible] domain Grinding.draws game

def accepted (b : Budget) (out : Output) (last : Table) : Bool :=
  match out.2 with
  | some (t,x,true) => @within (world last) b out.1 t x && t.fresh x
  | _ => false

noncomputable def operand (out : Output) (tr : Trace) (last : Table) : Bool := by
  classical exact match out.2 with
    | some (t,x,true) => decide (@OperandMatch (world last) out.1 t x tr)
    | _ => false

def onTape (p : Query Output) (event : Output → Trace → Table → Bool) (ds : List Digest) :=
  (p.sample ⟨[],ds⟩).any fun (out,tr,last) => event out tr last

def forestFiber (sl : Nat) : Nat := if sl = 0 then 0 else if sl = 1 then 2^81 else if sl < 10 then ForestCoverage.TwoDonor.quotaFiber sl else 2^198

noncomputable def pairEvent (p : Query Output) (f : Digest → β) := by
  classical exact onTape p fun _ tr _ => decide (TraceConflict f tr)

noncomputable def forestEvent (p : Query Output) (sl : Nat) : List Digest → Bool :=
  if sl = 0 then fun _ => false else if sl = 1 then pairEvent p selected else if sl < 10 then
    fun tape => (ForestCoverage.TwoDonor.masksFor (9 - ForestCoverage.TwoDonor.rowCap sl)).any fun m => pairEvent p (ForestCoverage.TwoDonor.projection m) tape
  else pairEvent p ForestCoverage.firstAddress

private theorem union3 {α : Type} (xs : List α) (w a b c : α → Bool)
    (h : ∀ x, w x = true → a x = true ∨ b x = true ∨ c x = true) :
    xs.countP w ≤ xs.countP a + xs.countP b + xs.countP c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x
    cases ew : w x <;> cases ea : a x <;> cases eb : b x <;> cases ec : c x <;>
      simp_all only [List.countP_cons,ite_true,ite_false,Bool.false_eq_true,true_implies,
        false_implies,true_or,or_true,or_false,false_or] <;> omega

private theorem masks_count (p : Query Output) (q : Nat) (ms : List (List Bool))
    (valid : ms ⊆ Grinding.draws [false,true] 10) :
    (Grinding.draws domain q).countP (fun tape => ms.any fun m => pairEvent p (ForestCoverage.TwoDonor.projection m) tape) *
      domain.length ≤ domain.length^q * (q*(q*((ms.map ForestCoverage.TwoDonor.weight).sum))) := by
  classical
  let ds := Grinding.draws domain q
  let flag := fun m => pairEvent p (ForestCoverage.TwoDonor.projection m)
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have h := sampled_collision_bound domain (ForestCoverage.TwoDonor.projection m) q (ForestCoverage.TwoDonor.weight m) p
      (ForestCoverage.TwoDonor.projected_fiber (valid List.mem_cons_self))
    change ds.countP (flag m) * domain.length ≤ _ at h
    have tr := ih (fun _ hx => valid (List.mem_cons_of_mem _ hx))
    have union := union3 ds (fun tape => (m::ms).any fun k => flag k tape)
      (flag m) (fun tape => ms.any fun k => flag k tape) (fun _ => false)
      (fun _ yes => (Bool.or_eq_true_iff.mp yes).imp_right Or.inl)
    simp only [List.countP_false,Function.const_apply,Nat.add_zero] at union
    apply Nat.le_trans (Nat.mul_le_mul_right _ union)
    rw [Nat.add_mul]
    apply Nat.le_trans (Nat.add_le_add h tr) (Nat.le_of_eq ?_)
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]

private theorem forest_count (p : Query Output) (b : Budget) (q) :
    (Grinding.draws domain q).countP (forestEvent p b.stateless) * domain.length ≤
      domain.length^q * (q*(q*forestFiber b.stateless)) := by
  classical
  by_cases z : b.stateless = 0
  · simp [forestEvent,forestFiber,z]
  · by_cases o : b.stateless = 1
    · simp only [forestEvent,forestFiber,o,show ¬ (1:Nat) = 0 by decide,ite_false,ite_true]
      exact sampled_collision_bound domain selected q (2^81) p selected_fiber
    · by_cases few : b.stateless < 10
      · simp only [forestEvent,forestFiber,z,o,few,ite_false,ite_true]
        apply Nat.le_trans (masks_count p q _ (fun _ h => (List.mem_filter.mp h).1))
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        exact ForestCoverage.TwoDonor.quota_weight _
      simp only [forestEvent,forestFiber,z,o,few,ite_false]
      exact sampled_collision_bound domain ForestCoverage.firstAddress q (2^198) p address_fiber

/-- Exact count inequality for each fixed key-entropy tape and private
    adversary tape. Summation over either tape preserves this inequality. -/
theorem mixed_restricted (l b) (A : Adversary n) (e r q) (keep : List Digest → Bool) :
    let p := game l b A e r
    let ds := Grinding.draws domain q
    ds.countP (fun d => onTape p (fun out _ last => accepted b out last) d && keep d) * domain.length ≤
      ds.countP (fun d => onTape p operand d && keep d) * domain.length + domain.length^q * (q*q*(2^128+forestFiber b.stateless)) := by
  classical
  let p := game l b A e r
  let ds := Grinding.draws domain q
  have cover := union3 ds (fun d => onTape p (fun out _ last => accepted b out last) d && keep d)
    (fun d => onTape p operand d && keep d) (pairEvent p truncate16) (forestEvent p b.stateless) (by
      intro tape h
      obtain ⟨win,retain⟩ := Bool.and_eq_true_iff.mp h
      cases run : p.sample ⟨[],tape⟩ with
      | none => simp [onTape,run] at win
      | some res =>
        rcases res with ⟨⟨pk,out⟩,tr,last⟩
        rcases out with _ | ⟨t,x,ok⟩
        · simp [onTape,run,accepted] at win
        cases ok with
        | false => simp [onTape,run,accepted] at win
        | true =>
          obtain ⟨bud,fr⟩ : @within (world last) b pk t x = true ∧ t.fresh x = true := by simpa [onTape,run,accepted] using win
          by_cases no : TraceConflict truncate16 tr
          · exact Or.inr (Or.inl (by simp [pairEvent,onTape,run,no]))
          rcases sampled_forgery run bud fr with clash | forest | hit
          · contradiction
          · right; right
            by_cases z : b.stateless = 0 <;> by_cases o : b.stateless = 1 <;> by_cases few : b.stateless < 10 <;>
              simp_all +decide only [forestPair,forestEvent,pairEvent,onTape,z,o,few,ite_false,ite_true,run,Option.any_some,List.any_eq_true,decide_eq_true_eq]
          · left
            apply Bool.and_eq_true_iff.mpr
            refine ⟨?_,retain⟩
            have found := operand_of_hit run no hit
            simpa only [onTape,run,Option.any_some,operand,decide_eq_true_eq] using found)
  have hc := sampled_collision_bound domain truncate16 q (2^128) p prefix_fiber
  change ds.countP (pairEvent p truncate16) * domain.length ≤ _ at hc
  have hf := forest_count p b q
  apply Nat.le_trans (Nat.mul_le_mul_right domain.length cover)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_assoc]
  apply Nat.add_le_add_left
  apply Nat.le_trans (Nat.add_le_add hc hf)
  apply Nat.le_of_eq
  rw [Nat.mul_add,Nat.mul_add]
  ac_rfl

theorem mixed (l b) (A : Adversary n) (e r q) :
    let p := game l b A e r
    let ds := Grinding.draws domain q
    ds.countP (onTape p (fun out _ last => accepted b out last)) * domain.length ≤
      ds.countP (onTape p operand) * domain.length + domain.length^q * (q*q*(2^128+forestFiber b.stateless)) := by
  simpa only [Bool.and_true] using mixed_restricted l b A e r q (fun _ => true)

end Shrincs.Security.ROM
