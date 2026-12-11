import Model.OracleGame
import Proofs.AdaptiveGrinding

namespace Shrincs.Security.Probability
open Grinding

/-- The choice of the next predicate may depend on every earlier answer. -/
def hits (bad : σ → α → Bool) (update : σ → α → σ) (state : σ) : List α → Bool
  | [] => false
  | x :: xs => bad state x || hits bad update (update state x) xs

private theorem sum_cases (xs : List α) (f : α → Nat) (p : α → Bool) (scale head tail : Nat)
    (h : ∀ x ∈ xs, f x * scale ≤ (if p x then head else 0) + tail) :
    (xs.map f).sum * scale ≤ xs.countP p * head + xs.length * tail := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p x <;> simp [hp,Nat.succ_mul,Nat.add_mul] at hx ⊢ <;> omega

/-- Padded independent draws. Repeated oracle inputs must be served by the
    table and never generate another draw. Probability is count/domain.length^q. -/
theorem adaptive_hits (domain : List α) (bad : σ → α → Bool) (update : σ → α → σ)
    (cap : Nat) (bounded : ∀ state, domain.countP (bad state) ≤ cap) (state : σ) (q : Nat) :
    (draws domain q).countP (hits bad update state) * domain.length ≤ domain.length^q * (q*cap) := by
  induction q generalizing state with
  | zero => simp [draws,hits]
  | succ q ih =>
    rw [draws,List.countP_flatMap]
    let d := domain.length
    apply Nat.le_trans (sum_cases _ _ (bad state) d (d^q*d) (d^q*(q*cap)) ?_)
    · have head := Nat.mul_le_mul_right (d^q*d) (bounded state)
      calc
        _ ≤ cap*(d^q*d) + d*(d^q*(q*cap)) := Nat.add_le_add_right head _
        _ = _ := by simp only [Nat.pow_succ,Nat.succ_mul,Nat.mul_add,d]; ac_rfl
    · intro x _
      simp only [Function.comp_def,List.countP_map,hits]
      cases hx : bad state x
      · simpa [hx,Function.comp_def,d] using ih (update state x)
      · simp [draws_length,d]

/-- Each target accounts for at most one fiber of the output projection. -/
theorem target_count [DecidableEq β] (domain : List α) (project : α → β) (targets : List β)
    (fiber : Nat) (h : ∀ y, domain.countP (fun x => decide (project x = y)) ≤ fiber) :
    domain.countP (fun x => decide (project x ∈ targets)) ≤ targets.length*fiber := by
  induction targets with
  | nil => simp
  | cons y ys ih =>
    have union (xs : List α) : xs.countP (fun x => decide (project x ∈ y::ys)) ≤
        xs.countP (fun x => decide (project x = y)) + xs.countP (fun x => decide (project x ∈ ys)) := by
      induction xs with
      | nil => simp
      | cons x xs tail =>
        by_cases eq : project x = y <;> by_cases mem : project x ∈ ys <;>
          simp only [List.countP_cons,List.mem_cons,eq,mem,true_or,or_true,or_false,decide_true,decide_false,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
    apply Nat.le_trans (union domain)
    have := h y
    simp only [List.length_cons,Nat.succ_mul]; omega

/-- An adaptive chooser may select any of at most T distinct targets before a fresh draw. -/
theorem target_game [DecidableEq β] (domain : List α) (project : α → β) (targets : σ → List β)
    (update : σ → α → σ) (state : σ) (q T fiber : Nat)
    (sz : ∀ s, (targets s).length ≤ T)
    (uniform : ∀ y, domain.countP (fun x => decide (project x = y)) ≤ fiber) :
    (draws domain q).countP (hits (fun s x => decide (project x ∈ targets s)) update state) *
      domain.length ≤ domain.length^q * (q*(T*fiber)) :=
  adaptive_hits _ _ _ _ (fun s => Nat.le_trans (target_count _ _ _ _ uniform)
    (Nat.mul_le_mul_right _ (sz s))) _ _

/-- Birthday bound for any pair of distinct fresh queries, including when the
    later query is issued by the signer. One shared table serves both parties. -/
theorem duplicate_game [DecidableEq β] (domain : List α) (project : α → β) (q fiber : Nat)
    (uniform : ∀ y, domain.countP (fun x => decide (project x = y)) ≤ fiber) :
    (draws domain q).countP (fun xs => decide (¬(xs.map project).Nodup)) * domain.length ≤
      domain.length^q * (q*(q*fiber)) := by
  let targets := fun ys : List β => ys.take q
  let update := fun (ys : List β) (x : α) => project x :: ys
  have bound := target_game domain project targets update [] q q fiber
    (fun s => by simp [targets,Nat.min_le_left]) uniform
  apply Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left ?_)) bound
  intro xs mem dup
  have len {n} {ts : List α} (h : ts ∈ draws domain n) : ts.length = n := by
    induction n generalizing ts with
    | zero => simpa [draws] using h
    | succ n ih =>
      obtain ⟨x,_,hys⟩ := List.mem_flatMap.mp h
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hys
      simp [ih hy]
  have detect (ts : List α) (prev : List β) (size : ts.length+prev.length ≤ q)
      (prior : prev.Nodup) (bad : ¬(prev ++ ts.map project).Nodup) :
      hits (fun s x => decide (project x ∈ targets s)) update prev ts = true := by
    induction ts generalizing prev with
    | nil => simp_all
    | cons x ts ih =>
      have short : prev.take q = prev := List.take_of_length_le (by simp at size; omega)
      by_cases hx : project x ∈ prev
      · simp [hits,targets,short,hx]
      · apply Bool.or_eq_true_iff.mpr; right
        apply ih (project x :: prev) (by simp at size ⊢; omega) (List.nodup_cons.mpr ⟨hx,prior⟩)
        intro ok
        apply bad
        have perm := List.perm_middle (a := project x) (l₁ := prev) (l₂ := ts.map project)
        exact perm.nodup_iff.mpr ok
  exact detect xs [] (by simp [len mem]) (by simp) (by simpa using dup)

end Shrincs.Security.Probability
