import Proofs.ConcreteBound

namespace Shrincs.Security.Shared
open Grinding DigestSpace
local instance : BEq Node := instBEqOfDecidableEq

/-- Prior entries are supplied in reverse chronological order. The target
    chooser sees the next input and role, but does not see its response. -/
abbrev Announce := Trace → Phase → Bytes → List Node

def freshHit (announce : Announce) (keys : List Bytes) (past : Trace) : Trace → Bool
  | [] => false
  | e::es => (e.input ∉ keys && truncate16 e.output ∈ announce past e.phase e.input) ||
      freshHit announce (e.input::keys) (e::past) es

private inductive Plan where
  | stop
  | draw (targets : List Node) (next : Digest → Plan)

private def Plan.targets : Plan → List Node | .stop => [] | .draw ts _ => ts
private def Plan.advance : Plan → Digest → Plan | .stop,_ => .stop | .draw _ f,d => f d

/-- Run cached steps to the next fresh input, retaining the same callback and
    history. This normalization is for the probability proof. -/
private def plan (announce : Announce) : Query α → List (Bytes × Digest) → Trace → Plan
  | .done _,_,_ => .stop
  | .ask role bs next,table,past => match table.lookup bs with
    | some d => plan announce (next d) table (⟨role,bs,d⟩::past)
    | none => .draw (announce past role bs) fun d =>
      plan announce (next d) ((bs,d)::table) (⟨role,bs,d⟩::past)

private theorem lookup_mem (table : List (Bytes × Digest)) (bs : Bytes) :
    (table.lookup bs).isSome = decide (bs ∈ table.map Prod.fst) := by
  induction table with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨k,d⟩ := v
    by_cases eq : bs = k
    · subst k; simp
    · simp only [List.lookup_cons,show (bs == k) = false from beq_eq_false_iff_ne.mpr eq,List.map_cons,List.mem_cons,eq,false_or,ih]

private theorem simulated (announce : Announce) (T : Nat) (lim : ∀ past role bs, (announce past role bs).length ≤ T)
    {p : Query α} {past keys t x tr last}
    (same : ∀ k, k ∈ keys ↔ k ∈ t.answers.map Prod.fst)
    (h : p.sample t = some (x,tr,last)) (bad : freshHit announce keys past tr = true) :
    Probability.hits (fun s d => decide (truncate16 d ∈ s.targets.take T)) Plan.advance
      (plan announce p t.answers past) t.fresh = true := by
  induction p generalizing tr t keys past with
  | done v => cases h; cases bad
  | ask role bs next ih =>
    simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨d,u⟩,answer,⟨y,es,endTable⟩,run,eq⟩ := h
    cases eq
    cases look : t.answers.lookup bs with
    | some v =>
      have hit := lookup_mem t.answers bs
      have mem : bs ∈ keys := (same bs).mpr (by simpa [look] using hit.symm)
      simp only [Table.answer,look,Option.some.injEq,Prod.mk.injEq] at answer
      obtain ⟨rfl,rfl⟩ := answer
      simp only [plan,look]
      apply ih _ (keys := bs::keys) (past := ⟨role,bs,v⟩::past) _ run
      · simpa [freshHit,mem] using bad
      · intro k; simp only [List.mem_cons,same]
        exact ⟨fun h => h.elim (fun eq => eq ▸ (same bs).mp mem) id,Or.inr⟩
    | none =>
      have hit := lookup_mem t.answers bs
      have absent : bs ∉ keys := by simpa [look,← same] using hit.symm
      cases tape : t.fresh with
      | nil => simp [Table.answer,look,tape] at answer
      | cons v vs =>
        simp only [Table.answer,look,tape,Option.some.injEq,Prod.mk.injEq] at answer
        obtain ⟨rfl,rfl⟩ := answer
        simp only [plan,look,Probability.hits,Plan.targets,Plan.advance,List.take_of_length_le (lim ..)]
        simp only [freshHit,absent,not_false_eq_true,decide_true,Bool.true_and] at bad
        apply Bool.or_eq_true_iff.mpr
        rcases Bool.or_eq_true_iff.mp bad with good | rest
        · exact Or.inl good
        · apply Or.inr (ih _ (keys := bs::keys) (past := ⟨role,bs,v⟩::past) _ run rest)
          intro k; simp [same]

theorem sampled_fresh_targets (p : Query α) (announce : Announce) (q T : Nat)
    (lim : ∀ past role bs, (announce past role bs).length ≤ T) :
    let event := fun tape => (p.sample ⟨[],tape⟩).any fun (_,tr,_) => freshHit announce [] [] tr
    (draws domain q).countP event * 2^128 ≤ domain.length^q * (q*T) := by
  have bound := Concrete.fresh_targets (fun s : Plan => s.targets.take T) Plan.advance
    (plan announce p [] []) q T (fun s => by simp [Nat.min_le_left])
  apply Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left ?_)) bound
  intro tape _ bad
  cases h : p.sample ⟨[],tape⟩ with
  | none => simp [h] at bad
  | some v =>
    obtain ⟨x,tr,last⟩ := v
    exact simulated announce T lim (keys := []) (by simp) h (by simpa [h] using bad)

end Shrincs.Security.Shared
