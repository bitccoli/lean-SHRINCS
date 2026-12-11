import Proofs.QueryProbability

namespace Shrincs.Security.Shared

def Table.tape (t : Table) := (t.answers.map Prod.snd).reverse ++ t.fresh

private theorem answer_facts {t : Table} {k d u} (h : t.answer k = some (d,u)) :
    (k,d) ∈ u.answers ∧ t.answers ⊆ u.answers ∧ u.tape = t.tape := by
  unfold Table.answer at h
  split at h
  next d' eq =>
    cases h
    obtain ⟨l,r,hr,_⟩ := List.lookup_eq_some_iff.mp eq
    exact ⟨by simp [hr],fun ⦃_⦄ h => h,rfl⟩
  next =>
    split at h <;> try contradiction
    next hd tl eq =>
      cases h
      exact ⟨List.mem_cons_self,List.subset_cons_self _ _,
        by simp [Table.tape,eq,List.append_assoc]⟩

theorem sample_facts {p : Query α} {t x trace last} (h : p.sample t = some (x,trace,last)) :
    (∀ e ∈ trace, (e.input,e.output) ∈ last.answers) ∧ t.answers ⊆ last.answers ∧ last.tape = t.tape := by
  induction p generalizing t x trace last with
  | done v => cases h; exact ⟨by simp,fun ⦃_⦄ h => h,rfl⟩
  | ask role bs next ih =>
    simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨d,u⟩,answer,⟨y,es,endTable⟩,run,eq⟩ := h
    cases eq
    obtain ⟨current,old,tape⟩ := answer_facts answer
    obtain ⟨entries,suffix,rest⟩ := ih _ run
    exact ⟨fun e he => (List.mem_cons.mp he).elim (fun eq => eq ▸ suffix current)
      (entries e),List.Subset.trans old suffix,rest.trans tape⟩

private theorem answer_lookup {t : Table} {k d u} (ans : t.answer k = some (d,u)) :
    u.answers.lookup k = some d ∧ ∀ key value, t.answers.lookup key = some value →
      u.answers.lookup key = some value := by
  unfold Table.answer at ans
  split at ans
  next v found => cases ans; exact ⟨found,fun _ _ h => h⟩
  next missing =>
    split at ans <;> try contradiction
    cases ans
    refine ⟨List.lookup_cons_self,?_⟩
    intro key value prior
    have ne : key ≠ k := fun eq => by subst key; simp_all
    simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,prior]

theorem sample_lookup {p : Query α} {t x tr last} (h : p.sample t = some (x,tr,last)) :
    (∀ e ∈ tr, last.answers.lookup e.input = some e.output) ∧
    ∀ key value, t.answers.lookup key = some value → last.answers.lookup key = some value := by
  induction p generalizing t x tr last with
  | done v => cases h; exact ⟨by simp,fun _ _ h => h⟩
  | ask role bs next ih =>
    simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨d,u⟩,ans,⟨y,es,finalTable⟩,run,eq⟩ := h
    cases eq
    obtain ⟨here,keep⟩ := answer_lookup ans
    obtain ⟨entries,rest⟩ := ih _ run
    exact ⟨fun e he => (List.mem_cons.mp he).elim (fun eq => eq ▸ rest _ _ here) (entries e),
      fun key v hv => rest _ _ (keep key v hv)⟩

theorem repeated_inputs {p : Query α} {t x tr last e f} (h : p.sample t = some (x,tr,last))
    (he : e ∈ tr) (hf : f ∈ tr) (same : e.input = f.input) : e.output = f.output := by
  have eq := (sample_lookup h).1 e he
  rw [same,(sample_lookup h).1 f hf] at eq
  exact (Option.some.inj eq).symm

def chargeAll (trace : Trace) := (trace.map fun e => Cost.blocks e.input.length).sum

theorem charge_partition (trace : Trace) :
    chargeAll trace = charge .keygen trace + charge .signing trace +
      charge .direct trace + charge .verification trace := by
  induction trace with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨role,k,d⟩
    cases role <;> simp_all [chargeAll,charge] <;> omega

def TraceConflict (project : Digest → β) (trace : Trace) : Prop :=
  ∃ e ∈ trace, ∃ f ∈ trace, e.input ≠ f.input ∧ project e.output = project f.output

private theorem unique_output {xs : List (Bytes × Digest)} {project : Digest → β}
    (h : (xs.map (fun z => project z.2)).Nodup) {a b : Bytes × Digest}
    (ha : a ∈ xs) (hb : b ∈ xs) (eq : project a.2 = project b.2) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons c cs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · exact ha'.trans hb'.symm
    · subst a; exact False.elim (absent (List.mem_map.mpr ⟨_,hb',eq.symm⟩))
    · subst b; exact False.elim (absent (List.mem_map.mpr ⟨_,ha',eq⟩))
    · exact ih tail ha' hb'

theorem conflict_needs_duplicate {project : Digest → β} {p : Query α} {tape x tr last}
    (h : p.sample ⟨[],tape⟩ = some (x,tr,last)) (bad : TraceConflict project tr) :
    ¬(tape.map project).Nodup := by
  intro nd
  obtain ⟨mem,_,eq⟩ := sample_facts h
  change last.tape = tape at eq
  rw [← eq] at nd
  simp only [Table.tape,List.map_append,List.map_reverse,List.map_map] at nd
  have distinct : (last.answers.map (project ∘ Prod.snd)).Nodup := by
    exact (List.pairwise_reverse.mp (List.nodup_append.mp nd).1).imp (fun h => Ne.symm h)
  obtain ⟨e,he,f,hf,ne,hp⟩ := bad
  exact ne (congrArg Prod.fst (unique_output distinct (mem _ he) (mem _ hf) hp))

/-- Bounds the actual sampled trace for every adaptive program, even when a
    challenger query is issued after an adversary query to the same oracle. -/
theorem sampled_collision_bound {β : Type} [DecidableEq β] (domain : List Digest) (project : Digest → β)
    (q fiber : Nat) (p : Query α)
    (uniform : ∀ y, domain.countP (fun x => decide (project x = y)) ≤ fiber) :
    let event := fun tape => (p.sample ⟨[],tape⟩).any fun (_,tr,_) => by
      classical exact decide (TraceConflict project tr)
    (Grinding.draws domain q).countP event * domain.length ≤ domain.length^q * (q*(q*fiber)) := by
  have bound := @Probability.duplicate_game β Digest inferInstance domain project q fiber uniform
  apply Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left ?_)) bound
  intro tape _ win
  cases h : p.sample ⟨[],tape⟩ with
  | none => simp [h] at win
  | some v =>
    obtain ⟨x,tr,last⟩ := v
    simp [h] at win
    exact decide_eq_true (conflict_needs_duplicate h win)

end Shrincs.Security.Shared
