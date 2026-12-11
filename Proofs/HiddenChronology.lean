import Proofs.HiddenExposure

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- At every public invocation that revisits a cached operand, the operand was
    already visible at that point. The prefix is in reverse chronological order. -/
def clear (release : Disclosure) : Trace → Trace → Prop
  | _, [] => True
  | past, e::rest =>
    (ordinary e.phase = true → e.input ∈ past.map Entry.input → visible release past e.input = true) ∧
    clear release (e::past) rest

private theorem answer_support {t u : Table} {a d} (h : t.answer a = some (d,u)) (k) :
    (u.answers.lookup k).isSome = true ↔ k = a ∨ (t.answers.lookup k).isSome = true := by
  simp only [Table.answer] at h
  split at h
  · rename_i v hit
    cases h
    constructor
    · exact Or.inr
    · rintro (eq | old)
      · subst k; simp [hit]
      · exact old
  · split at h
    · contradiction
    · cases h
      by_cases eq : k = a
      · subst k; simp
      · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,eq]

/-- The table contains exactly the inputs of the completed prefix. Applying
    this before answering each query yields a trace characterization of a hit. -/
theorem clear_iff_no_hit (release : Disclosure)
    {p : Query α} {start : Table} {out tr last past}
    (run : p.sample start = some (out,tr,last))
    (support : ∀ k, (start.answers.lookup k).isSome = true ↔ k ∈ past.map Entry.input) :
    clear release past tr ↔ stopped true release p start past = .done out (tr.reverse ++ past) := by
  rw [agreement]
  induction p generalizing start out tr last past with
  | done v => cases run; simp [stopped,clear]
  | ask role a next ih =>
    simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨⟨d,u⟩,ans,⟨v,es,ft⟩,sub,eq⟩ := run
    cases eq
    have h : hidden release past start role a = false ↔
        (ordinary role = true → a ∈ past.map Entry.input → visible release past a = true) := by
      simp only [hidden,Bool.and_eq_false_iff,Bool.not_eq_false']
      rw [← support]
      cases ordinary role <;> cases visible release past a <;>
        cases (start.answers.lookup a).isSome <;> decide
    have nextSupport (k) : (u.answers.lookup k).isSome = true ↔
        k ∈ (⟨role,a,d⟩::past : Trace).map Entry.input := by
      rw [answer_support ans,support,List.map_cons,List.mem_cons]
    simp only [clear,← h,ih d sub nextSupport]
    cases hh : hidden release past start role a <;>
      simp [stopped,hh,ans,List.reverse_cons,List.append_assoc]

theorem clear_split {release : Disclosure} {past before : Trace} {e : Entry} {after : Trace}
    (h : clear release past (before ++ e::after)) :
    ordinary e.phase = true → e.input ∈ (before.reverse ++ past).map Entry.input →
      visible release (before.reverse ++ past) e.input = true := by
  induction before generalizing past with
  | nil => exact h.1
  | cons v vs ih =>
    simpa [List.reverse_cons,List.append_assoc] using ih h.2

/-- The first public use of an operand in a completed, no-hit run has two
    possible origins. A prior private invocation requires an explicit release.
    In the absence of a prior invocation, the public query is fresh. -/
theorem first_public_use (release : Disclosure) {before : Trace} {e : Entry} {after : Trace}
    (clean : clear release [] (before ++ e::after))
    (ordinaryRole : ordinary e.phase = true)
    (first : ∀ prior ∈ before, prior.input = e.input → ordinary prior.phase = false) :
    e.input ∉ before.map Entry.input ∨ release before.reverse e.input = true := by
  by_cases mem : e.input ∈ before.map Entry.input
  · right
    have vis := clear_split clean ordinaryRole (by simpa [List.map_reverse] using mem)
    simp only [List.append_nil,visible,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at vis
    rcases vis with good | ⟨prior,hp,role,eq⟩
    · exact good
    · rw [first _ (List.mem_reverse.mp hp) eq] at role
      contradiction
  · exact Or.inl mem

/-- Locate the actual first public invocation before splitting the chronological
    trace. Private entries with the same operand may occur on either side. -/
theorem first_public_split {a : Bytes} {tr : Trace}
    (mem : ∃ e ∈ tr, ordinary e.phase = true ∧ e.input = a) :
    ∃ before e after, tr = before ++ e::after ∧ ordinary e.phase = true ∧ e.input = a ∧
      ∀ prior ∈ before, prior.input = a → ordinary prior.phase = false := by
  induction tr with
  | nil => simp at mem
  | cons head tail ih =>
    by_cases front : ordinary head.phase = true ∧ head.input = a
    · exact ⟨[],head,tail,rfl,front.1,front.2,by simp⟩
    · have existsTail : ∃ e ∈ tail, ordinary e.phase = true ∧ e.input = a := by
        obtain ⟨e,he,ho,ha⟩ := mem
        rcases List.mem_cons.mp he with rfl | later
        · exact False.elim (front ⟨ho,ha⟩)
        · exact ⟨e,later,ho,ha⟩
      obtain ⟨before,e,after,eq,role,ha,first⟩ := ih existsTail
      refine ⟨head::before,e,after,congrArg (head::·) eq,role,ha,?_⟩
      intro prior hp same
      rcases List.mem_cons.mp hp with rfl | late
      · cases hb : ordinary prior.phase
        · rfl
        · exact False.elim (front ⟨hb,same⟩)
      · exact first _ late same

end Shrincs.Security.ROM.FirstHidden
