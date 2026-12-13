import Proofs.FirstHidden

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Two lazy tables have the same unused tape and agree on every cache lookup
    outside a set of mutated private keys. The forbidden set may contain both
    the old and new serialized names of each changed private call. -/
structure TableAway (forbidden : List Bytes) (left right : Table) : Prop where
  fresh : left.fresh = right.fresh
  lookup : ∀ input, input ∉ forbidden →
    left.answers.lookup input = right.answers.lookup input

/-- Only cache keys whose stored digests differ need be excluded from a
    public-query coupling. Both supports are included so a key present on
    just one side is detected as well. -/
def cacheDivergences (left right : Table) : List Bytes :=
  (left.answers.map Prod.fst ++ right.answers.map Prod.fst).filter
    (fun input => decide (left.answers.lookup input ≠ right.answers.lookup input))

theorem cacheDivergences_support (left right : Table) :
    ∀ a ∈ cacheDivergences left right,
      (left.answers.lookup a).isSome = true ∨
      (right.answers.lookup a).isSome = true := by
  intro a member
  obtain ⟨support,_⟩ := List.mem_filter.mp member
  rcases List.mem_append.mp support with hL | hR
  · exact Or.inl (List.lookup_isSome_iff.mpr (by
      obtain ⟨pair,member,eq⟩ := List.mem_map.mp hL
      exact ⟨pair,member,by simpa [Prod.fst] using eq.symm⟩))
  · exact Or.inr (List.lookup_isSome_iff.mpr (by
      obtain ⟨pair,member,eq⟩ := List.mem_map.mp hR
      exact ⟨pair,member,by simpa [Prod.fst] using eq.symm⟩))

private theorem lookup_some_in_keys (cache : List (Bytes × Digest))
    (input : Bytes) (digest : Digest)
    (found : cache.lookup input = some digest) :
    input ∈ cache.map Prod.fst := by
  obtain ⟨pair,member,eq⟩ := List.lookup_isSome_iff.mp
    (by simp [found] : (cache.lookup input).isSome = true)
  exact List.mem_map.mpr ⟨pair,member,(beq_iff_eq.mp eq).symm⟩

theorem TableAway.ofDivergences {left right : Table}
    (sameFresh : left.fresh = right.fresh) :
    TableAway (cacheDivergences left right) left right := by
  refine ⟨sameFresh,?_⟩
  intro input away
  by_cases equal : left.answers.lookup input = right.answers.lookup input
  · exact equal
  exfalso
  have supported : input ∈ left.answers.map Prod.fst ++
      right.answers.map Prod.fst := by
    cases hLeft : left.answers.lookup input with
    | some digest =>
        exact List.mem_append_left _
          (lookup_some_in_keys left.answers input digest hLeft)
    | none =>
        cases hRight : right.answers.lookup input with
        | none => exact False.elim (equal (hLeft.trans hRight.symm))
        | some digest =>
            exact List.mem_append_right _
              (lookup_some_in_keys right.answers input digest hRight)
  apply away
  exact List.mem_filter.mpr ⟨supported,by simpa using equal⟩

private theorem lookup_cons_agrees (forbidden : List Bytes)
    (left right : List (Bytes × Digest)) (input : Bytes) (digest : Digest)
    (agree : ∀ a, a ∉ forbidden → left.lookup a = right.lookup a) :
    ∀ a, a ∉ forbidden →
      ((input,digest)::left).lookup a = ((input,digest)::right).lookup a := by
  intro a away
  by_cases same : a = input
  · subst a
    simp
  · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr same,agree a away]

/-- A query outside the mutated cache keys gets the same digest, and its two
    successor tables retain the relation. Cache misses consume the same next
    draw on both sides. -/
theorem TableAway.answer (forbidden : List Bytes)
    {left right : Table} (related : TableAway forbidden left right)
    (input : Bytes) (away : input ∉ forbidden) :
    (left.answer input = none ∧ right.answer input = none) ∨
      ∃ digest nextLeft nextRight,
        left.answer input = some (digest,nextLeft) ∧
        right.answer input = some (digest,nextRight) ∧
        TableAway forbidden nextLeft nextRight := by
  cases left with
  | mk leftCache leftFresh =>
    cases right with
    | mk rightCache rightFresh =>
      obtain ⟨freshEq,lookupEq⟩ := related
      have matchInput := lookupEq input away
      cases cached : leftCache.lookup input with
      | some digest =>
          have rightCached : rightCache.lookup input = some digest :=
            matchInput.symm.trans cached
          exact Or.inr ⟨digest,⟨leftCache,leftFresh⟩,
            ⟨rightCache,rightFresh⟩,
            by simp [Table.answer,cached],
            by simp [Table.answer,rightCached],
            ⟨freshEq,lookupEq⟩⟩
      | none =>
          have rightCached : rightCache.lookup input = none :=
            matchInput.symm.trans cached
          cases leftFresh with
          | nil =>
              have rightEmpty : rightFresh = [] := freshEq.symm
              exact Or.inl ⟨by simp [Table.answer,cached],
                by simp [Table.answer,rightCached,rightEmpty]⟩
          | cons digest tail =>
              have rightFreshEq : rightFresh = digest::tail := freshEq.symm
              exact Or.inr ⟨digest,
                ⟨(input,digest)::leftCache,tail⟩,
                ⟨(input,digest)::rightCache,tail⟩,
                by simp [Table.answer,cached],
                by simp [Table.answer,rightCached,rightFreshEq],
                ⟨rfl,lookup_cons_agrees forbidden leftCache rightCache
                  input digest lookupEq⟩⟩

/-- Any adaptive query program has the same result and chronological trace
    from related tables if the left run never names a forbidden key. This is
    the public-query part of the deferred-resampling coupling. Private signing
    calls that name changed keys need a separate scheme-specific relation. -/
theorem sample_away (forbidden : List Bytes) (p : Query α)
    {left right : Table} (related : TableAway forbidden left right)
    {value : α} {trace : Trace} {lastLeft : Table}
    (run : p.sample left = some (value,trace,lastLeft))
    (away : ∀ row ∈ trace, row.input ∉ forbidden) :
    ∃ lastRight,
      p.sample right = some (value,trace,lastRight) ∧
      TableAway forbidden lastLeft lastRight := by
  induction p generalizing left right value trace lastLeft with
  | done result =>
      cases run
      exact ⟨right,rfl,related⟩
  | ask phase input next ih =>
      simp only [Query.sample,Option.bind_eq_bind,
        Option.bind_eq_some_iff] at run
      obtain ⟨⟨digest,nextLeft⟩,answered,
        ⟨result,tail,finalLeft⟩,continued,eq⟩ := run
      cases eq
      have headAway : input ∉ forbidden := away _ List.mem_cons_self
      obtain noAnswer | ⟨reply,nextLeft',nextRight,oldAnswer,newAnswer,nextRelated⟩ :=
        TableAway.answer forbidden related input headAway
      · exact False.elim (by rw [noAnswer.1] at answered; cases answered)
      have sameReply : reply = digest := by
        rw [answered] at oldAnswer
        exact (congrArg Prod.fst (Option.some.inj oldAnswer)).symm
      subst reply
      have sameTable : nextLeft' = nextLeft := by
        rw [answered] at oldAnswer
        exact (congrArg Prod.snd (Option.some.inj oldAnswer)).symm
      subst nextLeft'
      obtain ⟨finalRight,rightRun,finalRelated⟩ :=
        ih digest nextRelated continued
          (fun row member => away row (List.mem_cons_of_mem _ member))
      refine ⟨finalRight,?_,finalRelated⟩
      simp [Query.sample,newAnswer,rightRun]

end Shrincs.Security.ROM.FirstHidden
