import Proofs.SeedKeygenPairs

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Cache support and the chronological trace describe the same sampled
    calls, including repeated inputs that consume no fresh tape entry. -/
structure CacheTraceExact (s : Table) (past : Trace) : Prop where
  cacheKeys : ∀ a, (s.answers.lookup a).isSome = true →
    a ∈ past.map Entry.input
  traceCached : ∀ e ∈ past,
    s.answers.lookup e.input = some e.output

theorem cacheTraceExact_empty (fresh : List Digest) :
    CacheTraceExact ⟨[],fresh⟩ [] := by
  constructor
  · intro a cached
    cases cached
  · intro e member
    cases member

/-- One sampled answer, cached or fresh and in any phase, extends exact
    cache/trace correspondence. -/
theorem CacheTraceExact.answer
    {s u : Table} {past : Trace} {a : Bytes} {d : Digest}
    (exactCache : CacheTraceExact s past)
    (role : Phase)
    (answer : s.answer a = some (d,u)) :
    CacheTraceExact u (⟨role,a,d⟩::past) := by
  constructor
  · intro key cached
    by_cases same : key = a
    · subst key
      exact List.mem_cons_self
    · have oldCached : (s.answers.lookup key).isSome = true := by
        simpa only [answer_lookup_other answer same] using cached
      exact List.mem_cons_of_mem _ (exactCache.cacheKeys key oldCached)
  · intro e member
    rcases List.mem_cons.mp member with first | later
    · subst e
      exact (answer_keeps_lookup answer).1
    · exact (answer_keeps_lookup answer).2 _ _
        (exactCache.traceCached e later)

theorem CacheTraceExact.no_prior_private_on_miss
    {s : Table} {past : Trace}
    (exactCache : CacheTraceExact s past)
    (a : Bytes) (miss : s.answers.lookup a = none) :
    past.any (fun e => !ordinary e.phase && e.input == a) = false := by
  by_cases seen : past.any (fun e => !ordinary e.phase && e.input == a) = true
  · obtain ⟨e,member,condition⟩ := List.any_eq_true.mp seen
    simp only [Bool.and_eq_true,beq_iff_eq] at condition
    have cached := exactCache.traceCached e member
    rw [condition.2,miss] at cached
    cases cached
  · cases value : past.any (fun e => !ordinary e.phase && e.input == a) <;>
      simp_all

theorem CacheTraceExact.ordinary_closure
    {isPairedPrivate : Bytes → Prop} {swap : Bytes → Bytes}
    {pairs : List (Bytes × Bytes)} {s u : Table} {past : Trace}
    (exactCache : CacheTraceExact s past)
    (closed : PairedClosure isPairedPrivate swap pairs s past)
    (role : Phase) (ordinaryRole : ordinary role = true)
    (a : Bytes) (d : Digest)
    (answer : s.answer a = some (d,u)) :
    PairedClosure isPairedPrivate swap pairs u
      (⟨role,a,d⟩::past) :=
  closed.ordinary_answer role ordinaryRole a d answer
    (exactCache.no_prior_private_on_miss a)

/-- The concrete keygen sampled from an empty cache initializes both sides
    of the table/trace correspondence. -/
theorem sampled_keygen_cacheTraceExact
    (sk prf seed : Node) (layout : Layout)
    {ds : List Digest} {k : StatefulSecretKey}
    {tr : Trace} {last : Table}
    (run : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (k,tr,last)) :
    CacheTraceExact last tr.reverse := by
  constructor
  · intro a cached
    obtain ⟨row,member,eq⟩ := List.lookup_isSome_iff.mp cached
    have keyMember : a ∈ last.answers.map Prod.fst :=
      List.mem_map.mpr ⟨row,member,(beq_iff_eq.mp eq).symm⟩
    rcases Work.sample_answers_subset run a keyMember with initial | traced
    · cases initial
    · simpa using traced
  · intro e member
    exact (sample_lookup run).1 e (by simpa using member)

end Shrincs.Security.ROM.FirstHidden
