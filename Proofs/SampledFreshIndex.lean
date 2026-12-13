import Proofs.FutureChunkWitness

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- A row whose input was neither in the initial cache nor earlier in the
    sampled trace is reached by some fresh-draw coordinate. -/
theorem beforeFreshDraw_of_first_occurrence_aux
    {p : Query α} {s : Table} {out : α} {tr : Trace} {last : Table}
    (run : p.sample s = some (out,tr,last))
    {before after : Trace} {row : Entry}
    (split : tr = before ++ row :: after)
    (miss : s.answers.lookup row.input = none)
    (fresh : row.input ∉ before.map Entry.input) :
    ∃ idx pref, beforeFreshDraw p s idx = some pref ∧
      pref.trace = before ∧ pref.role = row.phase ∧ pref.input = row.input := by
  induction p generalizing s out tr last before after row with
  | done value =>
      simp [Query.sample] at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      cases before <;> simp at split
  | ask role a next ih =>
      cases lookup : s.answers.lookup a with
      | some d =>
          have answer : s.answer a = some (d,s) := answer_cached lookup
          simp only [Query.sample,answer] at run
          cases tailRun : (next d).sample s with
          | none => simp [tailRun] at run
          | some result =>
              rcases result with ⟨value,tail,final⟩
              simp [tailRun] at run
              obtain ⟨rfl,rfl,rfl⟩ := run
              cases before with
              | nil =>
                  have rowEq : row = ⟨role,a,d⟩ := by
                    simpa using (List.cons.inj split).1.symm
                  rw [rowEq] at miss
                  rw [lookup] at miss
                  contradiction
              | cons head rest =>
                  have headEq : head = ⟨role,a,d⟩ := (List.cons.inj split).1.symm
                  have tailEq : tail = rest ++ row :: after := by
                    simpa [headEq] using (List.cons.inj split).2
                  have firstRest : row.input ∉ rest.map Entry.input := by
                    intro member
                    exact fresh (List.mem_cons_of_mem _ member)
                  obtain ⟨idx,pref,stop,traceEq,roleEq,inputEq⟩ :=
                    ih d tailRun tailEq miss firstRest
                  refine ⟨idx,{ pref with trace := ⟨role,a,d⟩ :: pref.trace },?_,?_,roleEq,inputEq⟩
                  · simp [beforeFreshDraw,lookup,stop]
                  · simp [headEq,traceEq]
      | none =>
          cases tape : s.fresh with
          | nil => simp [Query.sample,Table.answer,lookup,tape] at run
          | cons d ds =>
              let nextTable : Table := ⟨(a,d)::s.answers,ds⟩
              have answer : s.answer a = some (d,nextTable) := by
                simp [Table.answer,lookup,tape,nextTable]
              simp only [Query.sample,answer] at run
              cases tailRun : (next d).sample nextTable with
              | none => simp [tailRun] at run
              | some result =>
                  rcases result with ⟨value,tail,final⟩
                  simp [tailRun] at run
                  obtain ⟨rfl,rfl,rfl⟩ := run
                  cases before with
                  | nil =>
                      have rowEq : row = ⟨role,a,d⟩ := by
                        simpa using (List.cons.inj split).1.symm
                      subst row
                      refine ⟨0,⟨[],role,a,s.answers.map Prod.fst⟩,?_,rfl,rfl,rfl⟩
                      simp [beforeFreshDraw,lookup,tape]
                  | cons head rest =>
                      have headEq : head = ⟨role,a,d⟩ := (List.cons.inj split).1.symm
                      have tailEq : tail = rest ++ row :: after := by
                        simpa [headEq] using (List.cons.inj split).2
                      have different : row.input ≠ a := by
                        intro same
                        exact fresh (by simp [headEq,same])
                      have missNext : nextTable.answers.lookup row.input = none := by
                        have neqB : (row.input == a) = false := by
                          simpa [beq_iff_eq] using different
                        simp [nextTable,List.lookup_cons,neqB,miss]
                      have firstRest : row.input ∉ rest.map Entry.input := by
                        intro member
                        exact fresh (List.mem_cons_of_mem _ member)
                      obtain ⟨idx,pref,stop,traceEq,roleEq,inputEq⟩ :=
                        ih d tailRun tailEq missNext firstRest
                      refine ⟨idx+1,{ pref with trace := ⟨role,a,d⟩ :: pref.trace },?_,?_,roleEq,inputEq⟩
                      · simp only [beforeFreshDraw,lookup,tape]
                        change (beforeFreshDraw (next d) nextTable idx).map
                          (fun z => { z with trace := ⟨role,a,d⟩ :: z.trace }) =
                            some { pref with trace := ⟨role,a,d⟩ :: pref.trace }
                        rw [stop]
                        rfl
                      · simp [headEq,traceEq]

/-- The pending table keys are exactly the initial cache keys plus raw inputs
    seen before the selected miss. New keys are inserted only once. -/
theorem beforeFreshDraw_keys_support
    {p : Query α} {s : Table} {idx : Nat} {pref : DrawPrefix}
    (stop : beforeFreshDraw p s idx = some pref)
    (initial : (s.answers.map Prod.fst).Nodup) :
    pref.keys.Nodup ∧
      ∀ a, a ∈ pref.keys ↔
        a ∈ s.answers.map Prod.fst ∨ a ∈ pref.trace.map Entry.input := by
  induction p generalizing s idx pref with
  | done => simp [beforeFreshDraw] at stop
  | ask role key next ih =>
      cases lookup : s.answers.lookup key with
      | some d =>
          obtain ⟨z,hz,rfl⟩ : ∃ z, beforeFreshDraw (next d) s idx = some z ∧
              { z with trace := ⟨role,key,d⟩ :: z.trace } = pref := by
            simpa only [beforeFreshDraw,lookup,Option.map_eq_some_iff] using stop
          obtain ⟨nodup,support⟩ := ih d hz initial
          have keyMem : key ∈ s.answers.map Prod.fst := by
            have h : (s.answers.lookup key).isSome = true := by simp [lookup]
            obtain ⟨pair,member,eq⟩ := List.lookup_isSome_iff.mp h
            exact List.mem_map.mpr ⟨pair,member,(beq_iff_eq.mp eq).symm⟩
          refine ⟨nodup,?_⟩
          intro a
          simp only [List.map_cons,List.mem_cons]
          rw [support]
          constructor
          · intro h
            rcases h with old | later
            · exact Or.inl old
            · exact Or.inr (Or.inr later)
          · intro h
            rcases h with old | same | later
            · exact Or.inl old
            · exact Or.inl (same ▸ keyMem)
            · exact Or.inr later
      | none =>
          cases tape : s.fresh with
          | nil => simp [beforeFreshDraw,lookup,tape] at stop
          | cons d ds =>
              have absent : key ∉ s.answers.map Prod.fst := by
                intro mem
                obtain ⟨pair,member,eq⟩ := List.mem_map.mp mem
                have some : (s.answers.lookup key).isSome = true :=
                  List.lookup_isSome_iff.mpr
                    ⟨pair,member,by simpa [beq_iff_eq] using eq.symm⟩
                simp [lookup] at some
              cases idx with
              | zero =>
                  have eq : pref = ⟨[],role,key,s.answers.map Prod.fst⟩ := by
                    simpa [beforeFreshDraw,lookup,tape] using stop.symm
                  subst pref
                  exact ⟨initial,by intro a; simp⟩
              | succ j =>
                  obtain ⟨z,hz,rfl⟩ : ∃ z,
                      beforeFreshDraw (next d) ⟨(key,d)::s.answers,ds⟩ j = some z ∧
                      { z with trace := ⟨role,key,d⟩ :: z.trace } = pref := by
                    simpa [beforeFreshDraw,lookup,tape] using stop
                  have nextNodup : (((key,d)::s.answers).map Prod.fst).Nodup := by
                    simpa using List.nodup_cons.mpr ⟨absent,initial⟩
                  obtain ⟨nodup,support⟩ := ih d hz nextNodup
                  refine ⟨nodup,?_⟩
                  intro a
                  have h := support a
                  simp only [List.map_cons,List.mem_cons] at h ⊢
                  rw [h]
                  simp only [or_assoc,or_left_comm,or_comm]

/-- With no initial cache, the fresh-draw coordinate is exactly the number
    of distinct raw inputs in the chronological prefix. -/
theorem beforeFreshDraw_index_eq_distinct
    {p : Query α} {ds : List Digest} {idx : Nat} {pref : DrawPrefix}
    {before : Trace}
    (stop : beforeFreshDraw p ⟨[],ds⟩ idx = some pref)
    (traceEq : pref.trace = before) :
    idx = (before.map Entry.input).eraseDups.length := by
  have length := (beforeFreshDraw_keys stop).1
  obtain ⟨nodup,support⟩ := beforeFreshDraw_keys_support stop (by simp)
  have perm : pref.keys.Perm (before.map Entry.input).eraseDups :=
    (List.perm_ext_iff_of_nodup nodup
      (eraseDups_nodup_bytes (before.map Entry.input))).2 (by
        intro a
        rw [support,traceEq]
        simp)
  have size := perm.length_eq
  simpa using length.symm.trans size

/-- Starting from an empty cache, the first occurrence of a raw input is
    exactly one of the ideal tape's fresh draws, even after any number of
    earlier cache replays. -/
theorem beforeFreshDraw_of_first_occurrence
    {p : Query α} {ds : List Digest} {out : α} {tr : Trace}
    {last : Table}
    (run : p.sample ⟨[],ds⟩ = some (out,tr,last))
    (before after : Trace) (row : Entry)
    (split : tr = before ++ row :: after)
    (fresh : row.input ∉ before.map Entry.input) :
    ∃ (idx : Nat) (within : idx < ds.length) (pref : DrawPrefix),
      beforeFreshDraw p ⟨[],ds⟩ idx = some pref ∧
      pref.trace = before ∧ row.output = ds[idx]'within := by
  obtain ⟨idx,pref,stop,traceEq,roleEq,inputEq⟩ :=
    beforeFreshDraw_of_first_occurrence_aux run split (by rfl) fresh
  obtain ⟨digest,suffix,splitDraw,atIdx⟩ := beforeFreshDraw_sound stop run
  have within : idx < ds.length := by
    by_cases h : idx < ds.length
    · exact h
    · have missing : ds[idx]? = none := List.getElem?_eq_none (by omega)
      rw [missing] at atIdx
      cases atIdx
  have digestEq : digest = ds[idx]'within := by
    simpa only [List.getElem?_eq_getElem within,Option.some.injEq] using atIdx.symm
  have sameRow : row = ⟨pref.role,pref.input,digest⟩ := by
    have h : row :: after = ⟨pref.role,pref.input,digest⟩ :: suffix := by
      apply List.append_cancel_left (as := before)
      calc
        before ++ row :: after = tr := split.symm
        _ = before ++ ⟨pref.role,pref.input,digest⟩ :: suffix := by
          simpa only [traceEq] using splitDraw
    exact (List.cons.inj h).1
  refine ⟨idx,within,pref,stop,traceEq,?_⟩
  rw [sameRow,digestEq]

/-- The explicit index form used by the fresh-prequery descent: cache hits
    contribute trace rows but do not increment the distinct-input count. -/
theorem beforeFreshDraw_of_first_occurrence_index
    {p : Query α} {ds : List Digest} {out : α} {tr : Trace}
    {last : Table}
    (run : p.sample ⟨[],ds⟩ = some (out,tr,last))
    (before after : Trace) (row : Entry)
    (split : tr = before ++ row :: after)
    (fresh : row.input ∉ before.map Entry.input) :
    let idx := (before.map Entry.input).eraseDups.length
    ∃ (within : idx < ds.length) (pref : DrawPrefix),
      beforeFreshDraw p ⟨[],ds⟩ idx = some pref ∧
      pref.trace = before ∧ row.output = ds[idx]'within := by
  obtain ⟨idx,within,pref,stop,traceEq,outputEq⟩ :=
    beforeFreshDraw_of_first_occurrence run before after row split fresh
  have indexEq := beforeFreshDraw_index_eq_distinct stop traceEq
  subst idx
  exact ⟨within,pref,stop,traceEq,outputEq⟩

end Shrincs.Security.ROM.FirstHidden
