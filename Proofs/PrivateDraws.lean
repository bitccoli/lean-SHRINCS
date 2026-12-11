import Proofs.SampledOracle

namespace Shrincs.Security.Shared

/-- Interpret honest oracle code against independent labels, consuming one per
    call. A separate uniqueness proof permits this interpreter to stand in for
    the memoized oracle during a private phase. -/
def Query.serial : Query α → List Digest → Option (α × Trace × List Digest)
  | .done x, ds => some (x,[],ds)
  | .ask _ _ _, [] => none
  | .ask role input next, d::ds => do
    let (x,tr,rest) ← (next d).serial ds
    return (x,⟨role,input,d⟩::tr,rest)

theorem serial_labels {p : Query α} {ds out tr suffix}
    (run : p.serial ds = some (out,tr,suffix)) : (tr.map Entry.output) ++ suffix = ds := by
  induction p generalizing ds out tr suffix with
  | done x =>
    cases run
    rfl
  | ask role input next ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [Query.serial,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨result,es,left⟩,sub,heq⟩ := run
      cases heq
      exact congrArg (d::·) (ih d sub)

/-- Distinct serialized operands make every step fresh. The theorem is
    pointwise in the labels, so it also applies to finite uniform label tapes. -/
theorem serial_fresh {p : Query α} {t : Table} {out tr suffix}
    (run : p.serial t.fresh = some (out,tr,suffix))
    (unique : (tr.map Entry.input).Nodup)
    (fresh : ∀ e ∈ tr, t.answers.lookup e.input = none) :
    p.sample t = some (out,tr,⟨(tr.map (fun e => (e.input,e.output))).reverse ++ t.answers,suffix⟩) := by
  induction p generalizing t out tr suffix with
  | done x =>
    cases run
    cases t
    rfl
  | ask role input next ih =>
    rcases t with ⟨cache,ds⟩
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [Query.serial,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨result,es,left⟩,sub,heq⟩ := run
      cases heq
      have empty := fresh _ List.mem_cons_self
      change cache.lookup input = none at empty
      obtain ⟨different,rest⟩ := List.nodup_cons.mp unique
      have cacheMiss (e) (he : e ∈ es) : ((input,d)::cache).lookup e.input = none := by
        have h : e.input ≠ input := by
          intro eq
          apply different
          rw [← eq]
          exact List.mem_map.mpr ⟨e,he,rfl⟩
        simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr h]
        exact fresh e (List.mem_cons_of_mem _ he)
      have continuation := ih d (t := ⟨(input,d)::cache,ds⟩) sub rest cacheMiss
      simp [Query.sample,Table.answer,empty,bind,Option.bind,continuation,List.append_assoc]

/-- On any padded tape with a complete private trace of distinct inputs,
    the independent labels are exactly the prefix consumed by the real table.
    A tag-disjointness proof for key generation can use this transfer without
    assuming that the later public transcript preserves independence. -/
theorem privateDraws {p : Query α} {ds out tr suffix}
    (run : p.serial ds = some (out,tr,suffix))
    (unique : (tr.map Entry.input).Nodup) :
    (p.sample ⟨[],ds⟩).any
        (fun (_,trace,last) => ((trace.map Entry.output) ++ last.fresh) == ds) = true := by
  rw [serial_fresh (t := ⟨[],ds⟩) run unique (by simp)]
  simp only [Option.any_some,serial_labels run,beq_self_eq_true]

/-- A total function extends the operands already assigned in the table. -/
def Extends (cache : List (Bytes × Digest)) (H : Bytes → Digest) : Prop :=
  ∀ a d, cache.lookup a = some d → H a = d

private theorem audit_fresh_exists (p : Query α) (cache : List (Bytes × Digest)) (len : Nat)
    (clean : ∀ H : Bytes → Digest, Extends cache H →
      let tr := (p.audit H).2
      tr.length = len ∧ ((cache.map Prod.fst) ++ tr.map Entry.input).Nodup)
    (ds : List Digest) (length : len ≤ ds.length) :
    ∃ out tr rest,
      p.serial ds = some (out,tr,rest) ∧ tr.length = len ∧
        ((cache.map Prod.fst) ++ tr.map Entry.input).Nodup := by
  have extend (ls : List (Bytes × Digest)) :
      Extends ls (fun k => (ls.lookup k).getD ⟨List.replicate 32 0,by simp⟩) := by
    intro a d lookup
    simp [lookup]
  induction p generalizing cache len ds with
  | done v =>
    obtain ⟨eq,nodup⟩ := clean _ (extend cache)
    exact ⟨v,[],ds,rfl,eq,nodup⟩
  | ask role a next ih =>
    obtain ⟨size,unique⟩ := clean _ (extend cache)
    simp only [Query.audit,List.length_cons] at size
    have absent : cache.lookup a = none := by
      cases status : cache.lookup a with
      | none => rfl
      | some d =>
        obtain ⟨row,mem,eq⟩ := List.lookup_isSome_iff.mp (by simp [status] : (cache.lookup a).isSome = true)
        have duplicate : a ∈ cache.map Prod.fst := List.mem_map.mpr ⟨row,mem,(beq_iff_eq.mp eq).symm⟩
        exact False.elim ((List.nodup_append.mp unique).2.2 a duplicate a List.mem_cons_self rfl)
    cases ds with
    | nil => simp at length; omega
    | cons d ds =>
      let c := ((a,d)::cache)
      have nextClean (H : Bytes → Digest) (filled : Extends c H) :
          let tr := ((next d).audit H).2
          tr.length = len-1 ∧ ((c.map Prod.fst) ++ tr.map Entry.input).Nodup := by
        have hA : H a = d := filled a d List.lookup_cons_self
        have old : Extends cache H := by
          intro k v hv
          have ne : k ≠ a := by intro eq; subst k; simp_all
          apply filled k v
          simpa [c,List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using hv
        obtain ⟨ss,uu⟩ := clean H old
        simp only [Query.audit,hA,List.length_cons] at ss uu
        refine ⟨by omega,?_⟩
        have nd := (List.nodup_append.mp uu).2.1
        have disj := (List.nodup_append.mp uu).2.2
        have hh := (List.nodup_append.mp uu).1
        simp only [c,List.map_cons,List.cons_append,List.nodup_cons]
        refine ⟨?_,List.nodup_append.mpr ⟨hh,(List.nodup_cons.mp nd).2,?_⟩⟩
        · intro mem
          exact (List.mem_append.mp mem).elim
            (fun bad => disj a bad a List.mem_cons_self rfl)
            (List.nodup_cons.mp nd).1
        · exact fun k hk y hy => disj k hk y (List.mem_cons_of_mem _ hy)
      obtain ⟨x,es,rest,ran,ls,uq⟩ := ih d c (len-1) nextClean ds (by simp at length; omega)
      refine ⟨x,⟨role,a,d⟩::es,rest,by simp [Query.serial,ran,bind,Option.bind],by simp; omega,?_⟩
      simp only [c,List.map_cons,List.cons_append,List.nodup_cons] at uq
      refine List.nodup_append.mpr ⟨(List.nodup_append.mp uq.2).1,?_ ,?_⟩
      · exact List.nodup_cons.mpr ⟨fun h => uq.1 (List.mem_append_right _ h), (List.nodup_append.mp uq.2).2.1⟩
      · intro k hk y hy eq
        subst y
        rcases List.mem_cons.mp hy with ea | tail
        · change k = a at ea
          exact uq.1 (List.mem_append_left _ (ea ▸ hk))
        · exact (List.nodup_append.mp uq.2).2.2 _ hk _ tail rfl

/-- Uniformly fresh private programs consume a fixed prefix of any sufficiently
    long ideal tape. The serial and memoized returns and traces coincide. -/
theorem audit_fresh_tape (p : Query α) (len : Nat)
    (clean : ∀ H : Bytes → Digest, let tr := (p.audit H).2
      tr.length = len ∧ (tr.map Entry.input).Nodup)
    (ds : List Digest) (length : len ≤ ds.length) :
    ∃ out tr rest last, p.sample ⟨[],ds⟩ = some (out,tr,last) ∧
      tr.length = len ∧ last.fresh = rest ∧ tr.map Entry.output = ds.take len := by
  obtain ⟨x,tr,rest,run,sz,distinct⟩ :=
    audit_fresh_exists p [] len (fun H _ => by simpa using clean H) ds length
  simp only [List.map_nil,List.nil_append] at distinct
  refine ⟨x,tr,rest,⟨(tr.map fun e => (e.input,e.output)).reverse,rest⟩,?_,sz,rfl,?_⟩
  · simpa only [List.append_nil] using serial_fresh (t := ⟨[],ds⟩) run distinct (by simp)
  · rw [← serial_labels run]
    have l : (tr.map Entry.output).length = len := by simp [sz]
    exact (List.take_left' l).symm

/-- A private program with distinct inputs consumes exactly its declared
    number of fresh labels. Its final unused tape is the original suffix. -/
theorem audit_fresh_tape_suffix (p : Query α) (len : Nat)
    (clean : ∀ H : Bytes → Digest, let tr := (p.audit H).2
      tr.length = len ∧ (tr.map Entry.input).Nodup)
    (ds : List Digest) (length : len ≤ ds.length) :
    ∃ out tr last, p.sample ⟨[],ds⟩ = some (out,tr,last) ∧
      last.fresh = ds.drop len := by
  obtain ⟨out,tr,rest,run,size,unique⟩ :=
    audit_fresh_exists p [] len (fun H _ => by simpa using clean H) ds length
  have sampled := serial_fresh (t := ⟨[],ds⟩) run unique (by simp)
  have remaining : rest = ds.drop len := by
    have labels := serial_labels run
    have width : (tr.map Entry.output).length = len := by simp [size]
    rw [← labels]
    simp [width]
  exact ⟨out,tr,⟨(tr.map fun e => (e.input,e.output)).reverse,rest⟩,
    by simpa using sampled,remaining⟩


end Shrincs.Security.Shared
