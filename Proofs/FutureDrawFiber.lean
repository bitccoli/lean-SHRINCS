import Proofs.FreshInspectSeparation
import Proofs.QueryProbability

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace
set_option exponentiation.threshold 512
set_option maxRecDepth 4096
attribute [local irreducible] domain

/-- The aligned node chunks of one addressed hash input. -/
def inputChunks (a : Bytes) : List Node :=
  (List.range 35).filterMap fun k =>
      let slice := (a.drop (86 + 16*k)).take 16
      if h : slice.length = 16 then some ⟨slice,h⟩ else none

/-- Up to 35 aligned 16-byte payloads per distinct public SHA input.
    Repeated cache reads are deduplicated before counting targets. -/
def alignedPayloadChunks (pref : Trace) : List Node :=
  (((pref.filter fun e => ordinary e.phase).map Entry.input).eraseDups).flatMap inputChunks

private theorem chunks_length_le (a : Bytes) : (inputChunks a).length ≤ 35 := by
  unfold inputChunks
  have bound := List.length_filterMap_le
    (fun k : Nat =>
      let slice := (a.drop (86 + 16*k)).take 16
      if h : slice.length = 16 then some (⟨slice,h⟩ : Node) else none)
    (List.range 35)
  simpa using bound

private theorem chunksList_length_le (xs : List Bytes) :
    (xs.flatMap inputChunks).length ≤
      35 * xs.length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have cap := chunks_length_le a
    omega

theorem alignedPayloadChunks_length_le (pref : Trace) :
    (alignedPayloadChunks pref).length ≤
      35 * (((pref.filter fun e => ordinary e.phase).map Entry.input).eraseDups).length := by
  exact chunksList_length_le _

/-- For a fixed public prefix, one fresh digest can match at most one
    prefix fiber per distinct aligned payload. -/
theorem alignedPayloadChunks_fiber (pref : Trace) :
    domain.countP (fun d => decide (truncate16 d ∈ alignedPayloadChunks pref)) ≤
      35 * (((pref.filter fun e => ordinary e.phase).map Entry.input).eraseDups).length * 2^128 := by
  let targets := alignedPayloadChunks pref
  have h := Probability.target_count domain truncate16 targets (2^128) prefix_fiber
  have h' : domain.countP (fun d => decide (truncate16 d ∈ targets)) ≤
      targets.length * 2^128 := by
    calc
      _ = _ := by
        apply List.countP_congr
        intro d _
        by_cases member : truncate16 d ∈ targets <;> simp [member]
      _ ≤ _ := h
  exact Nat.le_trans h' (Nat.mul_le_mul_right _ (alignedPayloadChunks_length_le pref))

/-- The execution prefix immediately before the `idx`-th fresh cache miss.
    A replayed input adds a trace row without consuming a tape draw. -/
structure DrawPrefix where
  trace : Trace
  role : Phase
  input : Bytes
  keys : List Bytes

def beforeFreshDraw : Query α → Table → Nat → Option DrawPrefix
  | .done _, _, _ => none
  | .ask role a next, s, idx =>
    match s.answers.lookup a with
    | some v =>
      (beforeFreshDraw (next v) s idx).map
        (fun z => { z with trace := ⟨role,a,v⟩ :: z.trace })
    | none =>
      match s.fresh with
      | [] => none
      | v :: vs =>
        if idx = 0 then some ⟨[],role,a,s.answers.map Prod.fst⟩
        else
          (beforeFreshDraw (next v) ⟨(a,v)::s.answers,vs⟩ (idx-1)).map
            (fun z => { z with trace := ⟨role,a,v⟩ :: z.trace })

/-- The prefix's distinct inputs are held in the cache at the next miss.
    Exactly `idx` fresh draws have been consumed since the initial table. -/
theorem beforeFreshDraw_keys
    {p : Query α} {s : Table} {idx : Nat} {pref : DrawPrefix}
    (stop : beforeFreshDraw p s idx = some pref) :
    pref.keys.length = s.answers.length + idx ∧
      (pref.trace.map Entry.input) ⊆ pref.keys ∧
      (s.answers.map Prod.fst) ⊆ pref.keys := by
  induction p generalizing s idx pref with
  | done => simp [beforeFreshDraw] at stop
  | ask role a next ih =>
    cases lookup : s.answers.lookup a with
    | some v =>
      obtain ⟨z,hz,rfl⟩ : ∃ z, beforeFreshDraw (next v) s idx = some z ∧
          { z with trace := ⟨role,a,v⟩::z.trace } = pref := by
        simpa only [beforeFreshDraw,lookup,Option.map_eq_some_iff] using stop
      obtain ⟨len,seen,initial⟩ := ih v hz
      have aMem : a ∈ s.answers.map Prod.fst := by
        have h : (s.answers.lookup a).isSome = true := by simp [lookup]
        obtain ⟨row,member,eq⟩ := List.lookup_isSome_iff.mp h
        exact List.mem_map.mpr ⟨row,member,(beq_iff_eq.mp eq).symm⟩
      refine ⟨len,?_,initial⟩
      intro input member
      rcases List.mem_cons.mp member with rfl | later
      · exact initial aMem
      · exact seen later
    | none =>
      cases fresh : s.fresh with
      | nil => simp [beforeFreshDraw,lookup,fresh] at stop
      | cons v vs =>
        cases idx with
        | zero =>
          have eq : pref = ⟨[],role,a,s.answers.map Prod.fst⟩ := by
            simpa [beforeFreshDraw,lookup,fresh] using stop.symm
          subst pref
          exact ⟨by simp,by simp,fun _ h => h⟩
        | succ j =>
          obtain ⟨z,hz,rfl⟩ : ∃ z,
              beforeFreshDraw (next v) ⟨(a,v)::s.answers,vs⟩ j = some z ∧
              { z with trace := ⟨role,a,v⟩::z.trace } = pref := by
            simpa [beforeFreshDraw,lookup,fresh] using stop
          obtain ⟨len,seen,initial⟩ := ih v hz
          refine ⟨?_,?_,?_⟩
          · simpa [List.length_cons,Nat.add_assoc,Nat.add_comm 1 j] using len
          · intro input member
            rcases List.mem_cons.mp member with rfl | later
            · exact initial List.mem_cons_self
            · exact seen later
          · intro input member
            exact initial (List.mem_cons_of_mem _ member)

private theorem eraseDups_nodup_bytes : (xs : List Bytes) → xs.eraseDups.Nodup
  | [] => by simp
  | a::xs => by
      rw [List.eraseDups_cons,List.nodup_cons]
      constructor
      · intro member
        have filtered := List.mem_eraseDups.mp member
        obtain ⟨_,neq⟩ := List.mem_filter.mp filtered
        simp at neq
      · exact eraseDups_nodup_bytes (xs.filter fun b => !b == a)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_cons]
  have bound := List.length_filter_le (fun b : Bytes => !b == a) xs
  omega

/-- At the `idx`-th fresh miss from an empty cache, there are at most `idx`
    distinct ordinary inputs in the recorded prefix, even if cache hits
    repeat the same query arbitrarily many times. -/
theorem beforeFreshDraw_public_distinct_le
    {p : Query α} {ds : List Digest} {idx : Nat} {pref : DrawPrefix}
    (stop : beforeFreshDraw p ⟨[],ds⟩ idx = some pref) :
    (((pref.trace.filter fun e => ordinary e.phase).map Entry.input).eraseDups).length ≤ idx := by
  obtain ⟨length,seen,_⟩ := beforeFreshDraw_keys stop
  have subset : ((pref.trace.filter fun e => ordinary e.phase).map Entry.input).eraseDups ⊆
      pref.keys := by
    intro a member
    have inPublic := List.mem_eraseDups.mp member
    obtain ⟨row,rowMem,rfl⟩ := List.mem_map.mp inPublic
    exact seen (List.mem_map_of_mem (List.mem_filter.mp rowMem).1)
  have bound := (eraseDups_nodup_bytes _).length_le_of_subset subset
  simpa using Nat.le_trans bound (Nat.le_of_eq length)

/-- Replacing draw `idx` cannot change any oracle call made before that draw.
    This is independent of how the later signer or adversary branches. -/
theorem beforeFreshDraw_set (p : Query α) (answers : List (Bytes × Digest))
    (ds : List Digest) (idx : Nat) (d : Digest) (within : idx < ds.length) :
    beforeFreshDraw p ⟨answers,ds⟩ idx =
      beforeFreshDraw p ⟨answers,ds.set idx d⟩ idx := by
  induction p generalizing answers ds idx with
  | done => rfl
  | ask role a next ih =>
    unfold beforeFreshDraw
    cases lookup : answers.lookup a with
    | some v =>
      exact congrArg (Option.map fun z : DrawPrefix =>
        { z with trace := ⟨role,a,v⟩ :: z.trace })
        (ih v answers ds idx within)
    | none =>
      cases ds with
      | nil => simp at within
      | cons v vs =>
        cases idx with
        | zero => rfl
        | succ j =>
          have hj : j < vs.length := by simpa using within
          simp only [List.set,show j+1 = Nat.succ j by rfl,
            Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one]
          exact congrArg (Option.map fun z : DrawPrefix =>
            { z with trace := ⟨role,a,v⟩ :: z.trace })
            (ih v ((a,v)::answers) vs j hj)

/-- The prefix event at coordinate `idx` has a finite prefix-fiber bound.
    Future signing sites and queries may change when this draw changes. -/
theorem beforeFreshDraw_aligned_fiber (p : Query α)
    (ds : List Digest) (idx : Nat) (within : idx < ds.length) :
    domain.countP (fun d =>
      (beforeFreshDraw p ⟨[],ds.set idx d⟩ idx).any fun pref =>
        decide (truncate16 d ∈ alignedPayloadChunks pref.trace)) ≤
      match beforeFreshDraw p ⟨[],ds⟩ idx with
      | none => 0
      | some pref =>
        35 * (((pref.trace.filter fun e => ordinary e.phase).map Entry.input).eraseDups).length * 2^128 := by
  have invariant (d : Digest) := beforeFreshDraw_set p [] ds idx d within
  cases h : beforeFreshDraw p ⟨[],ds⟩ idx with
  | none =>
    simp only [h] at invariant ⊢
    simp [← invariant]
  | some pref =>
    simp only [h] at invariant ⊢
    have eq : (fun d =>
        (beforeFreshDraw p ⟨[],ds.set idx d⟩ idx).any fun z =>
          decide (truncate16 d ∈ alignedPayloadChunks z.trace)) =
        (fun d => decide (truncate16 d ∈ alignedPayloadChunks pref.trace)) := by
      funext d
      rw [← invariant d]
      rfl
    rw [eq]
    exact alignedPayloadChunks_fiber pref.trace

/-- Uniform bound for the future fresh-draw branch at a fixed tape slot.
    It counts distinct public inputs rather than repeated cache replays. -/
theorem beforeFreshDraw_fiber_le_index (p : Query α)
    (ds : List Digest) (idx : Nat) (within : idx < ds.length) :
    domain.countP (fun d =>
      (beforeFreshDraw p ⟨[],ds.set idx d⟩ idx).any fun pref =>
        decide (truncate16 d ∈ alignedPayloadChunks pref.trace)) ≤
      35 * idx * 2^128 := by
  have h := beforeFreshDraw_aligned_fiber p ds idx within
  cases stop : beforeFreshDraw p ⟨[],ds⟩ idx with
  | none =>
    have zero : domain.countP (fun d =>
        (beforeFreshDraw p ⟨[],ds.set idx d⟩ idx).any fun pref =>
          decide (truncate16 d ∈ alignedPayloadChunks pref.trace)) ≤ 0 := by
      simpa only [stop] using h
    exact Nat.le_trans zero (Nat.zero_le _)
  | some pref =>
    have distinct := beforeFreshDraw_public_distinct_le stop
    apply Nat.le_trans (by simpa only [stop] using h)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 35 distinct)

/-- A successful `beforeFreshDraw` result names the actual next row in any
    completed sampled trace on the same initial table. -/
theorem beforeFreshDraw_sound
    {p : Query α} {s : Table} {idx : Nat} {pref : DrawPrefix}
    (stop : beforeFreshDraw p s idx = some pref)
    {out : α} {tr : Trace} {last : Table}
    (run : p.sample s = some (out,tr,last)) :
    ∃ d suffix, tr = pref.trace ++ ⟨pref.role,pref.input,d⟩::suffix ∧
      s.fresh[idx]? = some d := by
  induction p generalizing s idx pref out tr last with
  | done => simp [beforeFreshDraw] at stop
  | ask role a next ih =>
    cases lookup : s.answers.lookup a with
    | some v =>
      have ans : s.answer a = some (v,s) := answer_cached lookup
      obtain ⟨z,hz,rfl⟩ : ∃ z, beforeFreshDraw (next v) s idx = some z ∧
          { z with trace := ⟨role,a,v⟩::z.trace } = pref := by
        simpa only [beforeFreshDraw,lookup,Option.map_eq_some_iff] using stop
      simp only [Query.sample,ans] at run
      cases h : (next v).sample s with
      | none => simp [h] at run
      | some result =>
        rcases result with ⟨u,tail,final⟩
        simp [h] at run
        rcases run with ⟨rfl,rfl,rfl⟩
        obtain ⟨digest,suffix,split,atIdx⟩ := ih v hz h
        exact ⟨digest,suffix,by rw [split]; rfl,atIdx⟩
    | none =>
      cases fresh : s.fresh with
      | nil => simp [beforeFreshDraw,lookup,fresh] at stop
      | cons v vs =>
        have ans : s.answer a = some (v,⟨(a,v)::s.answers,vs⟩) := by
          simp [Table.answer,lookup,fresh]
        cases idx with
        | zero =>
          have eq : pref = ⟨[],role,a,s.answers.map Prod.fst⟩ := by
            simpa [beforeFreshDraw,lookup,fresh] using stop.symm
          subst pref
          simp only [Query.sample,ans] at run
          cases h : (next v).sample ⟨(a,v)::s.answers,vs⟩ with
          | none => simp [h] at run
          | some result =>
            rcases result with ⟨u,tail,final⟩
            simp [h] at run
            rcases run with ⟨rfl,rfl,rfl⟩
            exact ⟨v,tail,rfl,by simp⟩
        | succ j =>
          obtain ⟨z,hz,rfl⟩ : ∃ z,
              beforeFreshDraw (next v) ⟨(a,v)::s.answers,vs⟩ j = some z ∧
              { z with trace := ⟨role,a,v⟩::z.trace } = pref := by
            simpa [beforeFreshDraw,lookup,fresh] using stop
          simp only [Query.sample,ans] at run
          cases h : (next v).sample ⟨(a,v)::s.answers,vs⟩ with
          | none => simp [h] at run
          | some result =>
            rcases result with ⟨u,tail,final⟩
            simp [h] at run
            rcases run with ⟨rfl,rfl,rfl⟩
            obtain ⟨digest,suffix,split,atIdx⟩ := ih v hz h
            exact ⟨digest,suffix,by rw [split]; rfl,by simpa [fresh] using atIdx⟩

/-- At an empty initial cache, the row selected by `beforeFreshDraw` uses
    exactly tape digest `ds[idx]`. -/
theorem beforeFreshDraw_sample_row
    {p : Query α} {ds : List Digest} {idx : Nat}
    (within : idx < ds.length) {pref : DrawPrefix}
    (stop : beforeFreshDraw p ⟨[],ds⟩ idx = some pref)
    {out : α} {tr : Trace} {last : Table}
    (run : p.sample ⟨[],ds⟩ = some (out,tr,last)) :
    ∃ suffix, tr = pref.trace ++
      ⟨pref.role,pref.input,ds[idx]'within⟩::suffix := by
  obtain ⟨d,suffix,split,atIdx⟩ := beforeFreshDraw_sound stop run
  have eq : d = ds[idx]'within := by
    simpa only [List.getElem?_eq_getElem within,Option.some.injEq] using atIdx.symm
  exact ⟨suffix,by simpa only [eq] using split⟩

/-- The finite-tape target count in the future-draw case, using `q` as a
    strict cap on the fresh-draw coordinate. -/
theorem beforeFreshDraw_fiber_le_budget (p : Query α)
    (ds : List Digest) (q idx : Nat)
    (hlen : ds.length = q) (within : idx < q) :
    domain.countP (fun d =>
      (beforeFreshDraw p ⟨[],ds.set idx d⟩ idx).any fun pref =>
        decide (truncate16 d ∈ alignedPayloadChunks pref.trace)) ≤
      35 * q * 2^128 := by
  have hidx : idx < ds.length := by omega
  apply Nat.le_trans (beforeFreshDraw_fiber_le_index p ds idx hidx)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 35 (by omega : idx ≤ q))

end Shrincs.Security.ROM.FirstHidden
