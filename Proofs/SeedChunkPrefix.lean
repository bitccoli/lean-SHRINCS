import Proofs.SeedKeygenPrefix
import Proofs.ChunkCostBound

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Candidate sixteen-byte chunks in first-occurrence order. This order is
    stable when later public queries repeat an earlier raw input. -/
def alignedQueryChunks (qs : List Bytes) : List Node :=
  qs.eraseDups.flatMap inputChunks

theorem alignedQueryChunks_append_prefix (qs rest : List Bytes) :
    alignedQueryChunks qs <+: alignedQueryChunks (qs ++ rest) := by
  simp only [alignedQueryChunks,List.eraseDups_append,List.flatMap_append]
  exact List.prefix_append _ _

theorem alignedQueryChunks_prefix {qs qs' : List Bytes}
    (hpre : qs <+: qs') :
    alignedQueryChunks qs <+: alignedQueryChunks qs' := by
  obtain ⟨rest,rfl⟩ := hpre
  exact alignedQueryChunks_append_prefix qs rest

theorem alignedQueryChunks_comparable {left right : List Bytes}
    (comparable : left <+: right ∨ right <+: left) :
    alignedQueryChunks left <+: alignedQueryChunks right ∨
    alignedQueryChunks right <+: alignedQueryChunks left := by
  rcases comparable with lr | rl
  · exact Or.inl (alignedQueryChunks_prefix lr)
  · exact Or.inr (alignedQueryChunks_prefix rl)

theorem alignedQueryChunks_le_four_blocks (qs : List Bytes) :
    (alignedQueryChunks qs).length ≤
      4 * ((qs.eraseDups.map fun a => Cost.blocks a.length).sum) := by
  let pref : Trace := qs.map (fun a => ⟨.direct,a,
    ⟨List.replicate 32 0,by simp⟩⟩)
  have rows (xs : List Bytes) :
      ((xs.map (fun a => (⟨.direct,a,
        ⟨List.replicate 32 0,by simp⟩⟩ : Entry))).filter
          (fun e => ordinary e.phase)).map Entry.input = xs := by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
        simp only [List.map_cons,List.filter_cons]
        change a :: ((rest.map (fun a => (⟨.direct,a,
          ⟨List.replicate 32 0,by simp⟩⟩ : Entry))).filter
            (fun e => ordinary e.phase)).map Entry.input = a :: rest
        exact congrArg (List.cons a) ih
  have inputs : ((pref.filter fun e => ordinary e.phase).map Entry.input) = qs :=
    rows qs
  have chunks : alignedPayloadChunks pref = alignedQueryChunks qs := by
    simp only [alignedPayloadChunks,alignedQueryChunks,inputs]
  have blocks :
      (((pref.filter fun e => ordinary e.phase).map Entry.input).eraseDups.map
        (fun a => Cost.blocks a.length)).sum =
      (qs.eraseDups.map fun a => Cost.blocks a.length).sum := by
    simp only [inputs]
  rw [← chunks,← blocks]
  exact alignedPayloadChunks_le_four_blocks pref

/-- A joint stop records an initial segment of the actual ordinary sampled
    inputs. The stopping input itself is included when it is a hidden hit. -/
theorem jointPublicQueries_prefix_sample
    (release : Disclosure) {p : Query α} {s last : Table}
    {value : α} {tr past : Trace}
    (run : p.sample s = some (value,tr,last)) :
    jointPublicQueries release p s past <+:
      (tr.filter fun e => ordinary e.phase).map Entry.input := by
  induction p generalizing s last value tr past with
  | done x =>
      cases run
      exact List.prefix_refl []
  | ask role a next ih =>
      simp only [Query.sample,Option.bind_eq_bind,
        Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,answer,⟨v,es,finalTable⟩,sub,eq⟩ := run
      cases eq
      by_cases hit : hidden release past s role a = true
      · have ord : ordinary role = true := by
          simpa [hidden] using (Bool.and_eq_true_iff.mp
            (Bool.and_eq_true_iff.mp hit).1).1
        simp only [jointPublicQueries,hit,ite_true,List.filter_cons,
          ord,List.map_cons]
        exact ⟨_,rfl⟩
      by_cases reuse : prequeryReuse past role a = true
      · simp [jointPublicQueries,hit,reuse]
      have tail := ih d (past := ⟨role,a,d⟩::past) sub
      simp only [jointPublicQueries,hit,reuse,Bool.false_eq_true,
        ite_false,answer,List.filter_cons]
      cases ord : ordinary role
      · simpa [ord] using tail
      · have cons : a :: jointPublicQueries release (next d) u
            (⟨role,a,d⟩::past) <+:
            a :: (es.filter fun e => ordinary e.phase).map Entry.input :=
          List.cons_prefix_cons.mpr ⟨rfl,tail⟩
        simpa [ord] using cons

theorem alignedQueryChunks_prefix_sample
    (release : Disclosure) {p : Query α} {s last : Table}
    {value : α} {tr past : Trace}
    (run : p.sample s = some (value,tr,last)) :
    alignedQueryChunks (jointPublicQueries release p s past) <+:
      alignedQueryChunks ((tr.filter fun e => ordinary e.phase).map Entry.input) :=
  alignedQueryChunks_prefix (jointPublicQueries_prefix_sample release run)

theorem joint_chunks_le_four_sampled_blocks
    (release : Disclosure) {p : Query α} {s last : Table}
    {value : α} {tr past : Trace}
    (run : p.sample s = some (value,tr,last)) :
    (alignedQueryChunks (jointPublicQueries release p s past)).length ≤
      4 * (((tr.filter fun e => ordinary e.phase).map Entry.input).eraseDups.map
        (fun a => Cost.blocks a.length)).sum := by
  have sub := (alignedQueryChunks_prefix_sample release
    (past := past) run).length_le
  have bound := alignedPayloadChunks_le_four_blocks tr
  change (alignedQueryChunks ((tr.filter fun e => ordinary e.phase).map Entry.input)).length ≤
      4 * (((tr.filter fun e => ordinary e.phase).map Entry.input).eraseDups.map
        (fun a => Cost.blocks a.length)).sum at bound
  exact Nat.le_trans sub bound

theorem jointPublicQueries_bind_left_prefix
    (release : Disclosure) (p : Query α) (f : α → Query β)
    (s : Table) (past : Trace) :
    jointPublicQueries release p s past <+:
      jointPublicQueries release (p >>= f) s past := by
  induction p generalizing s past with
  | done value => exact List.nil_prefix
  | ask role a next ih =>
      change jointPublicQueries release (Query.ask role a next) s past <+:
        jointPublicQueries release
          (Query.ask role a (fun d => next d >>= f)) s past
      by_cases hit : hidden release past s role a = true
      · simp [jointPublicQueries,hit]
      by_cases reuse : prequeryReuse past role a = true
      · simp [jointPublicQueries,hit,reuse]
      cases answer : s.answer a with
      | none => simp [jointPublicQueries,hit,reuse,answer]
      | some row =>
          obtain ⟨d,u⟩ := row
          have tail := ih d u (⟨role,a,d⟩::past)
          simp only [jointPublicQueries,hit,reuse,Bool.false_eq_true,
            ite_false,answer]
          cases ord : ordinary role
          · simpa [ord] using tail
          · simpa [ord] using
              (List.cons_prefix_cons.mpr (show a = a ∧
                jointPublicQueries release (next d) u (⟨role,a,d⟩::past) <+:
                jointPublicQueries release (next d >>= f) u
                  (⟨role,a,d⟩::past) from ⟨rfl,tail⟩))

theorem prefixes_comparable_of_comparable
    {shortL fullL shortR fullR : List α}
    (left : shortL <+: fullL) (right : shortR <+: fullR)
    (full : fullL <+: fullR ∨ fullR <+: fullL) :
    shortL <+: shortR ∨ shortR <+: shortL := by
  rcases full with lr | rl
  · exact List.prefix_or_prefix_of_prefix (left.trans lr) right
  · exact List.prefix_or_prefix_of_prefix left (right.trans rl)

end Shrincs.Security.ROM.FirstHidden
