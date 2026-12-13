import Proofs.FutureGameCost

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- A full 16-byte payload at one of the 35 modeled aligned positions is a
    member of the candidate list for that exact raw SHA-256 input. -/
theorem input_chunk_of_aligned_slice (a : Bytes) (slot : Nat)
    (slotBound : slot < 35)
    (full : ((a.drop (86 + 16*slot)).take 16).length = 16) :
    (⟨(a.drop (86 + 16*slot)).take 16,full⟩ : Node) ∈ inputChunks a := by
  unfold inputChunks
  apply List.mem_filterMap.mpr
  refine ⟨slot,List.mem_range.mpr slotBound,?_⟩
  simp only [dite_eq_left full]

/-- The same candidate is present in the deduplicated public prefix whenever
    the corresponding raw input was queried ordinarily. -/
theorem aligned_payload_of_ordinary_row (pref : Trace) (row : Entry)
    (member : row ∈ pref) (pub : ordinary row.phase = true)
    (slot : Nat) (slotBound : slot < 35)
    (full : ((row.input.drop (86 + 16*slot)).take 16).length = 16) :
    (⟨(row.input.drop (86 + 16*slot)).take 16,full⟩ : Node) ∈
      alignedPayloadChunks pref := by
  have raw : row.input ∈
      ((pref.filter fun e => ordinary e.phase).map Entry.input).eraseDups := by
    apply List.mem_eraseDups.mpr
    exact List.mem_map.mpr
      ⟨row,List.mem_filter.mpr ⟨member,pub⟩,rfl⟩
  exact List.mem_flatMap.mpr
    ⟨row.input,raw,input_chunk_of_aligned_slice row.input slot slotBound full⟩

/-- A causal proof that a future private digest fills one aligned chunk of an
    earlier public query immediately triggers the finite future-draw event. -/
theorem beforeFreshDraw_future_match_of_public_chunk
    (p : Query α) (s : Table) (idx : Nat) (pref : DrawPrefix)
    (stop : beforeFreshDraw p s idx = some pref)
    (row : Entry) (member : row ∈ pref.trace)
    (pub : ordinary row.phase = true)
    (slot : Nat) (slotBound : slot < 35) (d : Digest)
    (sliceEq : (row.input.drop (86 + 16*slot)).take 16 =
      (truncate16 d).val) :
    (beforeFreshDraw p s idx).any (fun z =>
      decide (truncate16 d ∈ alignedPayloadChunks z.trace)) = true := by
  have full : ((row.input.drop (86 + 16*slot)).take 16).length = 16 := by
    rw [sliceEq]
    exact (truncate16 d).property
  have found := aligned_payload_of_ordinary_row pref.trace row member pub
    slot slotBound full
  have eq : (⟨(row.input.drop (86 + 16*slot)).take 16,full⟩ : Node) =
      truncate16 d := Subtype.ext sliceEq
  rw [eq] at found
  simp only [stop,Option.any_some,decide_eq_true_eq]
  exact found

/-- `DrawPrefix.trace` is the chronological prefix of the completed sampled
    trace, so any ordinary row occurring before the selected fresh draw can
    supply the aligned chunk witness directly. -/
theorem beforeFreshDraw_match_of_prior_sampled_row
    {p : Query α} {ds : List Digest} {idx : Nat} {pref : DrawPrefix}
    {out : α} {tr : Trace} {last : Table}
    (stop : beforeFreshDraw p ⟨[],ds⟩ idx = some pref)
    (run : p.sample ⟨[],ds⟩ = some (out,tr,last))
    (within : idx < ds.length)
    (row : Entry) (earlier : row ∈ tr.take pref.trace.length)
    (pub : ordinary row.phase = true)
    (slot : Nat) (slotBound : slot < 35)
    (sliceEq : (row.input.drop (86 + 16*slot)).take 16 =
      (truncate16 (ds[idx]'within)).val) :
    (beforeFreshDraw p ⟨[],ds⟩ idx).any (fun z =>
      decide (truncate16 (ds[idx]'within) ∈ alignedPayloadChunks z.trace)) = true := by
  obtain ⟨suffix,split⟩ := beforeFreshDraw_sample_row within stop run
  have prefixEq : tr.take pref.trace.length = pref.trace := by
    rw [split]
    exact List.take_append_length
  rw [prefixEq] at earlier
  exact beforeFreshDraw_future_match_of_public_chunk p ⟨[],ds⟩
    idx pref stop row earlier pub slot slotBound (ds[idx]'within) sliceEq

/-- A `FreshPrequery`-style first public row belongs to the prefix before a
    later fresh draw precisely when its trace clock is earlier. -/
theorem first_public_row_before_draw
    (tr before after : Trace) (entry : Entry) (clock : Nat)
    (split : tr = before ++ entry :: after)
    (earlier : before.length < clock) : entry ∈ tr.take clock := by
  subst tr
  rw [List.mem_take_iff_getElem]
  refine ⟨before.length,?_ ,?_⟩
  · simp only [List.length_append,List.length_cons]
    omega
  · simp

/-- The first ordinary use and an aligned future-node equality suffice to
    enter the event counted by `winning_future_draw_joint_numerator`. -/
theorem beforeFreshDraw_match_of_first_public_row
    {p : Query α} {ds : List Digest} {idx : Nat} {pref : DrawPrefix}
    {out : α} {tr : Trace} {last : Table}
    (stop : beforeFreshDraw p ⟨[],ds⟩ idx = some pref)
    (run : p.sample ⟨[],ds⟩ = some (out,tr,last))
    (within : idx < ds.length)
    (before after : Trace) (entry : Entry)
    (split : tr = before ++ entry :: after)
    (earlier : before.length < pref.trace.length)
    (pub : ordinary entry.phase = true)
    (slot : Nat) (slotBound : slot < 35)
    (sliceEq : (entry.input.drop (86 + 16*slot)).take 16 =
      (truncate16 (ds[idx]'within)).val) :
    (beforeFreshDraw p ⟨[],ds⟩ idx).any (fun z =>
      decide (truncate16 (ds[idx]'within) ∈ alignedPayloadChunks z.trace)) = true := by
  exact beforeFreshDraw_match_of_prior_sampled_row stop run within
    entry (first_public_row_before_draw tr before after entry pref.trace.length
      split earlier) pub slot slotBound sliceEq

end Shrincs.Security.ROM.FirstHidden
