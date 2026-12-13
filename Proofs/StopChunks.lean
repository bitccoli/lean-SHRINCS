import Proofs.SeedChunkPrefix

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000

/-- Candidate 16-byte sources in the descriptor and grinding inputs. -/
def descriptorChunks (a : Bytes) : List Node :=
  [0,32,74].filterMap fun off =>
    let slice := (a.drop off).take 16
    if h : slice.length = 16 then some ⟨slice,h⟩ else none

/-- Candidate predecessors for both descriptor calls and addressed calls. -/
def stopChunks (a : Bytes) : List Node :=
  descriptorChunks a ++ inputChunks a

theorem descriptorChunks_length_le (a : Bytes) :
    (descriptorChunks a).length ≤ 3 := by
  unfold descriptorChunks
  exact List.length_filterMap_le _ _

private theorem inputChunks_le_payload_capacity (a : Bytes) :
    (inputChunks a).length ≤ (a.length - 86) / 16 := by
  let cap := (a.length - 86) / 16
  by_cases large : 35 ≤ cap
  · exact Nat.le_trans (by
      unfold inputChunks
      simpa using (List.length_filterMap_le
        (fun k =>
          let slice := (a.drop (86 + 16*k)).take 16
          if h : slice.length = 16 then some (⟨slice,h⟩ : Node) else none)
        (List.range 35))) large
  · have capLe : cap ≤ 35 := by omega
    have split : 35 = cap + (35 - cap) := by omega
    have tail :
        ((List.range (35 - cap)).map (cap + ·)).filterMap (fun k =>
          let slice := (a.drop (86 + 16*k)).take 16
          if h : slice.length = 16 then some (⟨slice,h⟩ : Node) else none) = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro j hj
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
      have short : ((a.drop (86 + 16*(cap+k))).take 16).length < 16 := by
        dsimp [cap]
        simp only [List.length_take,List.length_drop]
        omega
      simp only [List.length_take,List.length_drop] at short
      have neq : ((a.drop (86 + 16*(cap+k))).take 16).length ≠ 16 := by
        simpa only [List.length_take,List.length_drop] using
          (Nat.ne_of_lt short)
      simp only [dif_neg neq]
    unfold inputChunks
    rw [split,List.range_add,List.filterMap_append,tail]
    simpa [cap] using (List.length_filterMap_le
      (fun k =>
        let slice := (a.drop (86 + 16*k)).take 16
        if h : slice.length = 16 then some (⟨slice,h⟩ : Node) else none)
      (List.range cap))

/-- The descriptor candidates fit within the same four-chunks-per-SHA-block
    budget already used for addressed inputs. -/
theorem stopChunks_le_four_blocks (a : Bytes) :
    (stopChunks a).length ≤ 4 * Cost.blocks a.length := by
  have desc := descriptorChunks_length_le a
  have payload := inputChunks_le_payload_capacity a
  simp only [stopChunks,List.length_append]
  unfold Cost.blocks
  omega

/-- Descriptor and addressed candidates in first-occurrence query order. -/
def alignedStopChunks (qs : List Bytes) : List Node :=
  qs.eraseDups.flatMap stopChunks

theorem alignedStopChunks_prefix {qs qs' : List Bytes}
    (hpre : qs <+: qs') :
    alignedStopChunks qs <+: alignedStopChunks qs' := by
  obtain ⟨rest,rfl⟩ := hpre
  simp only [alignedStopChunks,List.eraseDups_append,List.flatMap_append]
  exact List.prefix_append _ _

private theorem stopChunks_list_le_four_blocks (xs : List Bytes) :
    (xs.flatMap stopChunks).length ≤
      4 * (xs.map fun a => Cost.blocks a.length).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      have one := stopChunks_le_four_blocks a
      omega

theorem alignedStopChunks_le_four_blocks (qs : List Bytes) :
    (alignedStopChunks qs).length ≤
      4 * (qs.eraseDups.map fun a => Cost.blocks a.length).sum := by
  exact stopChunks_list_le_four_blocks _

theorem joint_stop_chunks_le_four_sampled_blocks
    (release : Disclosure) {p : Query α} {s last : Table}
    {value : α} {tr past : Trace}
    (run : p.sample s = some (value,tr,last)) :
    (alignedStopChunks (jointPublicQueries release p s past)).length ≤
      4 * (((tr.filter fun e => ordinary e.phase).map Entry.input).eraseDups.map
        (fun a => Cost.blocks a.length)).sum := by
  have hpre := alignedStopChunks_prefix
    (jointPublicQueries_prefix_sample release (past := past) run)
  exact Nat.le_trans hpre.length_le
    (alignedStopChunks_le_four_blocks _)

end Shrincs.Security.ROM.FirstHidden
