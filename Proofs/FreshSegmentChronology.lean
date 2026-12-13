import Proofs.FreshSegmentBridge
import Proofs.InteractionPublicCost

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

/-- If the first use of a raw input is ordinary and the input also occurs in
    a wholly private segment, that ordinary use precedes the segment. -/
theorem first_ordinary_before_private_segment
    (tr before after preSeg segRows suffix : Trace) (entry : Entry) (a : Bytes)
    (split : tr = before ++ entry :: after)
    (embedded : tr = preSeg ++ segRows ++ suffix)
    (pub : ordinary entry.phase = true)
    (first : a ∉ before.map Entry.input)
    (privateRows : ∀ row ∈ segRows, ordinary row.phase = false)
    (inPrivate : a ∈ segRows.map Entry.input) :
    before.length < preSeg.length := by
  obtain ⟨row,rowMem,rowInput⟩ := List.mem_map.mp inPrivate
  obtain ⟨j,hj,rowAt⟩ := List.mem_iff_getElem.mp rowMem
  have rowFull : tr[preSeg.length+j]? = some row := by
    rw [embedded]
    rw [List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_append_right (by omega)]
    simpa [List.getElem?_eq_getElem hj] using congrArg some rowAt
  have entryFull : tr[before.length]? = some entry := by
    rw [split,List.getElem?_append_right (by omega)]
    simp
  by_cases goal : before.length < preSeg.length
  · exact goal
  ·
    have le : preSeg.length ≤ before.length := by omega
    by_cases afterSegment : preSeg.length + segRows.length ≤ before.length
    · have rowEarlier : preSeg.length + j < before.length := by omega
      have rowBefore : row ∈ before := by
        apply List.mem_iff_getElem?.mpr
        refine ⟨preSeg.length+j,?_⟩
        rw [split,List.getElem?_append_left rowEarlier] at rowFull
        exact rowFull
      exact False.elim (first (List.mem_map.mpr ⟨row,rowBefore,rowInput⟩))
    · have entryPrivate : entry ∈ segRows := by
        apply List.mem_iff_getElem?.mpr
        refine ⟨before.length-preSeg.length,?_⟩
        rw [embedded] at entryFull
        rw [List.getElem?_append_left (by simp; omega)] at entryFull
        rw [List.getElem?_append_right (by omega)] at entryFull
        simpa using entryFull
      rw [privateRows entry entryPrivate] at pub
      cases pub

end Shrincs.Security.ROM.FirstHidden
