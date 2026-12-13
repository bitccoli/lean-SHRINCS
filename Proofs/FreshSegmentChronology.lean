import Proofs.FreshSegmentBridge
import Proofs.InteractionPublicCost

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512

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

/-- For the actual fresh residual, its first ordinary operand query precedes
    the admitted stateless signer segment that uses that raw operand. -/
theorem fresh_prequery_before_actual_signer
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (depth : l.depth = 8)
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    (fresh : FreshPrequery pk t x tr last) :
    letI : HashSemantics := world last
    ∃ (a : Bytes) (segment : Trace × Trace)
      (rows : List (OriginExpr × Entry)) (before : Trace),
      rows.map Prod.snd = segment.2 ∧
      SelectedRows (keyFromTape l e) segment.1 rows ∧
      a ∈ segment.2.map Entry.input ∧
      (∀ row ∈ segment.2, ordinary row.phase = false) ∧
      before.length < segment.1.length ∧
      ∃ suffix entry after,
        tr = segment.1 ++ segment.2 ++ suffix ∧
        tr = before ++ entry :: after ∧
        ordinary entry.phase = true ∧ entry.input = a ∧
        a ∉ before.map Entry.input := by
  letI : HashSemantics := world last
  obtain ⟨a,z,segment,rows,⟨before,entry,after,split,pub,input,first⟩,
    ⟨counter,rand,signedWire,segmentEq⟩,rowsEq,selected,inSeg,suffix,embedded⟩ :=
      fresh_prequery_actual_sign_segment run depth nonzero fresh
  have privateRows : ∀ row ∈ segment.2, ordinary row.phase = false := by
    intro row member
    rw [segmentEq] at member
    have noOrd := privOnly_audit_ordinary_nil evalHash
      (privOnly_sign z.message z.context (keyFromTape l e) counter rand)
    by_cases role : ordinary row.phase = true
    · have inOrd : row.input ∈ ordinaryInputs
        (Oracle.sign (query .signing) z.message z.context
          (keyFromTape l e) counter rand |>.audit evalHash).2 := by
        exact List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨member,role⟩,rfl⟩
      rw [noOrd] at inOrd
      cases inOrd
    · cases h : ordinary row.phase <;> simp [h] at role ⊢
  refine ⟨a,segment,rows,before,rowsEq,selected,inSeg,privateRows,?_,suffix,entry,after,
    embedded,split,pub,input,first⟩
  exact first_ordinary_before_private_segment tr before after
    segment.1 segment.2 suffix entry a split embedded pub first privateRows inSeg

end Shrincs.Security.ROM.FirstHidden
