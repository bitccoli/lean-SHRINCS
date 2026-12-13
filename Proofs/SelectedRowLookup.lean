import Proofs.FreshSegmentChronology
import Proofs.OriginByteSources

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option exponentiation.threshold 512

/-- Locate a constructor-selected input within its actual chronological
    prefix, without unfolding the complete signer. -/
theorem SelectedRows.locate
    (k : StatefulSecretKey) (past : Trace)
    (rows : List (OriginExpr × Entry))
    (selected : SelectedRows k past rows)
    (expr : OriginExpr) (row : Entry)
    (member : (expr,row) ∈ rows) :
    ∃ before after,
      rows = before ++ (expr,row) :: after ∧
      row.input = expr.eval k (past ++ before.map Prod.snd) ∧
      expr.WellFormed (past ++ before.map Prod.snd)
        (past ++ before.map Prod.snd).length ∧
      expr.HasActiveSource k (past ++ before.map Prod.snd) := by
  induction rows generalizing past with
  | nil => cases member
  | cons pair tail ih =>
      obtain ⟨headExpr,headRow⟩ := pair
      obtain ⟨headWell,headActive,headEq,tailSelected⟩ := selected
      rcases List.mem_cons.mp member with head | later
      · cases head
        exact ⟨[],tail,rfl,by simpa using headEq,
          by simpa using headWell,by simpa using headActive⟩
      · obtain ⟨before,after,split,input,well,active⟩ :=
          ih (past ++ [headRow]) tailSelected later
        refine ⟨(headExpr,headRow)::before,after,?_,?_⟩
        · simp [split]
        · constructor
          · simpa [List.map_cons,List.append_assoc] using input
          · constructor
            · simpa [List.map_cons,List.append_assoc] using well
            · simpa [List.map_cons,List.append_assoc] using active

/-- A raw input in a selected signer segment has a concrete selected
    expression and the exact earlier trace prefix on which it was evaluated. -/
theorem SelectedRows.locate_input
    (k : StatefulSecretKey) (past : Trace)
    (rows : List (OriginExpr × Entry))
    (selected : SelectedRows k past rows)
    (a : Bytes) (member : a ∈ (rows.map Prod.snd).map Entry.input) :
    ∃ (expr : OriginExpr) (row : Entry) (before after : List (OriginExpr × Entry)),
      rows = before ++ (expr,row) :: after ∧
      row.input = a ∧
      row.input = expr.eval k (past ++ before.map Prod.snd) ∧
      expr.WellFormed (past ++ before.map Prod.snd)
        (past ++ before.map Prod.snd).length ∧
      expr.HasActiveSource k (past ++ before.map Prod.snd) := by
  obtain ⟨row,rowMem,rowInput⟩ := List.mem_map.mp member
  obtain ⟨pair,pairMem,pairEq⟩ := List.mem_map.mp rowMem
  obtain ⟨expr,entry⟩ := pair
  cases pairEq
  obtain ⟨before,after,split,input,well,active⟩ :=
    selected.locate k past rows expr entry pairMem
  exact ⟨expr,entry,before,after,split,rowInput,input,well,active⟩

/-- A selected signer row has the expected global index in the complete
    sampled trace, even after later verifier replay extends that trace. -/
theorem selected_signer_row_global_index
    (tr : Trace) (segment : Trace × Trace) (suffix : Trace)
    (rows prior later : List (OriginExpr × Entry))
    (expr : OriginExpr) (row : Entry)
    (embedded : tr = segment.1 ++ segment.2 ++ suffix)
    (projection : rows.map Prod.snd = segment.2)
    (split : rows = prior ++ (expr,row) :: later) :
    tr[segment.1.length + prior.length]? = some row := by
  have rowInSegment : segment.2[prior.length]? = some row := by
    rw [← projection,split,List.map_append]
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [embedded]
  rw [List.getElem?_append_left (by simp [← projection,split])]
  rw [List.getElem?_append_right (by omega)]
  simpa using rowInSegment

/-- The actual stateless fresh residual has a first ordinary query before a
    signer row whose raw input is built by a constructor-selected expression. -/
theorem fresh_prequery_selected_signer_row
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
      (rows : List (OriginExpr × Entry))
      (before : Trace) (expr : OriginExpr) (row : Entry)
      (prior later : List (OriginExpr × Entry)),
      rows.map Prod.snd = segment.2 ∧
      SelectedRows (keyFromTape l e) segment.1 rows ∧
      before.length < segment.1.length ∧
      rows = prior ++ (expr,row) :: later ∧
      row.input = a ∧
      row.input = expr.eval (keyFromTape l e)
        (segment.1 ++ prior.map Prod.snd) ∧
      tr[segment.1.length + prior.length]? = some row ∧
      expr.WellFormed (segment.1 ++ prior.map Prod.snd)
        (segment.1 ++ prior.map Prod.snd).length ∧
      expr.HasActiveSource (keyFromTape l e)
        (segment.1 ++ prior.map Prod.snd) ∧
      (∃ position source,
        (position,source) ∈ expr.byteSources (keyFromTape l e)
          (segment.1 ++ prior.map Prod.snd) ∧
        position < row.input.length ∧
        match source with
        | .reply producer _ =>
            producer < (segment.1 ++ prior.map Prod.snd).length
        | .skSeed _ | .skPrf _ => True) ∧
      ∃ suffix entry after,
        tr = segment.1 ++ segment.2 ++ suffix ∧
        tr = before ++ entry :: after ∧
        ordinary entry.phase = true ∧ entry.input = a ∧
        a ∉ before.map Entry.input := by
  letI : HashSemantics := world last
  obtain ⟨a,segment,rows,before,rowsEq,selected,inSeg,_,earlier,
    suffix,entry,after,embedded,split,pub,input,first⟩ :=
      fresh_prequery_before_actual_signer run depth nonzero fresh
  have inRows : a ∈ (rows.map Prod.snd).map Entry.input := by
    rw [rowsEq]
    exact inSeg
  obtain ⟨expr,row,prior,later,rowSplit,rowInput,origin,well,active⟩ :=
    selected.locate_input (keyFromTape l e) segment.1 rows a inRows
  let k := keyFromTape l e
  let past := segment.1 ++ prior.map Prod.snd
  obtain ⟨position,source,byteMem⟩ :=
    (expr.active_iff_byte_source k past).mp active
  have positionBound : position < row.input.length := by
    rw [origin]
    exact expr.byte_source_position_lt k past byteMem
  have rowGlobal := selected_signer_row_global_index tr segment suffix
    rows prior later expr row embedded rowsEq rowSplit
  refine ⟨a,segment,rows,before,expr,row,prior,later,
    rowsEq,selected,earlier,rowSplit,rowInput,origin,rowGlobal,well,active,
    ⟨position,source,byteMem,positionBound,?_⟩,
    suffix,entry,after,embedded,split,pub,input,first⟩
  cases source with
  | skSeed _ | skPrf _ => trivial
  | reply producer offset =>
      exact expr.byte_reply_precedes k past past.length well byteMem

end Shrincs.Security.ROM.FirstHidden
