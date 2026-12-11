import Proofs.GameSignSegments

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

theorem trace_sourced_at (k : StatefulSecretKey) :
    ∀ past tr, TraceSourced k past tr →
      ∀ i, (hi : i < tr.length) →
        SupportedInput k (past ++ tr.take i) tr[i].input
  | past, [], _, i, hi => by simp at hi
  | past, entry::tail, source, i, hi => by
      cases i with
      | zero =>
        simpa using source.1
      | succ i =>
        have ih := trace_sourced_at k (past ++ [entry]) tail source.2 i (by simpa using hi)
        simpa [List.take_succ_cons,List.append_assoc] using ih

/-- The candidate is evaluated against exactly the entries preceding this row.
    Its existence still does not distinguish a causal edge from coincident bytes. -/
def RowSourceCandidate (k : StatefulSecretKey) (node : ProvenanceRow) : Prop :=
  node.cacheReplay = true ∨
    ∃ expr : OriginExpr,
      expr.WellFormed node.before node.index ∧
      expr.eval k node.before = node.entry.input ∧
      (expr.secretSource = true ∨ expr.replySources ≠ [])

theorem row_source_candidate {k : StatefulSecretKey}
    {pk : StatefulPublicKey} {events : Schedule} {seeds : List Node}
    {tr : Trace} {i : Nat} {node : ProvenanceRow}
    (source : TraceSourced k [] tr)
    (rowEq : row pk events seeds tr i = some node) :
    RowSourceCandidate k node := by
  have entryEq := row_entry rowEq
  have facts := row_facts rowEq
  have hi : i < tr.length := by
    by_cases h : i < tr.length
    · exact h
    · have none : tr[i]? = none := List.getElem?_eq_none (by omega)
      rw [none] at entryEq
      contradiction
  have hLocal := trace_sourced_at k [] tr source i hi
  have hAt : tr[i] = node.entry := by
    have get : tr[i]? = some tr[i] := List.getElem?_eq_getElem hi
    rw [get] at entryEq
    exact Option.some.inj entryEq
  rw [hAt] at hLocal
  rcases hLocal with replay | ⟨expr,well,bytes,origin⟩
  · left
    obtain ⟨entry,mem,same⟩ := replay
    have cached : (tr.take i).any (fun old => old.input == node.entry.input) = true :=
      List.any_eq_true.mpr ⟨entry,mem,by simp [same]⟩
    simpa [RowSourceCandidate,facts.2.1,row_replay rowEq] using cached
  · right
    refine ⟨expr,?_,?_,origin⟩
    · simpa [facts.1,facts.2.1,List.length_take,
        Nat.min_eq_left (Nat.le_of_lt hi)] using well
    · simpa [facts.2.1] using bytes

theorem actual_graph_rows_sourced {k : StatefulSecretKey}
    {events : Schedule} {seeds : List Node} {tr : Trace}
    (source : TraceSourced k [] tr) :
    ∀ node ∈ actualGraph k.publicKey events seeds tr,
      RowSourceCandidate k node := by
  intro node mem
  obtain ⟨i,_,rowEq⟩ := List.mem_filterMap.mp mem
  exact row_source_candidate source rowEq

theorem sampled_keygen_graph_rows_sourced
    {sk prf seed : Node} {layout : Layout} {r : Phase}
    {ds : List Digest} {k : StatefulSecretKey}
    {tr : Trace} {last : Table}
    (run : (Oracle.generateKey (query r) sk prf seed layout).sample ⟨[],ds⟩ =
      some (k,tr,last)) (events : Schedule) (seeds : List Node) :
    ∀ node ∈ actualGraph k.publicKey events seeds tr,
      RowSourceCandidate k node :=
  actual_graph_rows_sourced (sampled_pinned_keygen_sourced run)

theorem segment_take (pre segment suffix : Trace) (j : Nat)
    (hj : j ≤ segment.length) :
    (pre ++ segment ++ suffix).take (pre.length+j) =
      pre ++ segment.take j := by
  simp [List.take_append, hj, List.append_assoc]
  exact List.take_of_length_le (by omega)

theorem segment_get {pre segment suffix : Trace} {j : Nat}
    (hj : j < segment.length) :
    (pre ++ segment ++ suffix)[pre.length+j]'(by simp; omega) = segment[j] := by
  simp [List.getElem_append_right,List.getElem_append_left hj]

theorem sourced_segment_at (k : StatefulSecretKey)
    (pre segment suffix : Trace) (source : TraceSourced k pre segment)
    (j : Nat) (hj : j < segment.length) :
    SupportedInput k
      ((pre ++ segment ++ suffix).take (pre.length+j))
      ((pre ++ segment ++ suffix)[pre.length+j]'(by simp; omega)).input := by
  have hLocal := trace_sourced_at k pre segment source j hj
  rw [segment_take pre segment suffix j (by omega)]
  rw [segment_get hj]
  exact hLocal

theorem row_source_of_local {k : StatefulSecretKey}
    {pk : StatefulPublicKey} {events : Schedule} {seeds : List Node}
    {tr : Trace} {i : Nat} {node : ProvenanceRow}
    (hi : i < tr.length)
    (rowEq : row pk events seeds tr i = some node)
    (hLocal : SupportedInput k (tr.take i) node.entry.input) :
    RowSourceCandidate k node := by
  have facts := row_facts rowEq
  rcases hLocal with replay | ⟨expr,well,bytes,origin⟩
  · left
    obtain ⟨entry,mem,same⟩ := replay
    have cached : (tr.take i).any (fun old => old.input == node.entry.input) = true :=
      List.any_eq_true.mpr ⟨entry,mem,by simp [same]⟩
    simpa [RowSourceCandidate,facts.2.1,row_replay rowEq] using cached
  · right
    refine ⟨expr,?_,?_,origin⟩
    · simpa [facts.1,facts.2.1,List.length_take,
        Nat.min_eq_left (Nat.le_of_lt hi)] using well
    · simpa [facts.2.1] using bytes

theorem segment_row_source_candidate {k : StatefulSecretKey}
    {pk : StatefulPublicKey} {events : Schedule} {seeds : List Node}
    {pre segment suffix : Trace} {j : Nat} {node : ProvenanceRow}
    (source : TraceSourced k pre segment)
    (hj : j < segment.length)
    (rowEq : row pk events seeds (pre ++ segment ++ suffix)
      (pre.length+j) = some node) :
    RowSourceCandidate k node := by
  have hi : pre.length+j < (pre ++ segment ++ suffix).length := by
    simp [List.length_append]
    omega
  have entryEq := row_entry rowEq
  have hAt : (pre ++ segment ++ suffix)[pre.length+j]'hi = node.entry := by
    have get : (pre ++ segment ++ suffix)[pre.length+j]? =
        some ((pre ++ segment ++ suffix)[pre.length+j]'hi) :=
      List.getElem?_eq_getElem hi
    rw [get] at entryEq
    exact Option.some.inj entryEq
  have hLocal := sourced_segment_at k pre segment suffix source j hj
  have hLocal' : SupportedInput k
      ((pre ++ segment ++ suffix).take (pre.length+j)) node.entry.input := by
    rw [hAt] at hLocal
    exact hLocal
  exact row_source_of_local hi rowEq hLocal'

end Shrincs.Security.ROM.FirstHidden
