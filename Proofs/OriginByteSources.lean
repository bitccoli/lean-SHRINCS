import Proofs.OriginSelectedDAG

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- The private source of one byte in a selected hash-input expression.
    Public seed bytes and literal address/framing bytes have no such label. -/
inductive ByteSource where
  | skSeed (offset : Nat)
  | skPrf (offset : Nat)
  | reply (row offset : Nat)
  deriving Repr, DecidableEq

/-- Each pair names an input-byte offset and the private byte contributing
    to that position. XOR keeps the source label; truncation drops unused bytes. -/
def OriginExpr.byteSources (k : StatefulSecretKey) (tr : Trace) :
    OriginExpr → List (Nat × ByteSource)
  | .literal _ | .publicSeed => []
  | .skSeed => (List.range k.skSeed.val.length).map
      (fun i => (i,.skSeed i))
  | .skPrf => (List.range k.skPrf.val.length).map
      (fun i => (i,.skPrf i))
  | .reply row =>
      (List.range (((tr[row]?).map (fun e => e.output.val.length)).getD 0)).map
        (fun i => (i,.reply row i))
  | .append left right =>
      left.byteSources k tr ++
        (right.byteSources k tr).map
          (fun pair => (pair.1 + (left.eval k tr).length,pair.2))
  | .xor _ value => value.byteSources k tr
  | .take count value =>
      (value.byteSources k tr).filter (fun pair => pair.1 < count)

private theorem map_filter_fst (xs : List (Nat × ByteSource)) (count : Nat) :
    (xs.filter (fun pair => pair.1 < count)).map Prod.fst =
      (xs.map Prod.fst).filter (· < count) := by
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
      cases pair with
      | mk position source =>
          cases h : decide (position < count) <;>
            simp [List.map_cons,h,ih]

/-- The existing active-source check is exactly the positions of the labelled
    bytes. It cannot be satisfied by a source truncated out of the input. -/
theorem OriginExpr.byteSources_positions (k : StatefulSecretKey)
    (tr : Trace) (expr : OriginExpr) :
    (expr.byteSources k tr).map Prod.fst =
      expr.sourceFootprint k tr := by
  induction expr with
  | literal _ | publicSeed => rfl
  | skSeed | skPrf | reply _ =>
      simp only [byteSources,sourceFootprint,List.map_map]
      simp [Function.comp_def]
  | append left right ihLeft ihRight =>
      simp only [byteSources,sourceFootprint,List.map_append,List.map_map]
      rw [ihLeft,← ihRight]
      simp only [List.map_map]
      rfl
  | xor _ value ih => exact ih
  | take count value ih =>
      simp only [byteSources,sourceFootprint]
      rw [map_filter_fst,ih]

theorem OriginExpr.active_iff_byte_source (k : StatefulSecretKey)
    (tr : Trace) (expr : OriginExpr) :
    expr.HasActiveSource k tr ↔
      ∃ position source, (position,source) ∈ expr.byteSources k tr := by
  rw [OriginExpr.HasActiveSource,← expr.byteSources_positions k tr]
  cases h : expr.byteSources k tr with
  | nil => simp
  | cons pair rest =>
      cases pair with
      | mk position source =>
          constructor
          · intro _
            exact ⟨position,source,by simp⟩
          · intro _
            simp

theorem OriginExpr.byte_source_position_lt (k : StatefulSecretKey)
    (tr : Trace) (expr : OriginExpr)
    {position source} (member : (position,source) ∈ expr.byteSources k tr) :
    position < (expr.eval k tr).length := by
  induction expr generalizing position source with
  | literal _ | publicSeed => simp [byteSources] at member
  | skSeed | skPrf =>
      simp only [byteSources,List.mem_map] at member
      obtain ⟨i,hi,eq⟩ := member
      cases eq
      simpa [OriginExpr.eval] using List.mem_range.mp hi
  | reply row =>
      simp only [byteSources,List.mem_map] at member
      obtain ⟨i,hi,eq⟩ := member
      cases eq
      simp only [OriginExpr.eval]
      cases h : tr[row]? with
      | none => simp [h] at hi
      | some entry =>
          simpa [h] using List.mem_range.mp hi
  | append left right ihLeft ihRight =>
      rcases List.mem_append.mp member with h | h
      · have bound := ihLeft h
        simp only [OriginExpr.eval,List.length_append]
        omega
      · obtain ⟨pair,hp,eq⟩ := List.mem_map.mp h
        cases pair with
        | mk p s =>
            cases eq
            have bound := ihRight hp
            simp only [OriginExpr.eval,List.length_append]
            omega
  | xor mask value ih =>
      simpa [OriginExpr.eval,byteSources] using ih member
  | take count value ih =>
      have h := List.mem_filter.mp member
      have bound := ih h.1
      have short : position < count := by simpa using h.2
      simp only [OriginExpr.eval,List.length_take]
      omega

/-- A byte labelled with an oracle reply really comes from a syntactic reply
    reference, rather than an equal-valued literal or a private seed byte. -/
theorem OriginExpr.reply_of_byte_source (k : StatefulSecretKey)
    (tr : Trace) (expr : OriginExpr)
    {position row offset}
    (member : (position,ByteSource.reply row offset) ∈
      expr.byteSources k tr) :
    row ∈ expr.replySources := by
  induction expr generalizing position row offset with
  | literal _ | publicSeed =>
      simp [OriginExpr.byteSources] at member
  | skSeed | skPrf =>
      obtain ⟨i,_,eq⟩ := List.mem_map.mp member
      cases eq
  | reply i =>
      obtain ⟨j,_,eq⟩ := List.mem_map.mp member
      cases eq
      simp [OriginExpr.replySources]
  | append left right ihLeft ihRight =>
      rcases List.mem_append.mp member with h | h
      · exact List.mem_append_left _ (ihLeft h)
      · obtain ⟨pair,hp,eq⟩ := List.mem_map.mp h
        cases pair with
        | mk p source =>
            cases eq
            exact List.mem_append_right _ (ihRight hp)
  | xor mask value ih =>
      exact ih member
  | take count value ih =>
      exact ih (List.mem_filter.mp member).1

theorem OriginExpr.byte_reply_precedes (k : StatefulSecretKey)
    (tr : Trace) (expr : OriginExpr) (before : Nat)
    (well : expr.WellFormed tr before)
    {position row offset}
    (member : (position,ByteSource.reply row offset) ∈
      expr.byteSources k tr) : row < before :=
  expr.reply_precedes well (expr.reply_of_byte_source k tr member)

theorem OriginExpr.reply_byte_exists (k : StatefulSecretKey)
    (tr : Trace) (expr : OriginExpr)
    {position row offset}
    (member : (position,ByteSource.reply row offset) ∈
      expr.byteSources k tr) :
    ∃ producer, tr[row]? = some producer ∧ offset < producer.output.val.length := by
  induction expr generalizing position row offset with
  | literal _ | publicSeed =>
      simp [OriginExpr.byteSources] at member
  | skSeed | skPrf =>
      obtain ⟨i,_,eq⟩ := List.mem_map.mp member
      cases eq
  | reply i =>
      obtain ⟨j,range,eq⟩ := List.mem_map.mp member
      cases eq
      cases h : tr[i]? with
      | none => simp [h] at range
      | some producer =>
          exact ⟨producer,rfl,by
            simpa [h] using List.mem_range.mp range⟩
  | append left right ihLeft ihRight =>
      rcases List.mem_append.mp member with h | h
      · exact ihLeft h
      · obtain ⟨pair,hp,eq⟩ := List.mem_map.mp h
        cases pair with
        | mk p source =>
            cases eq
            exact ihRight hp
  | xor mask value ih =>
      exact ih member
  | take count value ih =>
      exact ih (List.mem_filter.mp member).1

/-- A chain node or Merkle operand made from a truncated reply depends only
    on the first sixteen bytes, not on the other half of the SHA-256 digest. -/
theorem OriginExpr.take16_reply_byte_offset (k : StatefulSecretKey)
    (tr : Trace) (row : Nat)
    {position source}
    (member : (position,source) ∈
      (OriginExpr.take 16 (.reply row)).byteSources k tr) :
    ∃ offset, offset < 16 ∧ source = .reply row offset := by
  have retained := List.mem_filter.mp member
  obtain ⟨offset,_,eq⟩ := List.mem_map.mp retained.1
  cases eq
  exact ⟨position,by simpa using retained.2,rfl⟩

/-- At a constructor-selected row, the active source occupies an actual byte
    of the input sent to the pinned oracle call. -/
theorem SelectedRows.head_byte_source (k : StatefulSecretKey)
    (past : Trace) (expr : OriginExpr) (row : Entry)
    (tail : List (OriginExpr × Entry))
    (selected : SelectedRows k past ((expr,row)::tail)) :
    ∃ position source,
      (position,source) ∈ expr.byteSources k past ∧
        position < row.input.length := by
  obtain ⟨_,active,exact,_⟩ := selected
  obtain ⟨position,source,mem⟩ :=
    (expr.active_iff_byte_source k past).mp active
  exact ⟨position,source,mem,by
    rw [exact]
    exact expr.byte_source_position_lt k past mem⟩

end Shrincs.Security.ROM.FirstHidden
