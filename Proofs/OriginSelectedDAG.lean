import Proofs.OriginAdaptiveSegments

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Edges from each reply named by a constructor-selected input to the
    chronological call row that consumes it. -/
def selectedEdges : Nat → List (OriginExpr × Entry) → List (Nat × Nat)
  | _, [] => []
  | current, (expr,_)::rest =>
      expr.replySources.map (fun parent => (parent,current)) ++
        selectedEdges (current+1) rest

/-- The selected source graph is a DAG on the actual chronological trace.
    This is about causal row selection; it makes no secrecy claim. -/
theorem selected_edges_acyclic (k : StatefulSecretKey)
    (past : Trace) (rows : List (OriginExpr × Entry))
    (source : SelectedRows k past rows) :
    ∀ edge ∈ selectedEdges past.length rows, edge.1 < edge.2 := by
  induction rows generalizing past with
  | nil =>
      intro edge mem
      simp [selectedEdges] at mem
  | cons pair rest ih =>
      obtain ⟨expr,row⟩ := pair
      rcases source with ⟨well,_,_,tail⟩
      intro edge mem
      rcases List.mem_append.mp mem with head | later
      · obtain ⟨parent,member,eq⟩ := List.mem_map.mp head
        subst edge
        exact expr.reply_precedes well member
      · have h := ih (past ++ [row]) tail edge
          (by simpa [selectedEdges] using later)
        simpa using h

/-- Every selected edge endpoint lies in the combined prefix and segment. -/
theorem selected_edges_within (k : StatefulSecretKey)
    (past : Trace) (rows : List (OriginExpr × Entry))
    (source : SelectedRows k past rows) :
    ∀ edge ∈ selectedEdges past.length rows,
      edge.2 < past.length + rows.length := by
  induction rows generalizing past with
  | nil =>
      intro edge mem
      simp [selectedEdges] at mem
  | cons pair rest ih =>
      obtain ⟨expr,row⟩ := pair
      rcases source with ⟨_,_,_,tail⟩
      intro edge mem
      rcases List.mem_append.mp mem with head | later
      · obtain ⟨parent,member,eq⟩ := List.mem_map.mp head
        subst edge
        simp only [List.length_cons]
        omega
      · have h := ih (past ++ [row]) tail edge
          (by simpa [selectedEdges] using later)
        simp only [List.length_append,List.length_singleton] at h
        simp only [List.length_cons]
        omega

end Shrincs.Security.ROM.FirstHidden
