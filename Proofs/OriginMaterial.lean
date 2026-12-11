import Proofs.OriginTree

namespace Shrincs.Security.ROM.FirstHidden
open Shared

theorem OriginNode.valid_same_material {a b : StatefulSecretKey}
    (same : SameMaterial a b) (past : Trace) (node : OriginNode)
    (valid : node.Valid a past) : node.Valid b past := by
  rcases valid with ⟨well,exact,active⟩
  refine ⟨well,?_,?_⟩
  · rw [← node.source.eval_same_material same past]
    exact exact
  · change node.source.sourceFootprint b past ≠ []
    change node.source.sourceFootprint a past ≠ [] at active
    rw [← node.source.sourceFootprint_same_material same past]
    exact active

theorem OriginQuery.erase_same_material {a b : StatefulSecretKey}
    (same : SameMaterial a b) (past : Trace) (program : OriginQuery α) :
    program.erase a past = program.erase b past := by
  induction program generalizing past with
  | done _ => rfl
  | ask phase expr next ih =>
      have eval := expr.eval_same_material same past
      simp only [OriginQuery.erase,eval]
      exact congrArg (Query.ask phase (expr.eval b past))
        (funext fun d => ih d _)

theorem OriginQuery.sourceSound_same_material {a b : StatefulSecretKey}
    (same : SameMaterial a b) (past : Trace) (program : OriginQuery α)
    (sound : program.SourceSound a past) :
    program.SourceSound b past := by
  induction program generalizing past with
  | done _ => trivial
  | ask phase expr next ih =>
      rcases sound with ⟨well,active,tail⟩
      refine ⟨well,?_,?_⟩
      · change expr.sourceFootprint b past ≠ []
        change expr.sourceFootprint a past ≠ [] at active
        rw [← expr.sourceFootprint_same_material same past]
        exact active
      · intro d
        have eval := expr.eval_same_material same past
        rw [← eval]
        exact ih d _ (tail d)

end Shrincs.Security.ROM.FirstHidden
