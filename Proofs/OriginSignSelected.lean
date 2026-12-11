import Proofs.OriginSignDispatch

namespace Shrincs.Security.ROM.FirstHidden
open Shared

theorem selectedRows_same_material {a b : StatefulSecretKey}
    (same : SameMaterial a b) (past : Trace)
    (rows : List (OriginExpr × Entry))
    (source : SelectedRows a past rows) : SelectedRows b past rows := by
  induction rows generalizing past with
  | nil => trivial
  | cons pair rest ih =>
      obtain ⟨expr,row⟩ := pair
      rcases source with ⟨well,active,exact,tail⟩
      refine ⟨well,?_,?_,ih (past ++ [row]) tail⟩
      · change expr.sourceFootprint b past ≠ []
        change expr.sourceFootprint a past ≠ [] at active
        rw [← expr.sourceFootprint_same_material same past]
        exact active
      · rw [← expr.eval_same_material same past]
        exact exact

theorem sign_dispatch_selected_at (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (msg ctx : Bytes)
    (counter : Option UInt64) (rand : Option Node)
    (H : Bytes → Digest) :
    let program := signOriginQuery r k past msg ctx counter rand
    SelectedRows k past (program.selectedAudit k past H).2 ∧
      ((program.selectedAudit k past H).1,
        (program.selectedAudit k past H).2.map Prod.snd) =
          (Oracle.sign (query r) msg ctx k counter rand).audit H := by
  let program := signOriginQuery r k past msg ctx counter rand
  refine ⟨program.selectedAudit_sound k past H
    (sign_origin_sound r k past msg ctx counter rand),?_⟩
  rw [program.selectedAudit_erases k past H]
  exact congrArg (fun q : Query (Except Error Bytes) => q.audit H)
    (sign_origin_erases r k past msg ctx counter rand)

/-- The stateless signer annotations coincide with the actual pinned trace. -/
theorem pinned_stateless_sign_selected (r : Phase)
    (k : StatefulSecretKey) (framed : Bytes) (rand : Option Node)
    (H : Bytes → Digest) :
    let program := slSignOriginQuery r k [] framed rand
    SelectedRows k [] (program.selectedAudit k [] H).2 ∧
      ((program.selectedAudit k [] H).1,
        (program.selectedAudit k [] H).2.map Prod.snd) =
          (Oracle.slSign (query r) k framed rand).audit H := by
  let program := slSignOriginQuery r k [] framed rand
  refine ⟨program.selectedAudit_sound k [] H
    (sl_sign_origin_sound r k [] framed rand),?_⟩
  rw [program.selectedAudit_erases k [] H]
  exact congrArg (fun q : Query Bytes => q.audit H)
    (sl_sign_origin_erases r k [] framed rand)

/-- The combined sign command has the same source-selected actual trace. -/
theorem pinned_sign_dispatch_selected (r : Phase)
    (k : StatefulSecretKey) (msg ctx : Bytes) (counter : Option UInt64)
    (rand : Option Node) (H : Bytes → Digest) :
    let program := signOriginQuery r k [] msg ctx counter rand
    SelectedRows k [] (program.selectedAudit k [] H).2 ∧
      ((program.selectedAudit k [] H).1,
        (program.selectedAudit k [] H).2.map Prod.snd) =
          (Oracle.sign (query r) msg ctx k counter rand).audit H := by
  let program := signOriginQuery r k [] msg ctx counter rand
  refine ⟨program.selectedAudit_sound k [] H
    (sign_origin_sound r k [] msg ctx counter rand),?_⟩
  rw [program.selectedAudit_erases k [] H]
  exact congrArg (fun q : Query (Except Error Bytes) => q.audit H)
    (sign_origin_erases r k [] msg ctx counter rand)

end Shrincs.Security.ROM.FirstHidden
