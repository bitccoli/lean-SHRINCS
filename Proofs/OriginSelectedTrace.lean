import Proofs.OriginKeygen

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- The origin expression accompanies the actual row produced by its call
    constructor, before that row's oracle response is inspected. -/
def OriginQuery.selectedAudit (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) : OriginQuery α → α × List (OriginExpr × Entry)
  | .done value => (value,[])
  | .ask phase expr next =>
      let input := expr.eval k past
      let output := H input
      let row : Entry := ⟨phase,input,output⟩
      let tail := (next output).selectedAudit k (past ++ [row]) H
      (tail.1,(expr,row)::tail.2)

/-- A selected trace is replayable from its initial prefix. In each row the
    source is well formed and active before that row is appended. -/
def SelectedRows (k : StatefulSecretKey) : Trace →
    List (OriginExpr × Entry) → Prop
  | _, [] => True
  | past, (expr,row)::tail =>
      expr.WellFormed past past.length ∧
      expr.HasActiveSource k past ∧
      row.input = expr.eval k past ∧
      SelectedRows k (past ++ [row]) tail

theorem OriginQuery.selectedAudit_sound (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (program : OriginQuery α)
    (sound : program.SourceSound k past) :
    SelectedRows k past (program.selectedAudit k past H).2 := by
  induction program generalizing past with
  | done _ => trivial
  | ask phase expr next ih =>
      rcases sound with ⟨well,active,tail⟩
      exact ⟨well,active,rfl,ih (H (expr.eval k past)) _ (tail _)⟩

theorem OriginQuery.selectedAudit_erases (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (program : OriginQuery α) :
    ((program.selectedAudit k past H).1,
      (program.selectedAudit k past H).2.map Prod.snd) =
        (program.erase k past).audit H := by
  induction program generalizing past with
  | done _ => rfl
  | ask phase expr next ih =>
      let row : Entry := ⟨phase,expr.eval k past,H (expr.eval k past)⟩
      simpa only [OriginQuery.selectedAudit,OriginQuery.erase,
        Query.audit,List.map_cons] using
        congrArg (fun result : α × Trace => (result.1,row::result.2))
          (ih (H (expr.eval k past)) (past ++ [row]))

theorem pinned_keygen_selected (r : Phase) (sk prf seed : Node)
    (layout : Layout) (H : Bytes → Digest) :
    let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
    let program := keygenAtHeightOriginQuery Params.xmssHeight r sk prf seed layout
    SelectedRows frame [] (program.selectedAudit frame [] H).2 ∧
      ((program.selectedAudit frame [] H).1,
        (program.selectedAudit frame [] H).2.map Prod.snd) =
          (Oracle.generateKey (query r) sk prf seed layout).audit H := by
  let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
  let program := keygenAtHeightOriginQuery Params.xmssHeight r sk prf seed layout
  refine ⟨program.selectedAudit_sound frame [] H
    (keygenAtHeight_origin_sound Params.xmssHeight r sk prf seed layout),?_⟩
  rw [program.selectedAudit_erases frame [] H]
  exact congrArg (fun q : Query StatefulSecretKey => q.audit H)
    (pinned_keygen_origin_erases r sk prf seed layout)

end Shrincs.Security.ROM.FirstHidden
