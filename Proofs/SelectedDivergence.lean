import Proofs.OriginTransport
import Proofs.OriginSelectedTrace

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- When two constructor-selected call sites have the same source expression,
    a raw-input difference after one reply changes must name that reply.
    This is the local causal step for classifying keygen cache divergences. -/
theorem selected_input_divergence_names_patch
    {leftKey rightKey : StatefulSecretKey} (same : SameMaterial leftKey rightKey)
    {leftPast rightPast : Trace} {expr : OriginExpr}
    {leftRow rightRow : Entry} {leftTail rightTail : List (OriginExpr × Entry)}
    (leftSelected : SelectedRows leftKey leftPast ((expr,leftRow)::leftTail))
    (rightSelected : SelectedRows rightKey rightPast ((expr,rightRow)::rightTail))
    (patch : Nat)
    (other : ∀ i ∈ expr.replySources, i ≠ patch →
      (leftPast[i]?).map Entry.output = (rightPast[i]?).map Entry.output)
    (different : leftRow.input ≠ rightRow.input) :
    patch ∈ expr.replySources := by
  by_cases present : patch ∈ expr.replySources
  · exact present
  exfalso
  have sameInput := expr.eval_ignores_unreferenced same leftPast rightPast
    patch present other
  exact different (leftSelected.2.2.1.trans (sameInput.trans rightSelected.2.2.1.symm))

/-- On two aligned constructor-selected traces whose output tapes differ at
    only `patch`, every changed raw input names that patch as a causal reply
    source. This theorem is generic; applying it to keygen additionally needs
    a proof that corresponding constructor-selected expressions align. -/
theorem selected_rows_divergence_names_patch
    {leftKey rightKey : StatefulSecretKey} (same : SameMaterial leftKey rightKey)
    (patch : Nat)
    {leftPast rightPast : Trace}
    {leftRows rightRows : List (OriginExpr × Entry)}
    (leftSelected : SelectedRows leftKey leftPast leftRows)
    (rightSelected : SelectedRows rightKey rightPast rightRows)
    (sameExprs : leftRows.map Prod.fst = rightRows.map Prod.fst)
    (samePastLen : leftPast.length = rightPast.length)
    (outputs : ∀ i, i ≠ patch →
      ((leftPast ++ leftRows.map Prod.snd)[i]?).map Entry.output =
        ((rightPast ++ rightRows.map Prod.snd)[i]?).map Entry.output) :
    ∀ (j : Nat) (expr : OriginExpr) (leftRow rightRow : Entry),
      leftRows[j]? = some (expr,leftRow) →
      rightRows[j]? = some (expr,rightRow) →
      leftRow.input ≠ rightRow.input →
      patch ∈ expr.replySources := by
  induction leftRows generalizing leftPast rightPast rightRows with
  | nil =>
      intro j expr leftRow rightRow head _ _
      cases head
  | cons leftHead leftTail ih =>
      cases rightRows with
      | nil => simp at sameExprs
      | cons rightHead rightTail =>
          obtain ⟨leftExpr,leftRow⟩ := leftHead
          obtain ⟨rightExpr,rightRow⟩ := rightHead
          simp only [List.map_cons,List.cons.injEq] at sameExprs
          obtain ⟨exprEq,tailExprs⟩ := sameExprs
          subst rightExpr
          rcases leftSelected with ⟨leftWell,leftActive,leftInput,leftRest⟩
          rcases rightSelected with ⟨rightWell,rightActive,rightInput,rightRest⟩
          intro j expr x y leftAt rightAt different
          cases j with
          | zero =>
              simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at leftAt rightAt
              obtain ⟨rfl,rfl⟩ := leftAt
              obtain ⟨_,rfl⟩ := rightAt
              have sourceAgree : ∀ i ∈ leftExpr.replySources, i ≠ patch →
                  (leftPast[i]?).map Entry.output = (rightPast[i]?).map Entry.output := by
                intro i source away
                have li := leftExpr.reply_precedes leftWell source
                have ri : i < rightPast.length := by omega
                have h := outputs i away
                rw [List.getElem?_append_left li,
                    List.getElem?_append_left ri] at h
                exact h
              exact selected_input_divergence_names_patch same
                ⟨leftWell,leftActive,leftInput,leftRest⟩
                ⟨rightWell,rightActive,rightInput,rightRest⟩
                patch sourceAgree different
          | succ j =>
              simp only [List.getElem?_cons_succ] at leftAt rightAt
              have nextOutputs : ∀ i, i ≠ patch →
                  (((leftPast ++ [leftRow]) ++ leftTail.map Prod.snd)[i]?).map Entry.output =
                    (((rightPast ++ [rightRow]) ++ rightTail.map Prod.snd)[i]?).map Entry.output := by
                intro i away
                simpa only [List.map_cons,List.append_assoc,List.singleton_append]
                  using outputs i away
              exact ih leftRest rightRest tailExprs
                (by simp [samePastLen]) nextOutputs j expr x y leftAt rightAt different

end Shrincs.Security.ROM.FirstHidden
