import Proofs.AllGameSignSegments

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Agreement only on the replies named by a source expression. The other
    oracle answers, including later answers, may differ. -/
def ReplyAgreement (left right : Trace) (expr : OriginExpr) : Prop :=
  ∀ i ∈ expr.replySources,
    (left[i]?).map Entry.output = (right[i]?).map Entry.output

theorem OriginExpr.eval_of_reply_agreement
    {a b : StatefulSecretKey} (same : SameMaterial a b)
    (left right : Trace) (expr : OriginExpr)
    (agree : ReplyAgreement left right expr) :
    expr.eval a left = expr.eval b right := by
  induction expr with
  | literal _ => rfl
  | skSeed => exact congrArg Subtype.val same.skSeed
  | skPrf => exact congrArg Subtype.val same.skPrf
  | publicSeed => exact congrArg Subtype.val same.publicSeed
  | reply i =>
    have h := agree i (by simp [OriginExpr.replySources])
    simpa [OriginExpr.eval] using
      congrArg (fun x : Option Digest => ((x.map Subtype.val).getD [])) h
  | append x y hx hy =>
    have ax : ReplyAgreement left right x := by
      intro i mem
      exact agree i (by simp [OriginExpr.replySources,mem])
    have ay : ReplyAgreement left right y := by
      intro i mem
      exact agree i (by simp [OriginExpr.replySources,mem])
    simp only [OriginExpr.eval,hx ax,hy ay]
  | xor mask x hx =>
    have ax : ReplyAgreement left right x := by
      intro i mem
      exact agree i (by simpa [OriginExpr.replySources] using mem)
    exact congrArg (List.map (· ^^^ mask)) (hx ax)
  | take count x hx =>
    have ax : ReplyAgreement left right x := by
      intro i mem
      exact agree i (by simpa [OriginExpr.replySources] using mem)
    exact congrArg (List.take count) (hx ax)

/-- Resampling a reply that the expression does not name cannot change its
    evaluated bytes, provided the other named replies are held fixed. -/
theorem OriginExpr.eval_ignores_unreferenced
    {a b : StatefulSecretKey} (same : SameMaterial a b)
    (left right : Trace) (expr : OriginExpr) (changed : Nat)
    (unreferenced : changed ∉ expr.replySources)
    (other : ∀ i ∈ expr.replySources, i ≠ changed →
      (left[i]?).map Entry.output = (right[i]?).map Entry.output) :
    expr.eval a left = expr.eval b right := by
  apply expr.eval_of_reply_agreement same left right
  intro i mem
  exact other i mem (by intro eq; subst i; exact unreferenced mem)

theorem OriginExpr.reply_agreement_of_prefix
    (tr suffix : Trace) (expr : OriginExpr)
    (well : expr.WellFormed tr tr.length) :
    ReplyAgreement tr (tr ++ suffix) expr := by
  intro i mem
  have hi : i < tr.length := expr.reply_precedes well mem
  rw [List.getElem?_eq_getElem hi]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp [List.getElem_append_left hi]

/-- A source expression is causally independent of trace entries added after
    the call at which its references were certified. -/
theorem OriginExpr.eval_append
    (k : StatefulSecretKey) (tr suffix : Trace) (expr : OriginExpr)
    (well : expr.WellFormed tr tr.length) :
    expr.eval k tr = expr.eval k (tr ++ suffix) := by
  exact expr.eval_of_reply_agreement
    ⟨rfl,rfl,rfl⟩ tr (tr ++ suffix) (expr.reply_agreement_of_prefix tr suffix well)

end Shrincs.Security.ROM.FirstHidden
