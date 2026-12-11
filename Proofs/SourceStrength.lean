import Proofs.OraclePatching

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Positions in an evaluated expression occupied by bytes from a private
    seed or an earlier hash reply. Truncation removes positions beyond its
    length; appending shifts positions in the right operand. -/
def OriginExpr.sourceFootprint (k : StatefulSecretKey) (tr : Trace) :
    OriginExpr → List Nat
  | .literal _ | .publicSeed => []
  | .skSeed => List.range k.skSeed.val.length
  | .skPrf => List.range k.skPrf.val.length
  | .reply i => List.range (((tr[i]?).map (fun e => e.output.val.length)).getD 0)
  | .append left right =>
      left.sourceFootprint k tr ++
        (right.sourceFootprint k tr).map (· + (left.eval k tr).length)
  | .xor _ value => value.sourceFootprint k tr
  | .take count value => (value.sourceFootprint k tr).filter (· < count)

def OriginExpr.HasActiveSource (k : StatefulSecretKey) (tr : Trace)
    (expr : OriginExpr) : Prop := expr.sourceFootprint k tr ≠ []

/-- The old source predicate admits any byte string: a secret seed can be
    mentioned syntactically and then truncated away. It cannot by itself
    justify a prediction or first-hidden-query bound. -/
theorem supported_input_vacuous (k : StatefulSecretKey)
    (past : Trace) (input : Bytes) : SupportedInput k past input := by
  right
  refine ⟨.append (.literal input) (.take 0 .skSeed),?_,?_,?_⟩
  · simp [OriginExpr.WellFormed]
  · simp [OriginExpr.eval]
  · left
    rfl

theorem erased_seed_has_no_footprint (k : StatefulSecretKey)
    (tr : Trace) (input : Bytes) :
    ¬ OriginExpr.HasActiveSource k tr
      (.append (.literal input) (.take 0 .skSeed)) := by
  simp [OriginExpr.HasActiveSource,OriginExpr.sourceFootprint]

theorem sk_seed_has_footprint (k : StatefulSecretKey) (tr : Trace) :
    OriginExpr.HasActiveSource k tr .skSeed := by
  change List.range k.skSeed.val.length ≠ []
  rw [k.skSeed.property]
  decide

theorem sk_prf_has_footprint (k : StatefulSecretKey) (tr : Trace) :
    OriginExpr.HasActiveSource k tr .skPrf := by
  change List.range k.skPrf.val.length ≠ []
  rw [k.skPrf.property]
  decide

end Shrincs.Security.ROM.FirstHidden
