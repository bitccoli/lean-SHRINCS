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

theorem OriginExpr.active_append_left (k : StatefulSecretKey)
    (tr : Trace) (left right : OriginExpr)
    (active : left.HasActiveSource k tr) :
    (OriginExpr.append left right).HasActiveSource k tr := by
  intro empty
  have erased := (List.append_eq_nil_iff.mp empty).1
  exact active erased

theorem OriginExpr.active_append_right (k : StatefulSecretKey)
    (tr : Trace) (left right : OriginExpr)
    (active : right.HasActiveSource k tr) :
    (OriginExpr.append left right).HasActiveSource k tr := by
  intro empty
  have erased := (List.append_eq_nil_iff.mp empty).2
  exact active (List.map_eq_nil_iff.mp erased)

theorem OriginExpr.active_xor (k : StatefulSecretKey)
    (tr : Trace) (mask : UInt8) (value : OriginExpr)
    (active : value.HasActiveSource k tr) :
    (OriginExpr.xor mask value).HasActiveSource k tr := active

theorem OriginExpr.active_take16_reply (k : StatefulSecretKey)
    (tr : Trace) (i : Nat) (hi : i < tr.length) :
    (OriginExpr.take 16 (.reply i)).HasActiveSource k tr := by
  have digestLen : (((tr[i]?).map (fun e => e.output.val.length)).getD 0) = 32 := by
    simp [List.getElem?_eq_getElem hi,tr[i].output.property]
  change (List.range (((tr[i]?).map (fun e => e.output.val.length)).getD 0)).filter
    (· < 16) ≠ []
  rw [digestLen]
  decide

theorem OriginExpr.active_reply (k : StatefulSecretKey)
    (tr : Trace) (i : Nat) (hi : i < tr.length) :
    (OriginExpr.reply i).HasActiveSource k tr := by
  have digestLen : (((tr[i]?).map (fun e => e.output.val.length)).getD 0) = 32 := by
    simp [List.getElem?_eq_getElem hi,tr[i].output.property]
  change List.range (((tr[i]?).map (fun e => e.output.val.length)).getD 0) ≠ []
  rw [digestLen]
  decide

theorem hmac_inner_active (k : StatefulSecretKey)
    (tr : Trace) (payload : Bytes) :
    (hmacInnerOrigin payload).HasActiveSource k tr := by
  apply OriginExpr.active_append_left
  apply OriginExpr.active_xor
  exact OriginExpr.active_append_left k tr _ _ (sk_prf_has_footprint k tr)

theorem hmac_outer_active (k : StatefulSecretKey)
    (tr : Trace) (i : Nat) :
    (hmacOuterOrigin i).HasActiveSource k tr := by
  apply OriginExpr.active_append_left
  apply OriginExpr.active_xor
  exact OriginExpr.active_append_left k tr _ _ (sk_prf_has_footprint k tr)

theorem sf_secret_active (k : StatefulSecretKey)
    (tr : Trace) (p : Position) (c : Nat) :
    (sfSecretOrigin k p c).HasActiveSource k tr := by
  apply OriginExpr.active_append_right
  exact sk_seed_has_footprint k tr

theorem sl_secret_active (k : StatefulSecretKey)
    (tr : Trace) (s : Stateless.Site) (c : Nat) :
    (slSecretOrigin s c).HasActiveSource k tr := by
  apply OriginExpr.active_append_right
  exact sk_seed_has_footprint k tr

theorem sf_chain_active (k : StatefulSecretKey)
    (tr : Trace) (p : Position) (chain step : UInt32)
    (previous : Nat) (hi : previous < tr.length) :
    (sfChainOrigin p chain step previous).HasActiveSource k tr := by
  apply OriginExpr.active_append_right
  exact OriginExpr.active_take16_reply k tr previous hi

theorem sl_chain_active (k : StatefulSecretKey)
    (tr : Trace) (s : Stateless.Site) (chain step previous : Nat)
    (hi : previous < tr.length) :
    (slChainOrigin s chain step previous).HasActiveSource k tr := by
  apply OriginExpr.active_append_right
  exact OriginExpr.active_take16_reply k tr previous hi

theorem sf_parent_active (k : StatefulSecretKey)
    (tr : Trace) (p : Position) (left right : Nat)
    (hl : left < tr.length) :
    (sfParentOrigin p left right).HasActiveSource k tr := by
  apply OriginExpr.active_append_right
  apply OriginExpr.active_append_left
  exact OriginExpr.active_take16_reply k tr left hl

theorem sl_parent_active (k : StatefulSecretKey)
    (tr : Trace) (p : Position) (height index left right : Nat)
    (hl : left < tr.length) :
    (slParentOrigin p height index left right).HasActiveSource k tr := by
  apply OriginExpr.active_append_right
  apply OriginExpr.active_append_left
  exact OriginExpr.active_take16_reply k tr left hl

end Shrincs.Security.ROM.FirstHidden
