import Proofs.SeedSwap
import Proofs.OriginLeafInput

namespace Shrincs.Security.ROM.FirstHidden
open Shared

theorem sfStepExpr_not_seed_bearing (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain step : Nat)
    (node : OriginNode) (valid : node.Valid k past) :
    ¬ IsSeedBearing ((sfStepFromOriginExpr p chain step node).eval k past) := by
  rw [(sf_step_from_origin_sound k past p chain step node valid).2.1]
  exact sfStep_not_seed_bearing k.publicKey.seed p _ _ _

theorem slStepExpr_not_seed_bearing (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (chain step : Nat)
    (node : OriginNode) (valid : node.Valid k past) :
    ¬ IsSeedBearing ((slStepFromOriginExpr site chain step node).eval k past) := by
  rw [(sl_step_from_origin_sound k past site chain step node valid).2.1]
  exact slStep_not_seed_bearing k.publicKey.seed site _ _ _

theorem sfLeafExpr_not_seed_bearing (k : StatefulSecretKey)
    (past : Trace) (p : Position) (tip : OriginNode)
    (rest : List OriginNode)
    (valid : AllValidOriginNodes k past (tip::rest)) :
    ¬ IsSeedBearing ((sfLeafFromOriginsExpr p (tip::rest)).eval k past) := by
  rw [(sf_leaf_from_origins_sound k past p tip rest valid).2.1]
  exact sfLeaf_not_seed_bearing k.publicKey.seed p _

theorem slLeafExpr_not_seed_bearing (k : StatefulSecretKey)
    (past : Trace) (p : Position) (keypair : Nat)
    (tip : OriginNode) (rest : List OriginNode)
    (valid : AllValidOriginNodes k past (tip::rest)) :
    ¬ IsSeedBearing
      ((slLeafFromOriginsExpr p keypair (tip::rest)).eval k past) := by
  rw [(sl_leaf_from_origins_sound k past p keypair tip rest valid).2.1]
  let site : Stateless.Site := ⟨p,keypair⟩
  exact slLeaf_not_seed_bearing k.publicKey.seed site _

theorem sfParentExpr_not_seed_bearing (k : StatefulSecretKey)
    (past : Trace) (p : Position) (left right : OriginNode)
    (hl : left.Valid k past) (hr : right.Valid k past) :
    ¬ IsSeedBearing ((sfParentFromOriginExpr p left right).eval k past) := by
  rw [(sf_parent_from_origin_sound k past p left right hl hr).2.1]
  exact sfParent_not_seed_bearing k.publicKey.seed p _

theorem slParentExpr_not_seed_bearing (k : StatefulSecretKey)
    (past : Trace) (p : Position) (height index : Nat)
    (left right : OriginNode)
    (hl : left.Valid k past) (hr : right.Valid k past) :
    ¬ IsSeedBearing
      ((slParentFromOriginExpr p height index left right).eval k past) := by
  rw [(sl_parent_from_origin_sound k past p height index left right hl hr).2.1]
  exact slParent_not_seed_bearing k.publicKey.seed p _ _ _

end Shrincs.Security.ROM.FirstHidden
