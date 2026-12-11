import Proofs.OriginStatelessNodeWalk

namespace Shrincs.Security.ROM.FirstHidden
open Shared

def AllValidOriginNodes (k : StatefulSecretKey) (past : Trace)
    (nodes : List OriginNode) : Prop :=
  ∀ node ∈ nodes, node.Valid k past

theorem allValid_append (k : StatefulSecretKey)
    (past extra : Trace) (nodes : List OriginNode)
    (valid : AllValidOriginNodes k past nodes) :
    AllValidOriginNodes k (past ++ extra) nodes := by
  intro node mem
  exact node.valid_append k past extra (valid node mem)

/-- This concatenation retains the actual expressions chosen for every tip. -/
def OriginExpr.concatNodes : List OriginNode → OriginExpr
  | [] => .literal []
  | node :: rest => .append node.source (concatNodes rest)

theorem OriginExpr.concatNodes_well (k : StatefulSecretKey)
    (past : Trace) (nodes : List OriginNode)
    (valid : AllValidOriginNodes k past nodes) :
    (OriginExpr.concatNodes nodes).WellFormed past past.length := by
  induction nodes with
  | nil => trivial
  | cons node rest ih =>
      exact ⟨(valid node List.mem_cons_self).1,
        ih (fun n mem => valid n (List.mem_cons_of_mem node mem))⟩

theorem OriginExpr.concatNodes_eval (k : StatefulSecretKey)
    (past : Trace) (nodes : List OriginNode)
    (valid : AllValidOriginNodes k past nodes) :
    (OriginExpr.concatNodes nodes).eval k past =
      nodes.flatMap (fun node => node.value.val) := by
  induction nodes with
  | nil => rfl
  | cons node rest ih =>
      simp only [OriginExpr.concatNodes,OriginExpr.eval,List.flatMap_cons]
      rw [(valid node List.mem_cons_self).2.1,
        ih (fun n mem => valid n (List.mem_cons_of_mem node mem))]

theorem OriginExpr.concatNodes_active (k : StatefulSecretKey)
    (past : Trace) (node : OriginNode) (rest : List OriginNode)
    (valid : node.Valid k past) :
    (OriginExpr.concatNodes (node::rest)).HasActiveSource k past := by
  exact OriginExpr.active_append_left k past _ _ valid.2.2

def sfLeafFromOriginsExpr (p : Position)
    (tips : List OriginNode) : OriginExpr :=
  .append (.append paddedPublicOrigin (.literal (addressBytes p .wotsPk)))
    (OriginExpr.concatNodes tips)

theorem sf_leaf_from_origins_sound (k : StatefulSecretKey)
    (past : Trace) (p : Position) (tip : OriginNode)
    (rest : List OriginNode)
    (valid : AllValidOriginNodes k past (tip::rest)) :
    (sfLeafFromOriginsExpr p (tip::rest)).WellFormed past past.length ∧
    (sfLeafFromOriginsExpr p (tip::rest)).eval k past =
      paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk ++
        (tip::rest).flatMap (fun node => node.value.val) ∧
    (sfLeafFromOriginsExpr p (tip::rest)).HasActiveSource k past := by
  refine ⟨?_,?_,?_⟩
  · exact ⟨by simp [paddedPublicOrigin,OriginExpr.WellFormed],
      OriginExpr.concatNodes_well k past (tip::rest) valid⟩
  · simp [sfLeafFromOriginsExpr,paddedPublicOrigin,OriginExpr.eval,
      paddedSeed,OriginExpr.concatNodes_eval k past (tip::rest) valid,
      List.append_assoc]
  · apply OriginExpr.active_append_right
    exact OriginExpr.concatNodes_active k past tip rest
      (valid tip List.mem_cons_self)

def slLeafFromOriginsExpr (p : Position) (keypair : Nat)
    (tips : List OriginNode) : OriginExpr :=
  .append (.append paddedPublicOrigin (.literal
    (statelessAddressBytes p (.wotsPk keypair.toUInt32))))
    (OriginExpr.concatNodes tips)

theorem sl_leaf_from_origins_sound (k : StatefulSecretKey)
    (past : Trace) (p : Position) (keypair : Nat)
    (tip : OriginNode) (rest : List OriginNode)
    (valid : AllValidOriginNodes k past (tip::rest)) :
    (slLeafFromOriginsExpr p keypair (tip::rest)).WellFormed past past.length ∧
    (slLeafFromOriginsExpr p keypair (tip::rest)).eval k past =
      paddedSeed k.publicKey.seed ++
        statelessAddressBytes p (.wotsPk keypair.toUInt32) ++
        (tip::rest).flatMap (fun node => node.value.val) ∧
    (slLeafFromOriginsExpr p keypair (tip::rest)).HasActiveSource k past := by
  refine ⟨?_,?_,?_⟩
  · exact ⟨by simp [paddedPublicOrigin,OriginExpr.WellFormed],
      OriginExpr.concatNodes_well k past (tip::rest) valid⟩
  · simp [slLeafFromOriginsExpr,paddedPublicOrigin,OriginExpr.eval,
      paddedSeed,OriginExpr.concatNodes_eval k past (tip::rest) valid,
      List.append_assoc]
  · apply OriginExpr.active_append_right
    exact OriginExpr.concatNodes_active k past tip rest
      (valid tip List.mem_cons_self)

def sfLeafFromOriginsQuery (r : Phase) (past : Trace)
    (p : Position) (tips : List OriginNode) : OriginQuery OriginNode :=
  .ask r (sfLeafFromOriginsExpr p tips)
    fun d => .done (OriginNode.fromReply past d)

theorem sf_leaf_from_origins_query_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (tip : OriginNode) (rest : List OriginNode)
    (valid : AllValidOriginNodes k past (tip::rest)) :
    (sfLeafFromOriginsQuery r past p (tip::rest)).SourceSound k past := by
  obtain ⟨well,_,active⟩ :=
    sf_leaf_from_origins_sound k past p tip rest valid
  exact ⟨well,active,fun _ => trivial⟩

theorem sf_leaf_from_origins_query_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (tip : OriginNode) (rest : List OriginNode)
    (valid : AllValidOriginNodes k past (tip::rest)) :
    ((sfLeafFromOriginsQuery r past p (tip::rest)).erase k past >>=
      fun result => pure result.value) =
      (truncate16 <$> query r
        (paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk ++
          (tip::rest).flatMap (fun node => node.value.val))) := by
  have bytes := (sf_leaf_from_origins_sound k past p tip rest valid).2.1
  change Query.ask r ((sfLeafFromOriginsExpr p (tip::rest)).eval k past)
      (fun d => .done (truncate16 d)) =
    Query.ask r
      (paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk ++
        (tip::rest).flatMap (fun node => node.value.val))
      (fun d => .done (truncate16 d))
  rw [bytes]

theorem sf_leaf_from_origins_query_valid (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (tips : List OriginNode) (H : Bytes → Digest) :
    let result := (sfLeafFromOriginsQuery r past p tips).eraseState k past |>.read H
    result.1.Valid k result.2 := by
  let input := (sfLeafFromOriginsExpr p tips).eval k past
  change (OriginNode.fromReply past (H input)).Valid k
    (past ++ [⟨r,input,H input⟩])
  exact OriginNode.fromReply_valid ..

def slLeafFromOriginsQuery (r : Phase) (past : Trace)
    (p : Position) (keypair : Nat) (tips : List OriginNode) :
    OriginQuery OriginNode :=
  .ask r (slLeafFromOriginsExpr p keypair tips)
    fun d => .done (OriginNode.fromReply past d)

theorem sl_leaf_from_origins_query_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (keypair : Nat) (tip : OriginNode) (rest : List OriginNode)
    (valid : AllValidOriginNodes k past (tip::rest)) :
    (slLeafFromOriginsQuery r past p keypair (tip::rest)).SourceSound k past := by
  obtain ⟨well,_,active⟩ :=
    sl_leaf_from_origins_sound k past p keypair tip rest valid
  exact ⟨well,active,fun _ => trivial⟩

theorem sl_leaf_from_origins_query_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (keypair : Nat) (tip : OriginNode) (rest : List OriginNode)
    (valid : AllValidOriginNodes k past (tip::rest)) :
    ((slLeafFromOriginsQuery r past p keypair (tip::rest)).erase k past >>=
      fun result => pure result.value) =
      (Oracle.tweak (query r) k.publicKey.seed p
        (.wotsPk keypair.toUInt32)
          ((tip::rest).flatMap (fun node => node.value.val))) := by
  have bytes :=
    (sl_leaf_from_origins_sound k past p keypair tip rest valid).2.1
  change Query.ask r
      ((slLeafFromOriginsExpr p keypair (tip::rest)).eval k past)
      (fun d => .done (truncate16 d)) =
    Query.ask r
      (paddedSeed k.publicKey.seed ++
        statelessAddressBytes p (.wotsPk keypair.toUInt32) ++
        (tip::rest).flatMap (fun node => node.value.val))
      (fun d => .done (truncate16 d))
  rw [bytes]

theorem sl_leaf_from_origins_query_valid (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (keypair : Nat) (tips : List OriginNode) (H : Bytes → Digest) :
    let result :=
      (slLeafFromOriginsQuery r past p keypair tips).eraseState k past |>.read H
    result.1.Valid k result.2 := by
  let input := (slLeafFromOriginsExpr p keypair tips).eval k past
  change (OriginNode.fromReply past (H input)).Valid k
    (past ++ [⟨r,input,H input⟩])
  exact OriginNode.fromReply_valid ..

end Shrincs.Security.ROM.FirstHidden
