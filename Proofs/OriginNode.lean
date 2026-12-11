import Proofs.OriginChains

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- A value together with the source expression selected by the constructor
    that produced it. Validity is checked at the current trace prefix. -/
structure OriginNode where
  value : Node
  source : OriginExpr

def OriginNode.Valid (k : StatefulSecretKey) (past : Trace)
    (node : OriginNode) : Prop :=
  node.source.WellFormed past past.length ∧
    node.source.eval k past = node.value.val ∧
    node.source.HasActiveSource k past

theorem OriginExpr.wellFormed_append (expr : OriginExpr)
    (past extra : Trace) (well : expr.WellFormed past past.length) :
    expr.WellFormed (past ++ extra) (past ++ extra).length := by
  induction expr with
  | literal _ | skSeed | skPrf | publicSeed => trivial
  | reply i =>
      obtain ⟨early,within⟩ := well
      exact ⟨by simp; omega,by simp; omega⟩
  | append left right ihL ihR =>
      exact ⟨ihL well.1,ihR well.2⟩
  | xor _ value ih | take _ value ih => exact ih well

theorem OriginExpr.sourceFootprint_append (k : StatefulSecretKey)
    (past extra : Trace) (expr : OriginExpr)
    (well : expr.WellFormed past past.length) :
    expr.sourceFootprint k past =
      expr.sourceFootprint k (past ++ extra) := by
  induction expr with
  | literal _ | skSeed | skPrf | publicSeed => rfl
  | reply i =>
      have hi : i < past.length := well.2
      have hj : i < (past ++ extra).length := by simp; omega
      simp only [OriginExpr.sourceFootprint,
        List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
      rw [List.getElem_append_left hi]
  | append left right ihL ihR =>
      simp only [OriginExpr.sourceFootprint,← ihL well.1,
        ← ihR well.2,← left.eval_append k past extra well.1]
  | xor _ value ih =>
      exact ih well
  | take _ value ih =>
      simp only [OriginExpr.sourceFootprint,← ih well]

theorem OriginNode.valid_append (k : StatefulSecretKey)
    (past extra : Trace) (node : OriginNode)
    (valid : node.Valid k past) :
    node.Valid k (past ++ extra) := by
  rcases valid with ⟨well,exact,active⟩
  refine ⟨node.source.wellFormed_append past extra well,?_,?_⟩
  · rw [← node.source.eval_append k past extra well]
    exact exact
  · change node.source.sourceFootprint k (past ++ extra) ≠ []
    change node.source.sourceFootprint k past ≠ [] at active
    rw [← node.source.sourceFootprint_append k past extra well]
    exact active

def OriginNode.fromReply (past : Trace) (d : Digest) : OriginNode :=
  ⟨truncate16 d,.take 16 (.reply past.length)⟩

theorem OriginNode.fromReply_valid (k : StatefulSecretKey)
    (past : Trace) (r : Phase) (input : Bytes) (d : Digest) :
    (OriginNode.fromReply past d).Valid k
      (past ++ [⟨r,input,d⟩]) := by
  let tr : Trace := past ++ [⟨r,input,d⟩]
  have early : past.length < tr.length := by simp [tr]
  refine ⟨?_,?_,OriginExpr.active_take16_reply k tr past.length early⟩
  · simp [OriginNode.fromReply,OriginExpr.WellFormed]
  · simp [OriginNode.fromReply,OriginExpr.eval,
      List.getElem_append_right,truncate16]

def sfStepFromOriginExpr (p : Position) (chain step : Nat)
    (node : OriginNode) : OriginExpr :=
  .append (.append paddedPublicOrigin
    (.literal (addressBytes p (.chain chain.toUInt32 step.toUInt32)))) node.source

theorem sf_step_from_origin_sound (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain step : Nat)
    (node : OriginNode) (valid : node.Valid k past) :
    (sfStepFromOriginExpr p chain step node).WellFormed past past.length ∧
    (sfStepFromOriginExpr p chain step node).eval k past =
      paddedSeed k.publicKey.seed ++
        addressBytes p (.chain chain.toUInt32 step.toUInt32) ++ node.value.val ∧
    (sfStepFromOriginExpr p chain step node).HasActiveSource k past := by
  rcases valid with ⟨well,exact,active⟩
  refine ⟨?_,?_,?_⟩
  · simpa [sfStepFromOriginExpr,paddedPublicOrigin,OriginExpr.WellFormed]
      using well
  · simp [sfStepFromOriginExpr,paddedPublicOrigin,OriginExpr.eval,
      paddedSeed,exact,List.append_assoc]
  · exact OriginExpr.active_append_right k past _ _ active

def sfStepFromOriginQuery (r : Phase) (past : Trace)
    (p : Position) (chain step : Nat) (node : OriginNode) :
    OriginQuery OriginNode :=
  .ask r (sfStepFromOriginExpr p chain step node)
    fun d => .done (OriginNode.fromReply past d)

theorem sf_step_from_origin_query_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (chain step : Nat) (node : OriginNode)
    (valid : node.Valid k past) :
    (sfStepFromOriginQuery r past p chain step node).SourceSound k past := by
  obtain ⟨well,_,active⟩ :=
    sf_step_from_origin_sound k past p chain step node valid
  exact ⟨well,active,fun _ => trivial⟩

theorem sf_step_from_origin_query_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (chain step : Nat) (node : OriginNode)
    (valid : node.Valid k past) :
    ((sfStepFromOriginQuery r past p chain step node).erase k past >>=
      fun result => pure result.value) =
      Oracle.sfStep (query r) k.publicKey.seed p chain step node.value := by
  have bytes := (sf_step_from_origin_sound k past p chain step node valid).2.1
  change Query.ask r ((sfStepFromOriginExpr p chain step node).eval k past)
      (fun d => .done (truncate16 d)) =
    Query.ask r
      (paddedSeed k.publicKey.seed ++
        addressBytes p (.chain chain.toUInt32 step.toUInt32) ++ node.value.val)
      (fun d => .done (truncate16 d))
  rw [bytes]

def slStepFromOriginExpr (s : Stateless.Site) (chain step : Nat)
    (node : OriginNode) : OriginExpr :=
  .append (.append paddedPublicOrigin
    (.literal (statelessAddressBytes s.position
      (.chain s.keypair.toUInt32 chain.toUInt32 step.toUInt32)))) node.source

theorem sl_step_from_origin_sound (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain step : Nat)
    (node : OriginNode) (valid : node.Valid k past) :
    (slStepFromOriginExpr s chain step node).WellFormed past past.length ∧
    (slStepFromOriginExpr s chain step node).eval k past =
      paddedSeed k.publicKey.seed ++
        statelessAddressBytes s.position
          (.chain s.keypair.toUInt32 chain.toUInt32 step.toUInt32) ++ node.value.val ∧
    (slStepFromOriginExpr s chain step node).HasActiveSource k past := by
  rcases valid with ⟨well,exact,active⟩
  refine ⟨?_,?_,?_⟩
  · simpa [slStepFromOriginExpr,paddedPublicOrigin,OriginExpr.WellFormed]
      using well
  · simp [slStepFromOriginExpr,paddedPublicOrigin,OriginExpr.eval,
      paddedSeed,exact,List.append_assoc]
  · exact OriginExpr.active_append_right k past _ _ active

def slStepFromOriginQuery (r : Phase) (past : Trace)
    (s : Stateless.Site) (chain step : Nat) (node : OriginNode) :
    OriginQuery OriginNode :=
  .ask r (slStepFromOriginExpr s chain step node)
    fun d => .done (OriginNode.fromReply past d)

theorem sl_step_from_origin_query_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (s : Stateless.Site)
    (chain step : Nat) (node : OriginNode)
    (valid : node.Valid k past) :
    (slStepFromOriginQuery r past s chain step node).SourceSound k past := by
  obtain ⟨well,_,active⟩ :=
    sl_step_from_origin_sound k past s chain step node valid
  exact ⟨well,active,fun _ => trivial⟩

theorem sl_step_from_origin_query_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (s : Stateless.Site)
    (chain step : Nat) (node : OriginNode)
    (valid : node.Valid k past) :
    ((slStepFromOriginQuery r past s chain step node).erase k past >>=
      fun result => pure result.value) =
      Oracle.slStep (query r) k.publicKey.seed s chain step node.value := by
  have bytes := (sl_step_from_origin_sound k past s chain step node valid).2.1
  change Query.ask r ((slStepFromOriginExpr s chain step node).eval k past)
      (fun d => .done (truncate16 d)) =
    Query.ask r
      (paddedSeed k.publicKey.seed ++
        statelessAddressBytes s.position
          (.chain s.keypair.toUInt32 chain.toUInt32 step.toUInt32) ++ node.value.val)
      (fun d => .done (truncate16 d))
  rw [bytes]

def sfParentFromOriginExpr (p : Position)
    (left right : OriginNode) : OriginExpr :=
  .append (.append paddedPublicOrigin (.literal (addressBytes p .tree)))
    (.append left.source right.source)

theorem sf_parent_from_origin_sound (k : StatefulSecretKey)
    (past : Trace) (p : Position) (left right : OriginNode)
    (hl : left.Valid k past) (hr : right.Valid k past) :
    (sfParentFromOriginExpr p left right).WellFormed past past.length ∧
    (sfParentFromOriginExpr p left right).eval k past =
      paddedSeed k.publicKey.seed ++ addressBytes p .tree ++
        (left.value.val ++ right.value.val) ∧
    (sfParentFromOriginExpr p left right).HasActiveSource k past := by
  rcases hl with ⟨wellL,exactL,activeL⟩
  rcases hr with ⟨wellR,exactR,_⟩
  refine ⟨?_,?_,?_⟩
  · simpa [sfParentFromOriginExpr,paddedPublicOrigin,
      OriginExpr.WellFormed] using And.intro wellL wellR
  · simp [sfParentFromOriginExpr,paddedPublicOrigin,OriginExpr.eval,
      paddedSeed,exactL,exactR,List.append_assoc]
  · apply OriginExpr.active_append_right
    exact OriginExpr.active_append_left k past _ _ activeL

def sfParentFromOriginQuery (r : Phase) (past : Trace)
    (p : Position) (left right : OriginNode) : OriginQuery OriginNode :=
  .ask r (sfParentFromOriginExpr p left right)
    fun d => .done (OriginNode.fromReply past d)

theorem sf_parent_from_origin_query_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (left right : OriginNode) (hl : left.Valid k past)
    (hr : right.Valid k past) :
    (sfParentFromOriginQuery r past p left right).SourceSound k past := by
  obtain ⟨well,_,active⟩ := sf_parent_from_origin_sound k past p left right hl hr
  exact ⟨well,active,fun _ => trivial⟩

theorem sf_parent_from_origin_query_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (left right : OriginNode) (hl : left.Valid k past)
    (hr : right.Valid k past) :
    ((sfParentFromOriginQuery r past p left right).erase k past >>=
      fun result => pure result.value) =
      parentHash (query r) k.publicKey.seed p left.value right.value := by
  have bytes := (sf_parent_from_origin_sound k past p left right hl hr).2.1
  change Query.ask r ((sfParentFromOriginExpr p left right).eval k past)
      (fun d => .done (truncate16 d)) =
    Query.ask r
      (paddedSeed k.publicKey.seed ++ addressBytes p .tree ++
        (left.value.val ++ right.value.val))
      (fun d => .done (truncate16 d))
  rw [bytes]

theorem sf_parent_from_origin_query_allDone (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (left right : OriginNode) :
    (sfParentFromOriginQuery r past p left right).AllDoneAt k past
      (fun node tr => node.Valid k tr) := by
  intro d
  exact OriginNode.fromReply_valid k past r
    ((sfParentFromOriginExpr p left right).eval k past) d

def slParentFromOriginExpr (p : Position) (height index : Nat)
    (left right : OriginNode) : OriginExpr :=
  .append (.append paddedPublicOrigin (.literal
    (statelessAddressBytes p (.xmss height.toUInt32 index.toUInt32))))
    (.append left.source right.source)

theorem sl_parent_from_origin_sound (k : StatefulSecretKey)
    (past : Trace) (p : Position) (height index : Nat)
    (left right : OriginNode) (hl : left.Valid k past)
    (hr : right.Valid k past) :
    (slParentFromOriginExpr p height index left right).WellFormed past past.length ∧
    (slParentFromOriginExpr p height index left right).eval k past =
      paddedSeed k.publicKey.seed ++
        statelessAddressBytes p (.xmss height.toUInt32 index.toUInt32) ++
        (left.value.val ++ right.value.val) ∧
    (slParentFromOriginExpr p height index left right).HasActiveSource k past := by
  rcases hl with ⟨wellL,exactL,activeL⟩
  rcases hr with ⟨wellR,exactR,_⟩
  refine ⟨?_,?_,?_⟩
  · simpa [slParentFromOriginExpr,paddedPublicOrigin,
      OriginExpr.WellFormed] using And.intro wellL wellR
  · simp [slParentFromOriginExpr,paddedPublicOrigin,OriginExpr.eval,
      paddedSeed,exactL,exactR,List.append_assoc]
  · apply OriginExpr.active_append_right
    exact OriginExpr.active_append_left k past _ _ activeL

def slParentFromOriginQuery (r : Phase) (past : Trace)
    (p : Position) (height index : Nat)
    (left right : OriginNode) : OriginQuery OriginNode :=
  .ask r (slParentFromOriginExpr p height index left right)
    fun d => .done (OriginNode.fromReply past d)

theorem sl_parent_from_origin_query_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (height index : Nat) (left right : OriginNode)
    (hl : left.Valid k past) (hr : right.Valid k past) :
    (slParentFromOriginQuery r past p height index left right).SourceSound k past := by
  obtain ⟨well,_,active⟩ :=
    sl_parent_from_origin_sound k past p height index left right hl hr
  exact ⟨well,active,fun _ => trivial⟩

theorem sl_parent_from_origin_query_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (height index : Nat) (left right : OriginNode)
    (hl : left.Valid k past) (hr : right.Valid k past) :
    ((slParentFromOriginQuery r past p height index left right).erase k past >>=
      fun result => pure result.value) =
      Oracle.slParent (query r) k.publicKey.seed p height index
        left.value right.value := by
  have bytes :=
    (sl_parent_from_origin_sound k past p height index left right hl hr).2.1
  change Query.ask r
      ((slParentFromOriginExpr p height index left right).eval k past)
      (fun d => .done (truncate16 d)) =
    Query.ask r
      (paddedSeed k.publicKey.seed ++
        statelessAddressBytes p (.xmss height.toUInt32 index.toUInt32) ++
        (left.value.val ++ right.value.val))
      (fun d => .done (truncate16 d))
  rw [bytes]

theorem sl_parent_from_origin_query_allDone (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (height index : Nat) (left right : OriginNode) :
    (slParentFromOriginQuery r past p height index left right).AllDoneAt k past
      (fun node tr => node.Valid k tr) := by
  intro d
  exact OriginNode.fromReply_valid k past r
    ((slParentFromOriginExpr p height index left right).eval k past) d

end Shrincs.Security.ROM.FirstHidden
