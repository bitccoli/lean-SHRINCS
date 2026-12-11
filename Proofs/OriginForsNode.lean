import Proofs.OriginStatelessPrefix

namespace Shrincs.Security.ROM.FirstHidden
open Shared

def forsSecretNodeQuery (r : Phase) (_k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (index : Nat) :
    OriginQuery OriginNode :=
  .ask r (forsSecretOrigin site index) fun output =>
    .done (OriginNode.fromReply past output)

theorem fors_secret_node_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (index : Nat) :
    (forsSecretNodeQuery r k past site index).SourceSound k past := by
  refine ⟨?_,?_,fun _ => trivial⟩
  · simp [forsSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed]
  · exact OriginExpr.active_append_right k past _ _
      (sk_seed_has_footprint k past)

theorem fors_secret_node_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (index : Nat) :
    ((forsSecretNodeQuery r k past site index).erase k past >>=
      fun node => pure node.value) =
      Oracle.tweak (query r) k.publicKey.seed site.position
        (.forsPrf site.keypair.toUInt32 index.toUInt32) k.skSeed.val := by
  rfl

theorem fors_secret_node_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (index : Nat) :
    (forsSecretNodeQuery r k past site index).AllDoneAt k past
      (fun node tr => node.Valid k tr) := by
  intro output
  exact OriginNode.fromReply_valid k past r
    ((forsSecretOrigin site index).eval k past) output

def forsHashFromOriginExpr (site : Stateless.Site)
    (height index : Nat) (node : OriginNode) : OriginExpr :=
  .append (.append paddedPublicOrigin (.literal
    (statelessAddressBytes site.position
      (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32))))
    node.source

theorem fors_hash_from_origin_sound (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (height index : Nat)
    (node : OriginNode) (valid : node.Valid k past) :
    (forsHashFromOriginExpr site height index node).WellFormed past past.length ∧
    (forsHashFromOriginExpr site height index node).HasActiveSource k past ∧
    (forsHashFromOriginExpr site height index node).eval k past =
      paddedSeed k.publicKey.seed ++
        statelessAddressBytes site.position
          (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32) ++
        node.value.val := by
  rcases valid with ⟨well,exact,active⟩
  refine ⟨?_,?_,?_⟩
  · simpa [forsHashFromOriginExpr,paddedPublicOrigin,
      OriginExpr.WellFormed] using well
  · exact OriginExpr.active_append_right k past _ _ active
  · simp [forsHashFromOriginExpr,paddedPublicOrigin,
      OriginExpr.eval,paddedSeed,exact,List.append_assoc]

def forsHashFromOriginQuery (r : Phase) (past : Trace)
    (site : Stateless.Site) (height index : Nat)
    (node : OriginNode) : OriginQuery OriginNode :=
  .ask r (forsHashFromOriginExpr site height index node) fun output =>
    .done (OriginNode.fromReply past output)

theorem fors_hash_from_origin_query_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (height index : Nat) (node : OriginNode)
    (valid : node.Valid k past) :
    (forsHashFromOriginQuery r past site height index node).SourceSound
      k past := by
  obtain ⟨well,active,_⟩ :=
    fors_hash_from_origin_sound k past site height index node valid
  exact ⟨well,active,fun _ => trivial⟩

theorem fors_hash_from_origin_query_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (height index : Nat) (node : OriginNode)
    (valid : node.Valid k past) :
    ((forsHashFromOriginQuery r past site height index node).erase k past >>=
      fun result => pure result.value) =
      Oracle.forsHash (query r) k.publicKey.seed site height index
        node.value.val := by
  have bytes :=
    (fors_hash_from_origin_sound k past site height index node valid).2.2
  change Query.ask r ((forsHashFromOriginExpr site height index node).eval
      k past) (fun output => .done (truncate16 output)) =
    Query.ask r
      (paddedSeed k.publicKey.seed ++
        statelessAddressBytes site.position
          (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32) ++
        node.value.val)
      (fun output => .done (truncate16 output))
  rw [bytes]

theorem fors_hash_from_origin_query_allDone (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (height index : Nat) (node : OriginNode) :
    (forsHashFromOriginQuery r past site height index node).AllDoneAt
      k past (fun result tr => result.Valid k tr) := by
  intro output
  exact OriginNode.fromReply_valid k past r
    ((forsHashFromOriginExpr site height index node).eval k past) output

def forsParentFromOriginExpr (site : Stateless.Site)
    (height index : Nat) (left right : OriginNode) : OriginExpr :=
  .append (.append paddedPublicOrigin (.literal
    (statelessAddressBytes site.position
      (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32))))
    (.append left.source right.source)

theorem fors_parent_from_origin_sound (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (height index : Nat)
    (left right : OriginNode) (hl : left.Valid k past)
    (hr : right.Valid k past) :
    (forsParentFromOriginExpr site height index left right).WellFormed
      past past.length ∧
    (forsParentFromOriginExpr site height index left right).HasActiveSource
      k past ∧
    (forsParentFromOriginExpr site height index left right).eval k past =
      paddedSeed k.publicKey.seed ++
        statelessAddressBytes site.position
          (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32) ++
        (left.value.val ++ right.value.val) := by
  rcases hl with ⟨wellL,exactL,activeL⟩
  rcases hr with ⟨wellR,exactR,_⟩
  refine ⟨?_,?_,?_⟩
  · simpa [forsParentFromOriginExpr,paddedPublicOrigin,
      OriginExpr.WellFormed] using And.intro wellL wellR
  · apply OriginExpr.active_append_right
    exact OriginExpr.active_append_left k past _ _ activeL
  · simp [forsParentFromOriginExpr,paddedPublicOrigin,
      OriginExpr.eval,paddedSeed,exactL,exactR,List.append_assoc]

def forsParentFromOriginQuery (r : Phase) (past : Trace)
    (site : Stateless.Site) (height index : Nat)
    (left right : OriginNode) : OriginQuery OriginNode :=
  .ask r (forsParentFromOriginExpr site height index left right) fun output =>
    .done (OriginNode.fromReply past output)

theorem fors_parent_from_origin_query_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (height index : Nat) (left right : OriginNode)
    (hl : left.Valid k past) (hr : right.Valid k past) :
    (forsParentFromOriginQuery r past site height index left right).SourceSound
      k past := by
  obtain ⟨well,active,_⟩ :=
    fors_parent_from_origin_sound k past site height index left right hl hr
  exact ⟨well,active,fun _ => trivial⟩

theorem fors_parent_from_origin_query_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (height index : Nat) (left right : OriginNode)
    (hl : left.Valid k past) (hr : right.Valid k past) :
    ((forsParentFromOriginQuery r past site height index left right).erase k past >>=
      fun result => pure result.value) =
      Oracle.forsParent (query r) k.publicKey.seed site height index
        left.value right.value := by
  have bytes :=
    (fors_parent_from_origin_sound k past site height index left right hl hr).2.2
  change Query.ask r
      ((forsParentFromOriginExpr site height index left right).eval k past)
      (fun output => .done (truncate16 output)) =
    Query.ask r
      (paddedSeed k.publicKey.seed ++
        statelessAddressBytes site.position
          (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32) ++
        (left.value.val ++ right.value.val))
      (fun output => .done (truncate16 output))
  rw [bytes]

theorem fors_parent_from_origin_query_allDone (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (height index : Nat) (left right : OriginNode) :
    (forsParentFromOriginQuery r past site height index left right).AllDoneAt
      k past (fun result tr => result.Valid k tr) := by
  intro output
  exact OriginNode.fromReply_valid k past r
    ((forsParentFromOriginExpr site height index left right).eval k past) output

end Shrincs.Security.ROM.FirstHidden
