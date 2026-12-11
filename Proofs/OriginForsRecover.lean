import Proofs.OriginForsForest

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem fors_forest_origin_nonempty (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site)
    (index : Nat) (indices : List Nat)
    (value : OriginNode) (rest : List OriginNode) :
    (forsForestOriginQuery r k past site (index::indices)
      (value::rest)).AllDoneAt k past
        (fun roots _ => roots ≠ []) := by
  let leafQ := forsHashFromOriginQuery r past site 0 index value
  change (leafQ.bindAt k past (fun leaf trL =>
    (forsClimbOriginQuery r k trL site 0 index leaf
      (rest.take Params.forsHeight)).bindAt k trL
        fun root trR =>
          (forsForestOriginQuery r k trR site indices
            (rest.drop Params.forsHeight)).bindAt k trR
              fun roots _ => .done (root::roots))).AllDoneAt k past _
  apply OriginQuery.bindAt_allDoneAt
  apply OriginQuery.allDoneAt_mono k past leafQ (fun _ _ => True) _
    (OriginQuery.allDoneAt_true k past leafQ)
  intro leaf trL _
  let climbQ := forsClimbOriginQuery r k trL site 0 index leaf
    (rest.take Params.forsHeight)
  apply OriginQuery.bindAt_allDoneAt
  apply OriginQuery.allDoneAt_mono k trL climbQ (fun _ _ => True) _
    (OriginQuery.allDoneAt_true k trL climbQ)
  intro root trR _
  let forestQ := forsForestOriginQuery r k trR site indices
    (rest.drop Params.forsHeight)
  apply OriginQuery.bindAt_allDoneAt
  apply OriginQuery.allDoneAt_mono k trR forestQ (fun _ _ => True) _
    (OriginQuery.allDoneAt_true k trR forestQ)
  intro roots trF _
  change root::roots ≠ []
  simp

def forsRootsFromOriginsExpr (site : Stateless.Site)
    (roots : List OriginNode) : OriginExpr :=
  .append (.append paddedPublicOrigin (.literal
    (statelessAddressBytes site.position
      (.forsRoots site.keypair.toUInt32))))
    (OriginExpr.concatNodes roots)

theorem fors_roots_from_origins_sound (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site)
    (root : OriginNode) (rest : List OriginNode)
    (valid : AllValidOriginNodes k past (root::rest)) :
    (forsRootsFromOriginsExpr site (root::rest)).WellFormed past past.length ∧
    (forsRootsFromOriginsExpr site (root::rest)).HasActiveSource k past ∧
    (forsRootsFromOriginsExpr site (root::rest)).eval k past =
      paddedSeed k.publicKey.seed ++
        statelessAddressBytes site.position
          (.forsRoots site.keypair.toUInt32) ++
        (root::rest).flatMap (fun node => node.value.val) := by
  refine ⟨?_,?_,?_⟩
  · exact ⟨by simp [paddedPublicOrigin,OriginExpr.WellFormed],
      OriginExpr.concatNodes_well k past (root::rest) valid⟩
  · apply OriginExpr.active_append_right
    exact OriginExpr.concatNodes_active k past root rest
      (valid root List.mem_cons_self)
  · simp [forsRootsFromOriginsExpr,paddedPublicOrigin,
      OriginExpr.eval,paddedSeed,
      OriginExpr.concatNodes_eval k past (root::rest) valid,
      List.append_assoc]

def forsRootsFromOriginsQuery (r : Phase) (past : Trace)
    (site : Stateless.Site) (roots : List OriginNode) :
    OriginQuery OriginNode :=
  .ask r (forsRootsFromOriginsExpr site roots) fun output =>
    .done (OriginNode.fromReply past output)

theorem fors_roots_from_origins_query_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (root : OriginNode) (rest : List OriginNode)
    (valid : AllValidOriginNodes k past (root::rest)) :
    (forsRootsFromOriginsQuery r past site (root::rest)).SourceSound
      k past := by
  obtain ⟨well,active,_⟩ :=
    fors_roots_from_origins_sound k past site root rest valid
  exact ⟨well,active,fun _ => trivial⟩

theorem fors_roots_from_origins_query_allDone (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (roots : List OriginNode) :
    (forsRootsFromOriginsQuery r past site roots).AllDoneAt k past
      (fun node tr => node.Valid k tr) := by
  intro output
  exact OriginNode.fromReply_valid k past r
    ((forsRootsFromOriginsExpr site roots).eval k past) output

theorem fors_roots_from_origins_query_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (root : OriginNode) (rest : List OriginNode)
    (valid : AllValidOriginNodes k past (root::rest)) :
    ((forsRootsFromOriginsQuery r past site (root::rest)).erase k past >>=
      fun node => pure node.value) =
      Oracle.tweak (query r) k.publicKey.seed site.position
        (.forsRoots site.keypair.toUInt32)
        ((root::rest).flatMap (fun node => node.value.val)) := by
  have bytes :=
    (fors_roots_from_origins_sound k past site root rest valid).2.2
  change Query.ask r ((forsRootsFromOriginsExpr site (root::rest)).eval
      k past) (fun output => .done (truncate16 output)) =
    Query.ask r
      (paddedSeed k.publicKey.seed ++
        statelessAddressBytes site.position
          (.forsRoots site.keypair.toUInt32) ++
        (root::rest).flatMap (fun node => node.value.val))
      (fun output => .done (truncate16 output))
  rw [bytes]

def forsRecoverOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (selection : Stateless.Selection)
    (nodes : List OriginNode) : OriginQuery OriginNode :=
  (forsForestOriginQuery r k past selection.bottom selection.indices nodes).bindAt
    k past fun roots tr =>
      forsRootsFromOriginsQuery r tr selection.bottom roots

theorem fors_recover_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (selection : Stateless.Selection)
    (nodes : List OriginNode)
    (valid : AllValidOriginNodes k past nodes)
    (indicesNonempty : selection.indices ≠ [])
    (nodesNonempty : nodes ≠ []) :
    (forsRecoverOriginQuery r k past selection nodes).SourceSound k past := by
  let forestQ := forsForestOriginQuery r k past selection.bottom
    selection.indices nodes
  apply OriginQuery.bindAt_sound_reachable k past forestQ _
    (fors_forest_origin_sound r k past selection.bottom selection.indices
      nodes valid)
  have allValid := fors_forest_origin_allDone r k past selection.bottom
    selection.indices nodes valid
  obtain ⟨index,indices,eqIndices⟩ :=
    List.exists_cons_of_ne_nil indicesNonempty
  obtain ⟨node,rest,eqNodes⟩ :=
    List.exists_cons_of_ne_nil nodesNonempty
  have nonempty : forestQ.AllDoneAt k past
      (fun roots _ => roots ≠ []) := by
    simpa only [← eqIndices,← eqNodes] using
      fors_forest_origin_nonempty r k past selection.bottom
        index indices node rest
  have both := OriginQuery.allDoneAt_and k past forestQ
    (fun roots tr => AllValidOriginNodes k tr roots ∧
      roots.length ≤ selection.indices.length)
    (fun roots _ => roots ≠ []) allValid nonempty
  apply OriginQuery.allDoneAt_mono k past forestQ _ _ both
  intro roots tr ⟨⟨rootsValid,_⟩,nonemptyRoots⟩
  cases roots with
  | nil => contradiction
  | cons root rest =>
      exact fors_roots_from_origins_query_sound r k tr selection.bottom
        root rest rootsValid

theorem fors_recover_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (selection : Stateless.Selection)
    (nodes : List OriginNode) :
    (forsRecoverOriginQuery r k past selection nodes).AllDoneAt k past
      (fun root tr => root.Valid k tr) := by
  let forestQ := forsForestOriginQuery r k past selection.bottom
    selection.indices nodes
  apply OriginQuery.bindAt_allDoneAt
  apply OriginQuery.allDoneAt_mono k past forestQ (fun _ _ => True) _
    (OriginQuery.allDoneAt_true k past forestQ)
  intro roots tr _
  exact fors_roots_from_origins_query_allDone r k tr selection.bottom roots

theorem fors_recover_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (selection : Stateless.Selection)
    (nodes : List OriginNode)
    (valid : AllValidOriginNodes k past nodes)
    (indicesNonempty : selection.indices ≠ [])
    (nodesNonempty : nodes ≠ []) :
    ((forsRecoverOriginQuery r k past selection nodes).erase k past >>=
      fun root => pure root.value) =
      Oracle.recoverForest (query r) k.publicKey.seed selection
        (nodes.map OriginNode.value) := by
  let forestQ := forsForestOriginQuery r k past selection.bottom
    selection.indices nodes
  let ordinary : List OriginNode → Query Node := fun roots =>
    Oracle.tweak (query r) k.publicKey.seed selection.bottom.position
      (.forsRoots selection.bottom.keypair.toUInt32)
      (roots.flatMap (fun root => root.value.val))
  have allValid := fors_forest_origin_allDone r k past selection.bottom
    selection.indices nodes valid
  obtain ⟨index,indices,eqIndices⟩ :=
    List.exists_cons_of_ne_nil indicesNonempty
  obtain ⟨node,rest,eqNodes⟩ :=
    List.exists_cons_of_ne_nil nodesNonempty
  have nonempty : forestQ.AllDoneAt k past
      (fun roots _ => roots ≠ []) := by
    simpa only [← eqIndices,← eqNodes] using
      fors_forest_origin_nonempty r k past selection.bottom
        index indices node rest
  have both := OriginQuery.allDoneAt_and k past forestQ
    (fun roots tr => AllValidOriginNodes k tr roots ∧
      roots.length ≤ selection.indices.length)
    (fun roots _ => roots ≠ []) allValid nonempty
  have back : forestQ.AllDoneAt k past
      (fun roots tr =>
        ((forsRootsFromOriginsQuery r tr selection.bottom roots).erase
          k tr >>= fun root => pure root.value) = ordinary roots) := by
    apply OriginQuery.allDoneAt_mono k past forestQ _ _ both
    intro roots tr ⟨⟨rootsValid,_⟩,nonemptyRoots⟩
    cases roots with
    | nil => contradiction
    | cons root rest =>
        exact fors_roots_from_origins_query_erases r k tr
          selection.bottom root rest rootsValid
  change ((forestQ.bindAt k past (fun roots tr =>
    forsRootsFromOriginsQuery r tr selection.bottom roots)).erase k past >>=
      fun root => pure root.value) = _
  rw [OriginQuery.erase_bindAt_map_reachable k past forestQ
    (fun roots tr => forsRootsFromOriginsQuery r tr selection.bottom roots)
    OriginNode.value ordinary back]
  have mapBind : (forestQ.erase k past >>= ordinary) =
      ((forestQ.erase k past >>= fun roots =>
        pure (roots.map OriginNode.value)) >>=
          fun roots => Oracle.tweak (query r) k.publicKey.seed
            selection.bottom.position
            (.forsRoots selection.bottom.keypair.toUInt32)
            (roots.flatMap Subtype.val)) := by
    have flattenEq (roots : List OriginNode) :
        (roots.map OriginNode.value).flatMap Subtype.val =
          roots.flatMap (fun root => root.value.val) := by
      induction roots with
      | nil => rfl
      | cons root rest ih => simp [ih]
    simp only [ordinary,bind_assoc]
    change (forestQ.erase k past >>= fun roots =>
        Oracle.tweak (query r) k.publicKey.seed selection.bottom.position
          (.forsRoots selection.bottom.keypair.toUInt32)
          (roots.flatMap (fun root => root.value.val))) =
      (forestQ.erase k past >>= fun roots =>
        Oracle.tweak (query r) k.publicKey.seed selection.bottom.position
          (.forsRoots selection.bottom.keypair.toUInt32)
          ((roots.map OriginNode.value).flatMap Subtype.val))
    apply congrArg (fun f : List OriginNode → Query Node =>
      forestQ.erase k past >>= f)
    funext roots
    exact congrArg (Oracle.tweak (query r) k.publicKey.seed
      selection.bottom.position (.forsRoots selection.bottom.keypair.toUInt32))
        (flattenEq roots).symm
  rw [mapBind,fors_forest_origin_erases r k past selection.bottom
    selection.indices nodes valid]
  rfl

end Shrincs.Security.ROM.FirstHidden
