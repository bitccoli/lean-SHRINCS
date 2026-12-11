import Proofs.OriginForsBatchRecover

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] forsOpenBatchOriginQuery forsRecoverOriginQuery

theorem sl_selection_origin_indices_nonempty (r : Phase)
    (k : StatefulSecretKey) (past : Trace)
    (randomizer : OriginNode) (framed : Bytes) :
    (slSelectionOriginQuery r k past randomizer framed).AllDoneAt k past
      (fun selection _ => selection.indices ≠ []) := by
  intro inner output
  change (Stateless.selectDigest output).indices ≠ []
  have length : (Stateless.selectDigest output).indices.length = 10 := by
    simp [Stateless.selectDigest]
  intro empty
  simp [empty] at length

theorem sl_sign_selection_origin_indices_nonempty (r : Phase)
    (k : StatefulSecretKey) (past : Trace)
    (framed : Bytes) (rand : Option Node) :
    (slSignSelectionOriginQuery r k past framed rand).AllDoneAt k past
      (fun pair _ => pair.2.indices ≠ []) := by
  let hmacQ := slHmacNodeOriginQuery r k past
    ((rand.getD k.publicKey.seed).val ++ framed)
  apply OriginQuery.bindAt_allDoneAt
  apply OriginQuery.allDoneAt_mono k past hmacQ
    (fun _ _ => True) _ (OriginQuery.allDoneAt_true k past hmacQ)
  intro randomizer tr _
  let selectionQ := slSelectionOriginQuery r k tr randomizer framed
  apply OriginQuery.bindAt_allDoneAt
  apply OriginQuery.allDoneAt_mono k tr selectionQ
    (fun selection tr' => selection.indices ≠ []) _
    (sl_selection_origin_indices_nonempty r k tr randomizer framed)
  intro selection tr' nonempty
  exact nonempty

structure ForsOriginResult where
  openings : List (List OriginNode)
  root : OriginNode

def ForsOriginResult.Valid (k : StatefulSecretKey) (past : Trace)
    (result : ForsOriginResult) : Prop :=
  AllValidOriginPaths k past result.openings ∧ result.root.Valid k past

def forsResultOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (selection : Stateless.Selection) :
    OriginQuery ForsOriginResult :=
  (forsOpenBatchOriginQuery r k past selection.bottom selection.indices).bindAt
    k past fun openings tr =>
      (forsRecoverOriginQuery r k tr selection openings.flatten).bindAt k tr
        fun root _ => .done ⟨openings,root⟩

theorem fors_result_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (selection : Stateless.Selection)
    (indicesNonempty : selection.indices ≠ []) :
    (forsResultOriginQuery r k past selection).SourceSound k past := by
  let batchQ := forsOpenBatchOriginQuery r k past selection.bottom
    selection.indices
  apply OriginQuery.bindAt_sound_reachable k past batchQ _
    (fors_open_batch_origin_sound r k past selection.bottom
      selection.indices)
  have batchValid := fors_open_batch_origin_allDone r k past
    selection.bottom selection.indices
  have batchNonempty := fors_open_batch_flatten_nonempty r k past
    selection.bottom selection.indices indicesNonempty
  have both := OriginQuery.allDoneAt_and k past batchQ
    (fun paths tr => AllValidOriginPaths k tr paths ∧
      paths.length = selection.indices.length ∧
      ∀ path ∈ paths, path.length = Params.forsHeight+1)
    (fun paths _ => paths.flatten ≠ []) batchValid batchNonempty
  apply OriginQuery.allDoneAt_mono k past batchQ _ _ both
  intro openings tr ⟨⟨pathsValid,_,_⟩,nodesNonempty⟩
  let recoverQ := forsRecoverOriginQuery r k tr selection openings.flatten
  apply OriginQuery.bindAt_sound
    (fors_recover_origin_sound r k tr selection openings.flatten
      (allValidOriginPaths_flatten k tr openings pathsValid)
      indicesNonempty nodesNonempty)
  intro root tr'
  trivial

theorem fors_result_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (selection : Stateless.Selection) :
    (forsResultOriginQuery r k past selection).AllDoneAt k past
      (fun result tr => result.Valid k tr) := by
  let batchQ := forsOpenBatchOriginQuery r k past selection.bottom
    selection.indices
  apply OriginQuery.bindAt_allDoneAt
  have both := OriginQuery.allDoneAt_and k past batchQ
    (fun openings tr => AllValidOriginPaths k tr openings ∧
      openings.length = selection.indices.length ∧
      ∀ path ∈ openings, path.length = Params.forsHeight+1)
    (fun _ tr => ∃ suffix, tr = past ++ suffix)
    (fors_open_batch_origin_allDone r k past selection.bottom
      selection.indices)
    (OriginQuery.allDoneAt_extends k past batchQ)
  apply OriginQuery.allDoneAt_mono k past batchQ _ _ both
  intro openings tr ⟨⟨pathsValid,_,_⟩,_⟩
  let recoverQ := forsRecoverOriginQuery r k tr selection openings.flatten
  apply OriginQuery.bindAt_allDoneAt
  have recoverBoth := OriginQuery.allDoneAt_and k tr recoverQ
    (fun root tr' => root.Valid k tr')
    (fun _ tr' => ∃ suffix, tr' = tr ++ suffix)
    (fors_recover_origin_allDone r k tr selection openings.flatten)
    (OriginQuery.allDoneAt_extends k tr recoverQ)
  apply OriginQuery.allDoneAt_mono k tr recoverQ _ _ recoverBoth
  intro root tr' ⟨rootValid,⟨suffix,eq⟩⟩
  subst tr'
  refine ⟨?_,rootValid⟩
  intro path mem
  exact allValidOriginNodes_append k tr suffix path
    (pathsValid path mem)

def ForsOriginResult.erase (result : ForsOriginResult) :
    List (List Node) × Node :=
  (result.openings.map (List.map OriginNode.value),result.root.value)

theorem fors_result_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (selection : Stateless.Selection)
    (indicesNonempty : selection.indices ≠ []) :
    ((forsResultOriginQuery r k past selection).erase k past >>=
      fun result => pure result.erase) =
      (selection.indices.mapM (Oracle.forsOpen (query r)
        k.publicKey.seed k.skSeed selection.bottom) >>= fun openings =>
          Oracle.recoverForest (query r) k.publicKey.seed selection
            openings.flatten >>= fun root => pure (openings,root)) := by
  let batchQ := forsOpenBatchOriginQuery r k past selection.bottom
    selection.indices
  let ordinary : List (List OriginNode) → Query (List (List Node) × Node) :=
    fun openings =>
      Oracle.recoverForest (query r) k.publicKey.seed selection
        (openings.flatten.map OriginNode.value) >>= fun root =>
          pure (openings.map (List.map OriginNode.value),root)
  have batchValid := fors_open_batch_origin_allDone r k past
    selection.bottom selection.indices
  have batchNonempty := fors_open_batch_flatten_nonempty r k past
    selection.bottom selection.indices indicesNonempty
  have both := OriginQuery.allDoneAt_and k past batchQ
    (fun openings tr => AllValidOriginPaths k tr openings ∧
      openings.length = selection.indices.length ∧
      ∀ path ∈ openings, path.length = Params.forsHeight+1)
    (fun openings _ => openings.flatten ≠ []) batchValid batchNonempty
  have back : batchQ.AllDoneAt k past
      (fun openings tr =>
        (((forsRecoverOriginQuery r k tr selection openings.flatten).bindAt
          k tr (fun root _ => .done (ForsOriginResult.mk openings root))).erase
            k tr >>= fun result => pure result.erase) =
          ordinary openings) := by
    apply OriginQuery.allDoneAt_mono k past batchQ _ _ both
    intro openings tr ⟨⟨pathsValid,_,_⟩,nodesNonempty⟩
    let recoverQ := forsRecoverOriginQuery r k tr selection openings.flatten
    rw [OriginQuery.erase_bindAt_map k tr recoverQ
      (fun root _ => .done (ForsOriginResult.mk openings root))
      ForsOriginResult.erase
      (fun root => pure (openings.map (List.map OriginNode.value),root.value))
      (by intros; rfl)]
    have mapBind :
        (recoverQ.erase k tr >>= fun root =>
          pure (openings.map (List.map OriginNode.value),root.value)) =
        ((recoverQ.erase k tr >>= fun root => pure root.value) >>=
          fun root => pure (openings.map (List.map OriginNode.value),root)) := by
      simp
    rw [mapBind,fors_recover_origin_erases r k tr selection
      openings.flatten (allValidOriginPaths_flatten k tr openings pathsValid)
      indicesNonempty nodesNonempty]
  change ((batchQ.bindAt k past (fun openings tr =>
    (forsRecoverOriginQuery r k tr selection openings.flatten).bindAt k tr
      fun root _ => .done (ForsOriginResult.mk openings root))).erase k past >>=
        fun result => pure result.erase) = _
  rw [OriginQuery.erase_bindAt_map_reachable k past batchQ
    (fun openings tr =>
      (forsRecoverOriginQuery r k tr selection openings.flatten).bindAt k tr
        fun root _ => .done (ForsOriginResult.mk openings root))
    ForsOriginResult.erase ordinary back]
  have flattenEq (openings : List (List OriginNode)) :
      (openings.map (List.map OriginNode.value)).flatten =
        openings.flatten.map OriginNode.value := by
    induction openings with
    | nil => rfl
    | cons path rest ih =>
        simp only [List.map_cons,List.flatten_cons,List.map_append,ih]
  have mapBind : (batchQ.erase k past >>= ordinary) =
      ((batchQ.erase k past >>= fun openings =>
        pure (openings.map (List.map OriginNode.value))) >>=
          fun openings =>
            Oracle.recoverForest (query r) k.publicKey.seed selection
              openings.flatten >>= fun root => pure (openings,root)) := by
    simp only [ordinary,bind_assoc]
    apply congrArg (fun f : List (List OriginNode) →
      Query (List (List Node) × Node) => batchQ.erase k past >>= f)
    funext openings
    change (Oracle.recoverForest (query r) k.publicKey.seed selection
        (openings.flatten.map OriginNode.value) >>=
          fun root => pure (openings.map (List.map OriginNode.value),root)) =
      (Oracle.recoverForest (query r) k.publicKey.seed selection
        (openings.map (List.map OriginNode.value)).flatten >>=
          fun root => pure (openings.map (List.map OriginNode.value),root))
    rw [flattenEq]
  rw [mapBind,fors_open_batch_origin_erases]

end Shrincs.Security.ROM.FirstHidden
