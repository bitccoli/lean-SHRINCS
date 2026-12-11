import Proofs.OriginForsRecover

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] forsOpenBatchOriginQuery

theorem fors_open_batch_flatten_nonempty (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (indices : List Nat) (indicesNonempty : indices ≠ []) :
    (forsOpenBatchOriginQuery r k past site indices).AllDoneAt k past
      (fun paths _ => paths.flatten ≠ []) := by
  apply OriginQuery.allDoneAt_mono k past
    (forsOpenBatchOriginQuery r k past site indices)
    (fun paths tr =>
      AllValidOriginPaths k tr paths ∧
      paths.length = indices.length ∧
      ∀ path ∈ paths, path.length = Params.forsHeight+1)
    _ (fors_open_batch_origin_allDone r k past site indices)
  intro paths tr ⟨_,length,allLen⟩
  cases paths with
  | nil =>
      have indicesEmpty : indices = [] := List.length_eq_zero_iff.mp
        (by simpa using length.symm)
      contradiction
  | cons path rest =>
      have pathLen := allLen path (List.mem_cons_self)
      cases path with
      | nil => simp at pathLen
      | cons node tail => simp

def forsBatchRecoverOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (selection : Stateless.Selection) :
    OriginQuery OriginNode :=
  (forsOpenBatchOriginQuery r k past selection.bottom
    selection.indices).bindAt k past
      fun paths tr =>
        forsRecoverOriginQuery r k tr selection paths.flatten

theorem fors_batch_recover_origin_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace)
    (selection : Stateless.Selection)
    (indicesNonempty : selection.indices ≠ []) :
    (forsBatchRecoverOriginQuery r k past selection).SourceSound k past := by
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
  intro paths tr ⟨⟨pathsValid,_,_⟩,nodesNonempty⟩
  exact fors_recover_origin_sound r k tr selection paths.flatten
    (allValidOriginPaths_flatten k tr paths pathsValid)
    indicesNonempty nodesNonempty

theorem fors_batch_recover_origin_allDone (r : Phase)
    (k : StatefulSecretKey) (past : Trace)
    (selection : Stateless.Selection) :
    (forsBatchRecoverOriginQuery r k past selection).AllDoneAt k past
      (fun root tr => root.Valid k tr) := by
  let batchQ := forsOpenBatchOriginQuery r k past selection.bottom
    selection.indices
  apply OriginQuery.bindAt_allDoneAt
  apply OriginQuery.allDoneAt_mono k past batchQ
    (fun _ _ => True) _ (OriginQuery.allDoneAt_true k past batchQ)
  intro paths tr _
  exact fors_recover_origin_allDone r k tr selection paths.flatten

theorem fors_batch_recover_origin_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace)
    (selection : Stateless.Selection)
    (indicesNonempty : selection.indices ≠ []) :
    ((forsBatchRecoverOriginQuery r k past selection).erase k past >>=
      fun root => pure root.value) =
      (selection.indices.mapM (Oracle.forsOpen (query r)
        k.publicKey.seed k.skSeed selection.bottom) >>= fun paths =>
          Oracle.recoverForest (query r) k.publicKey.seed selection
            paths.flatten) := by
  let batchQ := forsOpenBatchOriginQuery r k past selection.bottom
    selection.indices
  let ordinary : List (List OriginNode) → Query Node := fun paths =>
    Oracle.recoverForest (query r) k.publicKey.seed selection
      (paths.flatten.map OriginNode.value)
  have batchValid := fors_open_batch_origin_allDone r k past
    selection.bottom selection.indices
  have batchNonempty := fors_open_batch_flatten_nonempty r k past
    selection.bottom selection.indices indicesNonempty
  have both := OriginQuery.allDoneAt_and k past batchQ
    (fun paths tr => AllValidOriginPaths k tr paths ∧
      paths.length = selection.indices.length ∧
      ∀ path ∈ paths, path.length = Params.forsHeight+1)
    (fun paths _ => paths.flatten ≠ []) batchValid batchNonempty
  have back : batchQ.AllDoneAt k past
      (fun paths tr =>
        ((forsRecoverOriginQuery r k tr selection paths.flatten).erase k tr >>=
          fun root => pure root.value) = ordinary paths) := by
    apply OriginQuery.allDoneAt_mono k past batchQ _ _ both
    intro paths tr ⟨⟨pathsValid,_,_⟩,nodesNonempty⟩
    exact fors_recover_origin_erases r k tr selection paths.flatten
      (allValidOriginPaths_flatten k tr paths pathsValid)
      indicesNonempty nodesNonempty
  change ((batchQ.bindAt k past (fun paths tr =>
    forsRecoverOriginQuery r k tr selection paths.flatten)).erase k past >>=
      fun root => pure root.value) = _
  rw [OriginQuery.erase_bindAt_map_reachable k past batchQ
    (fun paths tr => forsRecoverOriginQuery r k tr selection paths.flatten)
    OriginNode.value ordinary back]
  have flattenEq (paths : List (List OriginNode)) :
      (paths.map (List.map OriginNode.value)).flatten =
        paths.flatten.map OriginNode.value := by
    induction paths with
    | nil => rfl
    | cons path rest ih =>
        simp only [List.map_cons,List.flatten_cons,List.map_append,ih]
  have mapBind : (batchQ.erase k past >>= ordinary) =
      ((batchQ.erase k past >>= fun paths =>
        pure (paths.map (List.map OriginNode.value))) >>=
          fun paths => Oracle.recoverForest (query r) k.publicKey.seed
            selection paths.flatten) := by
    simp only [ordinary,bind_assoc]
    apply congrArg (fun f : List (List OriginNode) → Query Node =>
      batchQ.erase k past >>= f)
    funext paths
    exact congrArg (Oracle.recoverForest (query r) k.publicKey.seed selection)
      (flattenEq paths).symm
  rw [mapBind,fors_open_batch_origin_erases]

end Shrincs.Security.ROM.FirstHidden
