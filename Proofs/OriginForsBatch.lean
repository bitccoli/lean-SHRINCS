import Proofs.OriginForsOpen

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] forsOpenOriginQuery Oracle.forsOpen

def AllValidOriginPaths (k : StatefulSecretKey) (past : Trace)
    (paths : List (List OriginNode)) : Prop :=
  ∀ path ∈ paths, AllValidOriginNodes k past path

theorem allValidOriginPaths_flatten (k : StatefulSecretKey)
    (past : Trace) (paths : List (List OriginNode))
    (valid : AllValidOriginPaths k past paths) :
    AllValidOriginNodes k past paths.flatten := by
  intro node mem
  rcases List.mem_flatten.mp mem with ⟨path,pathMem,nodeMem⟩
  exact valid path pathMem node nodeMem

theorem allValidOriginNodes_append (k : StatefulSecretKey)
    (past extra : Trace) (nodes : List OriginNode)
    (valid : AllValidOriginNodes k past nodes) :
    AllValidOriginNodes k (past ++ extra) nodes := by
  intro node mem
  exact node.valid_append k past extra (valid node mem)

def forsOpenBatchOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) :
    List Nat → OriginQuery (List (List OriginNode))
  | [] => .done []
  | index::indices =>
      (forsOpenOriginQuery r k past site index).bindAt k past
        fun path tr =>
          (forsOpenBatchOriginQuery r k tr site indices).bindAt k tr
            fun paths _ => .done (path::paths)

theorem fors_open_batch_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (indices : List Nat) :
    (forsOpenBatchOriginQuery r k past site indices).SourceSound
      k past := by
  induction indices generalizing past with
  | nil => trivial
  | cons index indices ih =>
      apply OriginQuery.bindAt_sound
        (fors_open_origin_sound r k past site index)
      intro path tr
      apply OriginQuery.bindAt_sound (ih tr)
      intro paths tr'
      trivial

theorem fors_open_batch_origin_allDone (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (indices : List Nat) :
    (forsOpenBatchOriginQuery r k past site indices).AllDoneAt k past
      (fun paths tr =>
        AllValidOriginPaths k tr paths ∧
        paths.length = indices.length ∧
        ∀ path ∈ paths, path.length = Params.forsHeight+1) := by
  induction indices generalizing past with
  | nil =>
      exact ⟨by intro path mem; simp at mem,rfl,
        by intro path mem; simp at mem⟩
  | cons index indices ih =>
      let openQ := forsOpenOriginQuery r k past site index
      change (openQ.bindAt k past (fun path tr =>
        (forsOpenBatchOriginQuery r k tr site indices).bindAt k tr
          fun paths _ => .done (path::paths))).AllDoneAt k past _
      apply OriginQuery.bindAt_allDoneAt
      apply OriginQuery.allDoneAt_mono k past openQ
        (fun path tr => AllValidOriginNodes k tr path ∧
          path.length = Params.forsHeight+1) _
        (fors_open_origin_allDone r k past site index)
      intro path tr ⟨pathValid,pathLen⟩
      let batchQ := forsOpenBatchOriginQuery r k tr site indices
      apply OriginQuery.bindAt_allDoneAt
      have both := OriginQuery.allDoneAt_and k tr batchQ
        (fun paths tr' =>
          AllValidOriginPaths k tr' paths ∧
          paths.length = indices.length ∧
          ∀ row ∈ paths, row.length = Params.forsHeight+1)
        (fun _ tr' => ∃ suffix, tr' = tr ++ suffix)
        (ih tr) (OriginQuery.allDoneAt_extends k tr batchQ)
      apply OriginQuery.allDoneAt_mono k tr batchQ _ _ both
      intro paths tr' ⟨⟨pathsValid,pathsLen,allLen⟩,⟨suffix,eq⟩⟩
      subst tr'
      refine ⟨?_,by simp [pathsLen],?_⟩
      · intro row mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact allValidOriginNodes_append k tr suffix row pathValid
        · exact pathsValid row later
      · intro row mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact pathLen
        · exact allLen row later

theorem fors_open_batch_origin_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (indices : List Nat) :
    ((forsOpenBatchOriginQuery r k past site indices).erase k past >>=
      fun paths => pure (paths.map (List.map OriginNode.value))) =
      indices.mapM (Oracle.forsOpen (query r) k.publicKey.seed
        k.skSeed site) := by
  induction indices generalizing past with
  | nil => rfl
  | cons index indices ih =>
      let openQ := forsOpenOriginQuery r k past site index
      let tail : Query (List (List Node)) :=
        indices.mapM (Oracle.forsOpen (query r) k.publicKey.seed
          k.skSeed site)
      let ordinary : List OriginNode → Query (List (List Node)) := fun path =>
        tail >>= fun paths => pure (path.map OriginNode.value::paths)
      have back (path : List OriginNode) (tr : Trace) :
          (((forsOpenBatchOriginQuery r k tr site indices).bindAt k tr
            (fun paths _ => .done (path::paths))).erase k tr >>=
              fun paths => pure (paths.map (List.map OriginNode.value))) =
            ordinary path := by
        rw [OriginQuery.erase_bindAt_map k tr
          (forsOpenBatchOriginQuery r k tr site indices)
          (fun paths _ => .done (path::paths))
          (fun paths => paths.map (List.map OriginNode.value))
          (fun paths => pure (path.map OriginNode.value::
            paths.map (List.map OriginNode.value)))
          (by intros; rfl)]
        have mapBind :
            ((forsOpenBatchOriginQuery r k tr site indices).erase k tr >>=
              fun paths => pure (path.map OriginNode.value::
                paths.map (List.map OriginNode.value))) =
            (((forsOpenBatchOriginQuery r k tr site indices).erase k tr >>=
              fun paths => pure (paths.map (List.map OriginNode.value))) >>=
                fun paths => pure (path.map OriginNode.value::paths)) := by simp
        rw [mapBind,ih tr]
      change ((openQ.bindAt k past (fun path tr =>
        (forsOpenBatchOriginQuery r k tr site indices).bindAt k tr
          (fun paths _ => .done (path::paths)))).erase k past >>=
            fun paths => pure (paths.map (List.map OriginNode.value))) = _
      rw [OriginQuery.erase_bindAt_map k past openQ
        (fun path tr =>
          (forsOpenBatchOriginQuery r k tr site indices).bindAt k tr
            (fun paths _ => .done (path::paths)))
        (fun paths => paths.map (List.map OriginNode.value)) ordinary back]
      have mapBind : (openQ.erase k past >>= ordinary) =
          ((openQ.erase k past >>= fun path => pure (path.map OriginNode.value)) >>=
            fun path => tail >>= fun paths => pure (path::paths)) := by
        simp [ordinary]
      rw [mapBind,fors_open_origin_erases]
      simp only [List.mapM_cons,tail]

end Shrincs.Security.ROM.FirstHidden
