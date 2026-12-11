import Proofs.OriginForsBatch

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def forsClimbParentOriginQuery (r : Phase) (past : Trace)
    (site : Stateless.Site) (height index : Nat)
    (value sibling : OriginNode) : OriginQuery OriginNode :=
  if index%2 = 0 then
    forsParentFromOriginQuery r past site (height+1) (index/2)
      value sibling
  else
    forsParentFromOriginQuery r past site (height+1) (index/2)
      sibling value

theorem fors_climb_parent_origin_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (height index : Nat) (value sibling : OriginNode)
    (valueValid : value.Valid k past)
    (siblingValid : sibling.Valid k past) :
    (forsClimbParentOriginQuery r past site height index value sibling).SourceSound
      k past := by
  by_cases parity : index%2 = 0
  · simpa [forsClimbParentOriginQuery,parity] using
      fors_parent_from_origin_query_sound r k past site (height+1)
        (index/2) value sibling valueValid siblingValid
  · simpa [forsClimbParentOriginQuery,parity] using
      fors_parent_from_origin_query_sound r k past site (height+1)
        (index/2) sibling value siblingValid valueValid

theorem fors_climb_parent_origin_allDone (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (height index : Nat) (value sibling : OriginNode) :
    (forsClimbParentOriginQuery r past site height index value sibling).AllDoneAt
      k past (fun node tr => node.Valid k tr) := by
  by_cases parity : index%2 = 0
  · simpa [forsClimbParentOriginQuery,parity] using
      fors_parent_from_origin_query_allDone r k past site (height+1)
        (index/2) value sibling
  · simpa [forsClimbParentOriginQuery,parity] using
      fors_parent_from_origin_query_allDone r k past site (height+1)
        (index/2) sibling value

theorem fors_climb_parent_origin_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (height index : Nat) (value sibling : OriginNode)
    (valueValid : value.Valid k past)
    (siblingValid : sibling.Valid k past) :
    ((forsClimbParentOriginQuery r past site height index value sibling).erase
      k past >>= fun node => pure node.value) =
    (if index%2 = 0 then
      Oracle.forsParent (query r) k.publicKey.seed site (height+1)
        (index/2) value.value sibling.value
    else
      Oracle.forsParent (query r) k.publicKey.seed site (height+1)
        (index/2) sibling.value value.value) := by
  by_cases parity : index%2 = 0
  · simpa [forsClimbParentOriginQuery,parity] using
      fors_parent_from_origin_query_erases r k past site (height+1)
        (index/2) value sibling valueValid siblingValid
  · simpa [forsClimbParentOriginQuery,parity] using
      fors_parent_from_origin_query_erases r k past site (height+1)
        (index/2) sibling value siblingValid valueValid

def forsClimbOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site)
    (height index : Nat) (value : OriginNode) :
    List OriginNode → OriginQuery OriginNode
  | [] => .done value
  | sibling::rest =>
      (forsClimbParentOriginQuery r past site height index value sibling).bindAt
        k past fun next tr =>
          forsClimbOriginQuery r k tr site (height+1) (index/2) next rest

theorem fors_climb_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site)
    (height index : Nat) (value : OriginNode) (auth : List OriginNode)
    (valueValid : value.Valid k past)
    (authValid : AllValidOriginNodes k past auth) :
    (forsClimbOriginQuery r k past site height index value auth).AllDoneAt
      k past (fun node tr => node.Valid k tr) := by
  induction auth generalizing past height index value with
  | nil => exact valueValid
  | cons sibling rest ih =>
      let parentQ := forsClimbParentOriginQuery r past site height index
        value sibling
      apply OriginQuery.bindAt_allDoneAt
      have both := OriginQuery.allDoneAt_and k past parentQ
        (fun node tr => node.Valid k tr)
        (fun _ tr => ∃ suffix, tr = past ++ suffix)
        (fors_climb_parent_origin_allDone r k past site height index value sibling)
        (OriginQuery.allDoneAt_extends k past parentQ)
      apply OriginQuery.allDoneAt_mono k past parentQ _ _ both
      intro next tr ⟨nextValid,⟨suffix,eq⟩⟩
      subst tr
      have restValid : AllValidOriginNodes k (past ++ suffix) rest :=
        allValidOriginNodes_append k past suffix rest
          (by intro node mem; exact authValid node (List.mem_cons_of_mem _ mem))
      exact ih (past ++ suffix) (height+1) (index/2) next
        nextValid restValid

theorem fors_climb_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site)
    (height index : Nat) (value : OriginNode) (auth : List OriginNode)
    (valueValid : value.Valid k past)
    (authValid : AllValidOriginNodes k past auth) :
    (forsClimbOriginQuery r k past site height index value auth).SourceSound
      k past := by
  induction auth generalizing past height index value with
  | nil => trivial
  | cons sibling rest ih =>
      let parentQ := forsClimbParentOriginQuery r past site height index
        value sibling
      apply OriginQuery.bindAt_sound_reachable k past parentQ _
        (fors_climb_parent_origin_sound r k past site height index
          value sibling valueValid
          (authValid sibling (List.mem_cons_self ..)))
      have both := OriginQuery.allDoneAt_and k past parentQ
        (fun node tr => node.Valid k tr)
        (fun _ tr => ∃ suffix, tr = past ++ suffix)
        (fors_climb_parent_origin_allDone r k past site height index value sibling)
        (OriginQuery.allDoneAt_extends k past parentQ)
      apply OriginQuery.allDoneAt_mono k past parentQ _ _ both
      intro next tr ⟨nextValid,⟨suffix,eq⟩⟩
      subst tr
      have restValid : AllValidOriginNodes k (past ++ suffix) rest :=
        allValidOriginNodes_append k past suffix rest
          (by intro node mem; exact authValid node (List.mem_cons_of_mem _ mem))
      exact ih (past ++ suffix) (height+1) (index/2) next
        nextValid restValid

theorem fors_climb_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site)
    (height index : Nat) (value : OriginNode) (auth : List OriginNode)
    (valueValid : value.Valid k past)
    (authValid : AllValidOriginNodes k past auth) :
    ((forsClimbOriginQuery r k past site height index value auth).erase
      k past >>= fun node => pure node.value) =
    Oracle.climb (Oracle.forsParent (query r) k.publicKey.seed site)
      height index value.value (auth.map OriginNode.value) := by
  induction auth generalizing past height index value with
  | nil => rfl
  | cons sibling rest ih =>
      let parentQ := forsClimbParentOriginQuery r past site height index
        value sibling
      let ordinary : OriginNode → Query Node := fun next =>
        Oracle.climb (Oracle.forsParent (query r) k.publicKey.seed site)
          (height+1) (index/2) next.value (rest.map OriginNode.value)
      have both := OriginQuery.allDoneAt_and k past parentQ
        (fun node tr => node.Valid k tr)
        (fun _ tr => ∃ suffix, tr = past ++ suffix)
        (fors_climb_parent_origin_allDone r k past site height index value sibling)
        (OriginQuery.allDoneAt_extends k past parentQ)
      have back : parentQ.AllDoneAt k past
          (fun next tr =>
            ((forsClimbOriginQuery r k tr site (height+1) (index/2)
              next rest).erase k tr >>= fun node => pure node.value) =
              ordinary next) := by
        apply OriginQuery.allDoneAt_mono k past parentQ _ _ both
        intro next tr ⟨nextValid,⟨suffix,eq⟩⟩
        subst tr
        have restValid : AllValidOriginNodes k (past ++ suffix) rest :=
          allValidOriginNodes_append k past suffix rest
            (by intro node mem; exact authValid node (List.mem_cons_of_mem _ mem))
        exact ih (past ++ suffix) (height+1) (index/2) next
          nextValid restValid
      change ((parentQ.bindAt k past (fun next tr =>
        forsClimbOriginQuery r k tr site (height+1) (index/2)
          next rest)).erase k past >>= fun node => pure node.value) = _
      rw [OriginQuery.erase_bindAt_map_reachable k past parentQ
        (fun next tr =>
          forsClimbOriginQuery r k tr site (height+1) (index/2) next rest)
        OriginNode.value ordinary back]
      have mapBind : (parentQ.erase k past >>= ordinary) =
          ((parentQ.erase k past >>= fun next => pure next.value) >>=
            fun next => Oracle.climb
              (Oracle.forsParent (query r) k.publicKey.seed site)
              (height+1) (index/2) next (rest.map OriginNode.value)) := by
        simp [ordinary]
      rw [mapBind,fors_climb_parent_origin_erases r k past site
        height index value sibling valueValid
        (authValid sibling (List.mem_cons_self ..))]
      simp only [Oracle.climb,List.map_cons]
      by_cases parity : index%2 = 0 <;> simp [parity]

end Shrincs.Security.ROM.FirstHidden
