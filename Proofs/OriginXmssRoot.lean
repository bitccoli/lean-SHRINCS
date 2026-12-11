import Proofs.OriginXmssEndpoints

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] xmssClimbOriginQuery

/-- Finish one XMSS root computation from tagged WOTS endpoints and path. -/
def xmssRootFromTipsOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site)
    (tips auth : List OriginNode) : OriginQuery OriginNode :=
  (slLeafFromOriginsQuery r past s.position s.keypair tips).bindAt k past
    fun leaf tr =>
      xmssClimbOriginQuery r k tr s.position 0 s.keypair leaf auth

theorem xmss_root_from_tips_origin_allDone (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (s : Stateless.Site)
    (tips auth : List OriginNode)
    (authValid : AllValidOriginNodes k past auth) :
    (xmssRootFromTipsOriginQuery r k past s tips auth).AllDoneAt k past
      (fun root tr => root.Valid k tr) := by
  let leafQ := slLeafFromOriginsQuery r past s.position s.keypair tips
  apply OriginQuery.bindAt_allDoneAt
  have leafValid : leafQ.AllDoneAt k past
      (fun leaf tr => leaf.Valid k tr) := by
    intro d
    exact OriginNode.fromReply_valid k past r
      ((slLeafFromOriginsExpr s.position s.keypair tips).eval k past) d
  have both := OriginQuery.allDoneAt_and k past leafQ
    (fun leaf tr => leaf.Valid k tr)
    (fun _ tr => ∃ suffix, tr = past ++ suffix)
    leafValid (OriginQuery.allDoneAt_extends k past leafQ)
  apply OriginQuery.allDoneAt_mono k past leafQ _ _ both
  intro leaf tr ⟨valid,⟨suffix,eq⟩⟩
  subst tr
  exact xmss_climb_origin_allDone r k (past ++ suffix) s.position 0
    s.keypair leaf auth valid
    (allValidOriginNodes_append k past suffix auth authValid)

theorem xmss_root_from_tips_origin_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (s : Stateless.Site)
    (tips auth : List OriginNode) (tipsValid : AllValidOriginNodes k past tips)
    (tipsNonempty : tips ≠ [])
    (authValid : AllValidOriginNodes k past auth) :
    (xmssRootFromTipsOriginQuery r k past s tips auth).SourceSound k past := by
  let leafQ := slLeafFromOriginsQuery r past s.position s.keypair tips
  apply OriginQuery.bindAt_sound_reachable k past leafQ _
  · cases tips with
    | nil => contradiction
    | cons tip rest =>
        exact sl_leaf_from_origins_query_sound r k past s.position
          s.keypair tip rest tipsValid
  have leafValid : leafQ.AllDoneAt k past
      (fun leaf tr => leaf.Valid k tr) := by
    intro d
    exact OriginNode.fromReply_valid k past r
      ((slLeafFromOriginsExpr s.position s.keypair tips).eval k past) d
  have both := OriginQuery.allDoneAt_and k past leafQ
    (fun leaf tr => leaf.Valid k tr)
    (fun _ tr => ∃ suffix, tr = past ++ suffix)
    leafValid (OriginQuery.allDoneAt_extends k past leafQ)
  apply OriginQuery.allDoneAt_mono k past leafQ _ _ both
  intro leaf tr ⟨valid,⟨suffix,eq⟩⟩
  subst tr
  exact xmss_climb_origin_sound r k (past ++ suffix) s.position 0
    s.keypair leaf auth valid
    (allValidOriginNodes_append k past suffix auth authValid)

theorem xmss_root_from_tips_origin_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (s : Stateless.Site)
    (tips auth : List OriginNode) (tipsValid : AllValidOriginNodes k past tips)
    (tipsNonempty : tips ≠ [])
    (authValid : AllValidOriginNodes k past auth) :
    ((xmssRootFromTipsOriginQuery r k past s tips auth).erase k past >>=
      fun root => pure root.value) =
    (Oracle.tweak (query r) k.publicKey.seed s.position
      (.wotsPk s.keypair.toUInt32)
        ((tips.map OriginNode.value).flatMap Subtype.val) >>= fun leaf =>
      Oracle.climb (Oracle.slParent (query r) k.publicKey.seed s.position)
        0 s.keypair leaf (auth.map OriginNode.value)) := by
  let leafQ := slLeafFromOriginsQuery r past s.position s.keypair tips
  let ordinary : OriginNode → Query Node := fun leaf =>
    Oracle.climb (Oracle.slParent (query r) k.publicKey.seed s.position)
      0 s.keypair leaf.value (auth.map OriginNode.value)
  have leafValid : leafQ.AllDoneAt k past
      (fun leaf tr => leaf.Valid k tr) := by
    intro d
    exact OriginNode.fromReply_valid k past r
      ((slLeafFromOriginsExpr s.position s.keypair tips).eval k past) d
  have both := OriginQuery.allDoneAt_and k past leafQ
    (fun leaf tr => leaf.Valid k tr)
    (fun _ tr => ∃ suffix, tr = past ++ suffix)
    leafValid (OriginQuery.allDoneAt_extends k past leafQ)
  have back : leafQ.AllDoneAt k past
      (fun leaf tr =>
        ((xmssClimbOriginQuery r k tr s.position 0 s.keypair leaf auth).erase
          k tr >>= fun root => pure root.value) = ordinary leaf) := by
    apply OriginQuery.allDoneAt_mono k past leafQ _ _ both
    intro leaf tr ⟨valid,⟨suffix,eq⟩⟩
    subst tr
    exact xmss_climb_origin_erases r k (past ++ suffix) s.position
      0 s.keypair leaf auth valid
      (allValidOriginNodes_append k past suffix auth authValid)
  change ((leafQ.bindAt k past (fun leaf tr =>
    xmssClimbOriginQuery r k tr s.position 0 s.keypair leaf auth)).erase
      k past >>= fun root => pure root.value) = _
  rw [OriginQuery.erase_bindAt_map_reachable k past leafQ
    (fun leaf tr => xmssClimbOriginQuery r k tr s.position
      0 s.keypair leaf auth) OriginNode.value ordinary back]
  have mapBind : (leafQ.erase k past >>= ordinary) =
      ((leafQ.erase k past >>= fun leaf => pure leaf.value) >>=
        fun leaf => Oracle.climb
          (Oracle.slParent (query r) k.publicKey.seed s.position)
          0 s.keypair leaf (auth.map OriginNode.value)) := by
    simp [ordinary]
  rw [mapBind]
  cases tips with
  | nil => contradiction
  | cons tip rest =>
      rw [sl_leaf_from_origins_query_erases r k past s.position
        s.keypair tip rest tipsValid]
      simp only [List.flatMap_map]

end Shrincs.Security.ROM.FirstHidden
