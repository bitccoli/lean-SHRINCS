import Proofs.OriginXmssRoot

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] xmssRootFromTipsOriginQuery

/-- Recover one pinned XMSS root from the tagged signature values. -/
def xmssOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (msg : Node)
    (sig : List OriginNode) : OriginQuery OriginNode :=
  (xmssEndpointsOriginQuery r k past s 0 (Stateless.twDigits msg)
    (sig.take 35)).bindAt k past fun tips tr =>
      xmssRootFromTipsOriginQuery r k tr s tips (sig.drop 35)

theorem xmss_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (msg : Node)
    (sig : List OriginNode) (valid : AllValidOriginNodes k past sig) :
    (xmssOriginQuery r k past s msg sig).AllDoneAt k past
      (fun root tr => root.Valid k tr) := by
  let endpointsQ := xmssEndpointsOriginQuery r k past s 0
    (Stateless.twDigits msg) (sig.take 35)
  apply OriginQuery.bindAt_allDoneAt
  have both := OriginQuery.allDoneAt_and k past endpointsQ
    (fun tips tr => AllValidOriginNodes k tr tips ∧
      tips.length = min (Stateless.twDigits msg).length (sig.take 35).length)
    (fun _ tr => ∃ suffix, tr = past ++ suffix)
    (xmss_endpoints_origin_allDone r k past s 0 _ _
      (allValidOriginNodes_take k past sig 35 valid))
    (OriginQuery.allDoneAt_extends k past endpointsQ)
  apply OriginQuery.allDoneAt_mono k past endpointsQ _ _ both
  intro tips tr ⟨_,⟨suffix,eq⟩⟩
  subst tr
  exact xmss_root_from_tips_origin_allDone r k (past ++ suffix)
    s tips (sig.drop 35)
    (allValidOriginNodes_append k past suffix (sig.drop 35)
      (allValidOriginNodes_drop k past sig 35 valid))

theorem xmss_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (msg : Node)
    (sig : List OriginNode) (valid : AllValidOriginNodes k past sig)
    (size : 35 ≤ sig.length) :
    (xmssOriginQuery r k past s msg sig).SourceSound k past := by
  let endpointsQ := xmssEndpointsOriginQuery r k past s 0
    (Stateless.twDigits msg) (sig.take 35)
  apply OriginQuery.bindAt_sound_reachable k past endpointsQ _
    (xmss_endpoints_origin_sound r k past s 0 _ _
      (allValidOriginNodes_take k past sig 35 valid))
  have both := OriginQuery.allDoneAt_and k past endpointsQ
    (fun tips tr => AllValidOriginNodes k tr tips ∧
      tips.length = min (Stateless.twDigits msg).length (sig.take 35).length)
    (fun _ tr => ∃ suffix, tr = past ++ suffix)
    (xmss_endpoints_origin_allDone r k past s 0 _ _
      (allValidOriginNodes_take k past sig 35 valid))
    (OriginQuery.allDoneAt_extends k past endpointsQ)
  apply OriginQuery.allDoneAt_mono k past endpointsQ _ _ both
  intro tips tr ⟨⟨tipsValid,length⟩,⟨suffix,eq⟩⟩
  subst tr
  have nonempty : tips ≠ [] := by
    intro empty
    simp [empty,Stateless.twDigits_length,List.length_take,size] at length
  exact xmss_root_from_tips_origin_sound r k (past ++ suffix) s
    tips (sig.drop 35) tipsValid nonempty
    (allValidOriginNodes_append k past suffix (sig.drop 35)
      (allValidOriginNodes_drop k past sig 35 valid))

theorem xmss_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (msg : Node)
    (sig : List OriginNode) (valid : AllValidOriginNodes k past sig)
    (size : 35 ≤ sig.length) :
    ((xmssOriginQuery r k past s msg sig).erase k past >>=
      fun root => pure root.value) =
    Oracle.xmss (query r) k.publicKey.seed s msg
      (sig.map OriginNode.value) := by
  let endpointsQ := xmssEndpointsOriginQuery r k past s 0
    (Stateless.twDigits msg) (sig.take 35)
  let ordinary : List OriginNode → Query Node := fun tips =>
    Oracle.tweak (query r) k.publicKey.seed s.position
      (.wotsPk s.keypair.toUInt32)
      ((tips.map OriginNode.value).flatMap Subtype.val) >>= fun leaf =>
        Oracle.climb (Oracle.slParent (query r) k.publicKey.seed s.position)
          0 s.keypair leaf ((sig.drop 35).map OriginNode.value)
  have both := OriginQuery.allDoneAt_and k past endpointsQ
    (fun tips tr => AllValidOriginNodes k tr tips ∧
      tips.length = min (Stateless.twDigits msg).length (sig.take 35).length)
    (fun _ tr => ∃ suffix, tr = past ++ suffix)
    (xmss_endpoints_origin_allDone r k past s 0 _ _
      (allValidOriginNodes_take k past sig 35 valid))
    (OriginQuery.allDoneAt_extends k past endpointsQ)
  have back : endpointsQ.AllDoneAt k past
      (fun tips tr =>
        ((xmssRootFromTipsOriginQuery r k tr s tips (sig.drop 35)).erase
          k tr >>= fun root => pure root.value) = ordinary tips) := by
    apply OriginQuery.allDoneAt_mono k past endpointsQ _ _ both
    intro tips tr ⟨⟨tipsValid,length⟩,⟨suffix,eq⟩⟩
    subst tr
    have nonempty : tips ≠ [] := by
      intro empty
      simp [empty,Stateless.twDigits_length,List.length_take,size] at length
    exact xmss_root_from_tips_origin_erases r k (past ++ suffix) s
      tips (sig.drop 35) tipsValid nonempty
      (allValidOriginNodes_append k past suffix (sig.drop 35)
        (allValidOriginNodes_drop k past sig 35 valid))
  change ((endpointsQ.bindAt k past (fun tips tr =>
    xmssRootFromTipsOriginQuery r k tr s tips (sig.drop 35))).erase
      k past >>= fun root => pure root.value) = _
  rw [OriginQuery.erase_bindAt_map_reachable k past endpointsQ
    (fun tips tr => xmssRootFromTipsOriginQuery r k tr s tips (sig.drop 35))
    OriginNode.value ordinary back]
  have mapBind : (endpointsQ.erase k past >>= ordinary) =
      ((endpointsQ.erase k past >>= fun tips =>
        pure (tips.map OriginNode.value)) >>= fun tips =>
          Oracle.tweak (query r) k.publicKey.seed s.position
            (.wotsPk s.keypair.toUInt32)
            (tips.flatMap Subtype.val) >>= fun leaf =>
              Oracle.climb
                (Oracle.slParent (query r) k.publicKey.seed s.position)
                0 s.keypair leaf ((sig.drop 35).map OriginNode.value)) := by
    simp [ordinary]
  rw [mapBind,xmss_endpoints_origin_erases r k past s 0
    (Stateless.twDigits msg) (sig.take 35)
    (allValidOriginNodes_take k past sig 35 valid)]
  simp [Oracle.xmss]

end Shrincs.Security.ROM.FirstHidden
