import Proofs.OriginXmssClimb
import Proofs.OriginForsForest

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- Complete the public WOTS-TW suffix from tagged signature chain values. -/
def xmssEndpointsOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain : Nat) :
    List Nat → List OriginNode → OriginQuery (List OriginNode)
  | digit::digits, value::values =>
      (slWalkNodeQuery r k past s chain digit value
        (WotsC.remaining digit)).bindAt k past fun tip tr =>
          (xmssEndpointsOriginQuery r k tr s (chain+1) digits values).bindAt
            k tr fun tips _ => .done (tip::tips)
  | _,_ => .done []

theorem xmss_endpoints_origin_allDone (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (s : Stateless.Site)
    (chain : Nat) (digits : List Nat) (values : List OriginNode)
    (valid : AllValidOriginNodes k past values) :
    (xmssEndpointsOriginQuery r k past s chain digits values).AllDoneAt k past
      (fun tips tr => AllValidOriginNodes k tr tips ∧
        tips.length = min digits.length values.length) := by
  induction digits generalizing past chain values with
  | nil =>
      exact ⟨by intro node mem; simp at mem,by simp⟩
  | cons digit digits ih =>
      cases values with
      | nil =>
          exact ⟨by intro node mem; simp at mem,by simp⟩
      | cons value values =>
          let walkQ := slWalkNodeQuery r k past s chain digit value
            (WotsC.remaining digit)
          change (walkQ.bindAt k past (fun tip tr =>
            (xmssEndpointsOriginQuery r k tr s (chain+1) digits values).bindAt
              k tr fun tips _ => .done (tip::tips))).AllDoneAt k past _
          apply OriginQuery.bindAt_allDoneAt
          have both := OriginQuery.allDoneAt_and k past walkQ
            (fun tip tr => tip.Valid k tr)
            (fun _ tr => ∃ suffix, tr = past ++ suffix)
            (sl_walk_node_allDone r k past s chain digit
              (WotsC.remaining digit) value
              (valid value List.mem_cons_self))
            (OriginQuery.allDoneAt_extends k past walkQ)
          apply OriginQuery.allDoneAt_mono k past walkQ _ _ both
          intro tip tr ⟨tipValid,⟨suffix,eq⟩⟩
          subst tr
          let tailQ := xmssEndpointsOriginQuery r k (past ++ suffix)
            s (chain+1) digits values
          have valuesValid : AllValidOriginNodes k (past ++ suffix) values :=
            allValidOriginNodes_append k past suffix values
              (by intro node mem; exact valid node (List.mem_cons_of_mem _ mem))
          apply OriginQuery.bindAt_allDoneAt
          have tailBoth := OriginQuery.allDoneAt_and k (past ++ suffix) tailQ
            (fun tips tr => AllValidOriginNodes k tr tips ∧
              tips.length = min digits.length values.length)
            (fun _ tr => ∃ tail, tr = (past ++ suffix) ++ tail)
            (ih (past ++ suffix) (chain+1) values valuesValid)
            (OriginQuery.allDoneAt_extends k (past ++ suffix) tailQ)
          apply OriginQuery.allDoneAt_mono k (past ++ suffix) tailQ _ _ tailBoth
          intro tips tr' ⟨⟨tipsValid,length⟩,⟨extra,eq⟩⟩
          subst tr'
          constructor
          · intro node mem
            rcases List.mem_cons.mp mem with rfl | later
            · exact node.valid_append k (past ++ suffix) extra tipValid
            · exact tipsValid node later
          · simp [length]

theorem xmss_endpoints_origin_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (s : Stateless.Site)
    (chain : Nat) (digits : List Nat) (values : List OriginNode)
    (valid : AllValidOriginNodes k past values) :
    (xmssEndpointsOriginQuery r k past s chain digits values).SourceSound
      k past := by
  induction digits generalizing past chain values with
  | nil => trivial
  | cons digit digits ih =>
      cases values with
      | nil => trivial
      | cons value values =>
          let walkQ := slWalkNodeQuery r k past s chain digit value
            (WotsC.remaining digit)
          change (walkQ.bindAt k past (fun tip tr =>
            (xmssEndpointsOriginQuery r k tr s (chain+1) digits values).bindAt
              k tr fun tips _ => .done (tip::tips))).SourceSound k past
          apply OriginQuery.bindAt_sound_reachable k past walkQ _
            (sl_walk_node_sound r k past s chain digit
              (WotsC.remaining digit) value
              (valid value List.mem_cons_self))
          have both := OriginQuery.allDoneAt_and k past walkQ
            (fun tip tr => tip.Valid k tr)
            (fun _ tr => ∃ suffix, tr = past ++ suffix)
            (sl_walk_node_allDone r k past s chain digit
              (WotsC.remaining digit) value
              (valid value List.mem_cons_self))
            (OriginQuery.allDoneAt_extends k past walkQ)
          apply OriginQuery.allDoneAt_mono k past walkQ _ _ both
          intro tip tr ⟨_,⟨suffix,eq⟩⟩
          subst tr
          have valuesValid : AllValidOriginNodes k (past ++ suffix) values :=
            allValidOriginNodes_append k past suffix values
              (by intro node mem; exact valid node (List.mem_cons_of_mem _ mem))
          apply OriginQuery.bindAt_sound
            (ih (past ++ suffix) (chain+1) values valuesValid)
          intro tips tr'
          trivial

theorem xmss_endpoints_origin_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (s : Stateless.Site)
    (chain : Nat) (digits : List Nat) (values : List OriginNode)
    (valid : AllValidOriginNodes k past values) :
    ((xmssEndpointsOriginQuery r k past s chain digits values).erase
      k past >>= fun tips => pure (tips.map OriginNode.value)) =
    WotsC.endpoints (Oracle.slStep (query r) k.publicKey.seed s)
      chain digits (values.map OriginNode.value) := by
  induction digits generalizing past chain values with
  | nil => rfl
  | cons digit digits ih =>
      cases values with
      | nil => rfl
      | cons value values =>
          let walkQ := slWalkNodeQuery r k past s chain digit value
            (WotsC.remaining digit)
          let tailOracle := WotsC.endpoints
            (Oracle.slStep (query r) k.publicKey.seed s)
            (chain+1) digits (values.map OriginNode.value)
          let ordinary : OriginNode → Query (List Node) := fun tip =>
            tailOracle >>= fun tips => pure (tip.value::tips)
          have back : walkQ.AllDoneAt k past
              (fun tip tr =>
                (((xmssEndpointsOriginQuery r k tr s (chain+1) digits values).bindAt
                  k tr (fun tips _ => .done (tip::tips))).erase k tr >>=
                    fun tips => pure (tips.map OriginNode.value)) =
                  ordinary tip) := by
            apply OriginQuery.allDoneAt_mono k past walkQ
              (fun _ tr => ∃ suffix, tr = past ++ suffix) _
              (OriginQuery.allDoneAt_extends k past walkQ)
            intro tip tr ⟨suffix,eq⟩
            subst tr
            let tailQ := xmssEndpointsOriginQuery r k (past ++ suffix)
              s (chain+1) digits values
            rw [OriginQuery.erase_bindAt_map k (past ++ suffix) tailQ
              (fun tips _ => .done (tip::tips))
              (fun tips => tips.map OriginNode.value)
              (fun tips => pure (tip.value::tips.map OriginNode.value))
              (by intros; rfl)]
            have mapBind :
                (tailQ.erase k (past ++ suffix) >>= fun tips =>
                  pure (tip.value::tips.map OriginNode.value)) =
                ((tailQ.erase k (past ++ suffix) >>= fun tips =>
                  pure (tips.map OriginNode.value)) >>=
                    fun tips => pure (tip.value::tips)) := by simp
            rw [mapBind,ih (past ++ suffix) (chain+1) values
              (allValidOriginNodes_append k past suffix values
                (by intro node mem; exact valid node (List.mem_cons_of_mem _ mem)))]
          change ((walkQ.bindAt k past (fun tip tr =>
            (xmssEndpointsOriginQuery r k tr s (chain+1) digits values).bindAt
              k tr fun tips _ => .done (tip::tips))).erase k past >>=
                fun tips => pure (tips.map OriginNode.value)) = _
          rw [OriginQuery.erase_bindAt_map_reachable k past walkQ
            (fun tip tr =>
              (xmssEndpointsOriginQuery r k tr s (chain+1) digits values).bindAt
                k tr fun tips _ => .done (tip::tips))
            (fun tips => tips.map OriginNode.value) ordinary back]
          have mapBind : (walkQ.erase k past >>= ordinary) =
              ((walkQ.erase k past >>= fun tip => pure tip.value) >>=
                fun tip => tailOracle >>= fun tips => pure (tip::tips)) := by
            simp [ordinary]
          rw [mapBind,sl_walk_node_erases r k past s chain digit
            (WotsC.remaining digit) value (valid value List.mem_cons_self)]
          rfl

end Shrincs.Security.ROM.FirstHidden
