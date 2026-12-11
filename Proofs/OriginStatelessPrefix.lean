import Proofs.OriginStatefulSelected

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def slHmacKeyOrigin : OriginExpr :=
  .append .skPrf (.literal (List.replicate 48 0))

def slHmacInnerOrigin (payload : Bytes) : OriginExpr :=
  .append (.xor 0x36 slHmacKeyOrigin) (.literal payload)

def slHmacOuterOrigin (innerIndex : Nat) : OriginExpr :=
  .append (.xor 0x5c slHmacKeyOrigin) (.reply innerIndex)

def slHmacNodeOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (payload : Bytes) : OriginQuery OriginNode :=
  .ask r (slHmacInnerOrigin payload) fun inner =>
    let row : Entry := ⟨r,(slHmacInnerOrigin payload).eval k past,inner⟩
    .ask r (slHmacOuterOrigin past.length) fun outer =>
      .done (OriginNode.fromReply (past ++ [row]) outer)

theorem sl_hmac_node_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (payload : Bytes) :
    (slHmacNodeOriginQuery r k past payload).SourceSound k past := by
  refine ⟨?_,?_,?_⟩
  · simp [slHmacInnerOrigin,slHmacKeyOrigin,OriginExpr.WellFormed]
  · exact OriginExpr.active_append_left k past _ _
      (OriginExpr.active_xor k past 0x36 _
        (OriginExpr.active_append_left k past _ _
          (sk_prf_has_footprint k past)))
  · intro inner
    refine ⟨?_,?_,?_⟩
    · simp [slHmacOuterOrigin,slHmacKeyOrigin,OriginExpr.WellFormed]
    · exact OriginExpr.active_append_left k _ _ _
        (OriginExpr.active_xor k _ 0x5c _
          (OriginExpr.active_append_left k _ _ _
            (sk_prf_has_footprint k _)))
    · intro outer
      trivial

theorem sl_hmac_node_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (payload : Bytes) :
    (slHmacNodeOriginQuery r k past payload).AllDoneAt k past
      (fun node tr => node.Valid k tr) := by
  intro inner outer
  let row : Entry := ⟨r,(slHmacInnerOrigin payload).eval k past,inner⟩
  exact OriginNode.fromReply_valid k (past ++ [row]) r
    ((slHmacOuterOrigin past.length).eval k (past ++ [row])) outer

theorem sl_hmac_node_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (payload : Bytes) :
    ((slHmacNodeOriginQuery r k past payload).erase k past >>=
      fun node => pure node.value) =
      Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 0)
        payload := by
  let key := k.skPrf.val ++ List.replicate 48 0
  let first := key.map (· ^^^ 0x36) ++ payload
  change Query.ask r ((slHmacInnerOrigin payload).eval k past)
      (fun inner => Query.ask r
        ((slHmacOuterOrigin past.length).eval k
          (past ++ [⟨r,(slHmacInnerOrigin payload).eval k past,inner⟩]))
        (fun outer => .done (truncate16 outer))) =
    Query.ask r first (fun inner => Query.ask r
      (key.map (· ^^^ 0x5c) ++ inner.val)
      (fun outer => .done (truncate16 outer)))
  have firstEq : (slHmacInnerOrigin payload).eval k past = first := rfl
  rw [firstEq]
  congr 1
  funext inner
  have outerEq : (slHmacOuterOrigin past.length).eval k
      (past ++ [⟨r,first,inner⟩]) =
        key.map (· ^^^ 0x5c) ++ inner.val := by
    simp [slHmacOuterOrigin,slHmacKeyOrigin,OriginExpr.eval,
      List.getElem_append_right,key]
  rw [outerEq]

def slSelectFirstOrigin (k : StatefulSecretKey)
    (randomizer : OriginNode) (framed : Bytes) : OriginExpr :=
  .append (.append randomizer.source .publicSeed)
    (.literal (k.publicKey.slRoot.val ++ framed))

def slSelectSecondOrigin (randomizer : OriginNode)
    (innerIndex : Nat) : OriginExpr :=
  .append (.append (.append randomizer.source .publicSeed)
    (.reply innerIndex)) (.literal [0,0,0,0])

theorem sl_select_first_sound (k : StatefulSecretKey)
    (past : Trace) (randomizer : OriginNode) (framed : Bytes)
    (valid : randomizer.Valid k past) :
    (slSelectFirstOrigin k randomizer framed).WellFormed past past.length ∧
    (slSelectFirstOrigin k randomizer framed).HasActiveSource k past ∧
    (slSelectFirstOrigin k randomizer framed).eval k past =
      (randomizer.value.val ++ k.publicKey.seed.val) ++
        k.publicKey.slRoot.val ++ framed := by
  rcases valid with ⟨well,exact,active⟩
  refine ⟨?_,?_,?_⟩
  · simpa [slSelectFirstOrigin,OriginExpr.WellFormed] using well
  · exact OriginExpr.active_append_left k past _ _
      (OriginExpr.active_append_left k past _ _ active)
  · simp [slSelectFirstOrigin,OriginExpr.eval,exact,List.append_assoc]

theorem sl_select_second_sound (k : StatefulSecretKey)
    (past : Trace) (r : Phase) (randomizer : OriginNode)
    (innerInput : Bytes) (inner : Digest)
    (valid : randomizer.Valid k past) :
    let tr := past ++ [⟨r,innerInput,inner⟩]
    (slSelectSecondOrigin randomizer past.length).WellFormed tr tr.length ∧
    (slSelectSecondOrigin randomizer past.length).HasActiveSource k tr ∧
    (slSelectSecondOrigin randomizer past.length).eval k tr =
      (randomizer.value.val ++ k.publicKey.seed.val) ++
        inner.val ++ [0,0,0,0] := by
  let tr : Trace := past ++ [⟨r,innerInput,inner⟩]
  have later := randomizer.valid_append k past [⟨r,innerInput,inner⟩] valid
  rcases later with ⟨well,exact,active⟩
  have early : past.length < tr.length := by simp [tr]
  refine ⟨?_,?_,?_⟩
  · exact ⟨⟨⟨well,trivial⟩,⟨early,early⟩⟩,trivial⟩
  · exact OriginExpr.active_append_left k tr _ _
      (OriginExpr.active_append_left k tr _ _
        (OriginExpr.active_append_left k tr _ _ active))
  · simp [slSelectSecondOrigin,OriginExpr.eval,exact,
      List.getElem_append_right,List.append_assoc]

def slSelectionOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (randomizer : OriginNode)
    (framed : Bytes) : OriginQuery Stateless.Selection :=
  .ask r (slSelectFirstOrigin k randomizer framed) fun _inner =>
    .ask r (slSelectSecondOrigin randomizer past.length) fun output =>
      .done (Stateless.selectDigest output)

theorem sl_selection_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (randomizer : OriginNode) (framed : Bytes)
    (valid : randomizer.Valid k past) :
    (slSelectionOriginQuery r k past randomizer framed).SourceSound k past := by
  obtain ⟨well,active,_⟩ :=
    sl_select_first_sound k past randomizer framed valid
  refine ⟨well,active,?_⟩
  intro inner
  let input := (slSelectFirstOrigin k randomizer framed).eval k past
  obtain ⟨well2,active2,_⟩ :=
    sl_select_second_sound k past r randomizer input inner valid
  exact ⟨well2,active2,fun _ => trivial⟩

theorem sl_selection_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (randomizer : OriginNode) (framed : Bytes)
    (valid : randomizer.Valid k past) :
    (slSelectionOriginQuery r k past randomizer framed).erase k past =
      Oracle.selection (query r) k.publicKey randomizer.value framed := by
  let input := (slSelectFirstOrigin k randomizer framed).eval k past
  have first := (sl_select_first_sound k past randomizer framed valid).2.2
  change input = _ at first
  have second (d : Digest) :=
    (sl_select_second_sound k past r randomizer input d valid).2.2
  change Query.ask r input (fun d => Query.ask r
      ((slSelectSecondOrigin randomizer past.length).eval k
        (past ++ [⟨r,input,d⟩]))
      (fun out => .done (Stateless.selectDigest out))) =
    Query.ask r
      ((randomizer.value.val ++ k.publicKey.seed.val) ++
        k.publicKey.slRoot.val ++ framed)
      (fun d => Query.ask r
        ((randomizer.value.val ++ k.publicKey.seed.val) ++ d.val ++ [0,0,0,0])
        (fun out => .done (Stateless.selectDigest out)))
  rw [first]
  congr 1
  funext d
  have second' := second d
  rw [first] at second'
  rw [second']

/-- The pinned stateless signer through its two-call selection hash. -/
def slSignSelectionOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (framed : Bytes) (rand : Option Node) :
    OriginQuery (Node × Stateless.Selection) :=
  (slHmacNodeOriginQuery r k past ((rand.getD k.publicKey.seed).val ++ framed)).bindAt
    k past fun randomizer tr =>
      (slSelectionOriginQuery r k tr randomizer framed).bindAt k tr
        fun selection _ => .done (randomizer.value,selection)

theorem sl_sign_selection_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (framed : Bytes) (rand : Option Node) :
    (slSignSelectionOriginQuery r k past framed rand).SourceSound k past := by
  let hmacQ := slHmacNodeOriginQuery r k past
    ((rand.getD k.publicKey.seed).val ++ framed)
  apply OriginQuery.bindAt_sound_reachable k past hmacQ _
    (sl_hmac_node_origin_sound r k past _)
  apply OriginQuery.allDoneAt_mono k past hmacQ
    (fun randomizer tr => randomizer.Valid k tr) _
    (sl_hmac_node_origin_allDone r k past _)
  intro randomizer tr valid
  apply OriginQuery.bindAt_sound
    (sl_selection_origin_sound r k tr randomizer framed valid)
  intro selection tr'
  trivial

theorem sl_sign_selection_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (framed : Bytes) (rand : Option Node) :
    (slSignSelectionOriginQuery r k past framed rand).erase k past =
      (Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 0)
        ((rand.getD k.publicKey.seed).val ++ framed) >>= fun randomizer =>
          Oracle.selection (query r) k.publicKey randomizer framed >>=
            fun selection => pure (randomizer,selection)) := by
  let hmacQ := slHmacNodeOriginQuery r k past
    ((rand.getD k.publicKey.seed).val ++ framed)
  let ordinary : OriginNode → Query (Node × Stateless.Selection) :=
    fun randomizer =>
      Oracle.selection (query r) k.publicKey randomizer.value framed >>=
        fun selection => pure (randomizer.value,selection)
  have back : hmacQ.AllDoneAt k past
      (fun randomizer tr =>
        ((slSelectionOriginQuery r k tr randomizer framed).bindAt k tr
          (fun selection _ => .done (randomizer.value,selection))).erase k tr =
          ordinary randomizer) := by
    apply OriginQuery.allDoneAt_mono k past hmacQ
      (fun randomizer tr => randomizer.Valid k tr) _
      (sl_hmac_node_origin_allDone r k past _)
    intro randomizer tr valid
    rw [OriginQuery.erase_bindAt k tr
      (slSelectionOriginQuery r k tr randomizer framed)
      (fun selection _ => .done (randomizer.value,selection))
      (fun selection => pure (randomizer.value,selection))
      (by intros; rfl)]
    rw [sl_selection_origin_erases r k tr randomizer framed valid]
  change (hmacQ.bindAt k past (fun randomizer tr =>
    (slSelectionOriginQuery r k tr randomizer framed).bindAt k tr
      fun selection _ => .done (randomizer.value,selection))).erase k past = _
  have backMap : hmacQ.AllDoneAt k past
      (fun randomizer tr =>
        (((slSelectionOriginQuery r k tr randomizer framed).bindAt k tr
          (fun selection _ => .done (randomizer.value,selection))).erase k tr >>=
            fun result => pure (id result)) = ordinary randomizer) := by
    apply OriginQuery.allDoneAt_mono k past hmacQ _ _ back
    intro randomizer tr exact
    simpa using exact
  have mapped := OriginQuery.erase_bindAt_map_reachable k past hmacQ
    (fun randomizer tr =>
      (slSelectionOriginQuery r k tr randomizer framed).bindAt k tr
        fun selection _ => .done (randomizer.value,selection))
    id ordinary backMap
  have mapped' :
      (hmacQ.bindAt k past (fun randomizer tr =>
        (slSelectionOriginQuery r k tr randomizer framed).bindAt k tr
          fun selection _ => .done (randomizer.value,selection))).erase k past =
        hmacQ.erase k past >>= ordinary := by simpa using mapped
  rw [mapped']
  have mapBind : (hmacQ.erase k past >>= ordinary) =
      ((hmacQ.erase k past >>= fun randomizer => pure randomizer.value) >>=
        fun randomizer =>
          Oracle.selection (query r) k.publicKey randomizer framed >>=
            fun selection => pure (randomizer,selection)) := by simp [ordinary]
  rw [mapBind,sl_hmac_node_origin_erases]

theorem pinned_stateless_selection_selected (r : Phase)
    (k : StatefulSecretKey) (framed : Bytes) (rand : Option Node)
    (H : Bytes → Digest) :
    let program := slSignSelectionOriginQuery r k [] framed rand
    SelectedRows k [] (program.selectedAudit k [] H).2 ∧
      ((program.selectedAudit k [] H).1,
        (program.selectedAudit k [] H).2.map Prod.snd) =
          ((Oracle.hmac (query r)
            (k.skPrf.val ++ List.replicate 48 0)
            ((rand.getD k.publicKey.seed).val ++ framed) >>= fun randomizer =>
              Oracle.selection (query r) k.publicKey randomizer framed >>=
                fun selection => pure (randomizer,selection)).audit H) := by
  let program := slSignSelectionOriginQuery r k [] framed rand
  refine ⟨program.selectedAudit_sound k [] H
    (sl_sign_selection_origin_sound r k [] framed rand),?_⟩
  rw [program.selectedAudit_erases k [] H]
  exact congrArg (fun q : Query (Node × Stateless.Selection) => q.audit H)
    (sl_sign_selection_origin_erases r k [] framed rand)

end Shrincs.Security.ROM.FirstHidden
