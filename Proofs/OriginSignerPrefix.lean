import Proofs.OriginOpening

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

structure OriginDigest where
  value : Digest
  source : OriginExpr

def OriginDigest.Valid (k : StatefulSecretKey) (past : Trace)
    (digest : OriginDigest) : Prop :=
  digest.source.WellFormed past past.length ∧
    digest.source.eval k past = digest.value.val ∧
    digest.source.HasActiveSource k past

def OriginDigest.fromReply (past : Trace) (d : Digest) : OriginDigest :=
  ⟨d,.reply past.length⟩

theorem OriginDigest.fromReply_valid (k : StatefulSecretKey)
    (past : Trace) (r : Phase) (input : Bytes) (d : Digest) :
    (OriginDigest.fromReply past d).Valid k
      (past ++ [⟨r,input,d⟩]) := by
  let tr : Trace := past ++ [⟨r,input,d⟩]
  have early : past.length < tr.length := by simp [tr]
  refine ⟨?_,?_,?_⟩
  · simp [OriginDigest.fromReply,OriginExpr.WellFormed]
  · simp [OriginDigest.fromReply,OriginExpr.eval,List.getElem_append_right]
  · exact OriginExpr.active_reply k tr past.length early

theorem OriginDigest.valid_append (k : StatefulSecretKey)
    (past extra : Trace) (digest : OriginDigest)
    (valid : digest.Valid k past) :
    digest.Valid k (past ++ extra) := by
  rcases valid with ⟨well,exact,active⟩
  refine ⟨digest.source.wellFormed_append past extra well,?_,?_⟩
  · rw [← digest.source.eval_append k past extra well]
    exact exact
  · change digest.source.sourceFootprint k (past ++ extra) ≠ []
    change digest.source.sourceFootprint k past ≠ [] at active
    rw [← digest.source.sourceFootprint_append k past extra well]
    exact active

/-- The signing HMAC, now returning the source tag of its outer reply. -/
def hmacNodeOriginQuery (r : Phase) (k : StatefulSecretKey) (past : Trace)
    (payload : Bytes) : OriginQuery OriginNode :=
  .ask r (hmacInnerOrigin payload) fun d =>
    let row : Entry := ⟨r,(hmacInnerOrigin payload).eval k past,d⟩
    .ask r (hmacOuterOrigin past.length) fun out =>
      .done (OriginNode.fromReply (past ++ [row]) out)

theorem hmac_node_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (payload : Bytes) :
    (hmacNodeOriginQuery r k past payload).SourceSound k past := by
  refine ⟨?_,hmac_inner_active k past payload,?_⟩
  · simp [hmacInnerOrigin,hmacKeyOrigin,OriginExpr.WellFormed]
  · intro d
    refine ⟨?_,hmac_outer_active k _ past.length,?_⟩
    · simp [hmacOuterOrigin,hmacKeyOrigin,OriginExpr.WellFormed]
    · intro out
      trivial

theorem hmac_node_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (payload : Bytes) :
    (hmacNodeOriginQuery r k past payload).AllDoneAt k past
      (fun node tr => node.Valid k tr) := by
  intro d out
  let row : Entry := ⟨r,(hmacInnerOrigin payload).eval k past,d⟩
  exact OriginNode.fromReply_valid k (past ++ [row]) r
    ((hmacOuterOrigin past.length).eval k (past ++ [row])) out

theorem hmac_node_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (payload : Bytes) :
    ((hmacNodeOriginQuery r k past payload).erase k past >>=
      fun node => pure node.value) =
      Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 255)
        payload := by
  calc
    _ = (hmacOriginQuery r past payload).erase k past := by rfl
    _ = _ := hmac_origin_erases r k past payload

def sfMsgFirstOrigin (k : StatefulSecretKey) (randomizer : OriginNode)
    (p : Position) (bound : Bytes) : OriginExpr :=
  .append (.append randomizer.source .publicSeed)
    (.literal (k.publicKey.sfRoot.val ++ p.bytes ++ bound))

def sfMsgSecondOrigin (randomizer : OriginNode)
    (innerIndex : Nat) (p : Position) : OriginExpr :=
  .append (.append (.append randomizer.source .publicSeed)
    (.reply innerIndex)) (.literal p.bytes)

theorem sf_msg_first_sound (k : StatefulSecretKey) (past : Trace)
    (randomizer : OriginNode) (p : Position) (bound : Bytes)
    (valid : randomizer.Valid k past) :
    (sfMsgFirstOrigin k randomizer p bound).WellFormed past past.length ∧
    (sfMsgFirstOrigin k randomizer p bound).HasActiveSource k past ∧
    (sfMsgFirstOrigin k randomizer p bound).eval k past =
      (randomizer.value.val ++ k.publicKey.seed.val) ++
        k.publicKey.sfRoot.val ++ p.bytes ++ bound := by
  rcases valid with ⟨well,exact,active⟩
  refine ⟨?_,?_,?_⟩
  · simpa [sfMsgFirstOrigin,OriginExpr.WellFormed] using well
  · exact OriginExpr.active_append_left k past _ _
      (OriginExpr.active_append_left k past _ _ active)
  · simp [sfMsgFirstOrigin,OriginExpr.eval,exact,List.append_assoc]

theorem sf_msg_second_sound (k : StatefulSecretKey) (past : Trace)
    (r : Phase) (randomizer : OriginNode) (p : Position)
    (innerInput : Bytes) (inner : Digest)
    (valid : randomizer.Valid k past) :
    let tr := past ++ [⟨r,innerInput,inner⟩]
    (sfMsgSecondOrigin randomizer past.length p).WellFormed tr tr.length ∧
    (sfMsgSecondOrigin randomizer past.length p).HasActiveSource k tr ∧
    (sfMsgSecondOrigin randomizer past.length p).eval k tr =
      (randomizer.value.val ++ k.publicKey.seed.val) ++
        inner.val ++ p.bytes := by
  let tr : Trace := past ++ [⟨r,innerInput,inner⟩]
  have later := randomizer.valid_append k past [⟨r,innerInput,inner⟩] valid
  rcases later with ⟨well,exact,active⟩
  have early : past.length < tr.length := by simp [tr]
  refine ⟨?_,?_,?_⟩
  · exact ⟨⟨⟨well,trivial⟩,⟨early,early⟩⟩,trivial⟩
  · exact OriginExpr.active_append_left k tr _ _
      (OriginExpr.active_append_left k tr _ _
        (OriginExpr.active_append_left k tr _ _ active))
  · simp [sfMsgSecondOrigin,OriginExpr.eval,exact,
      List.getElem_append_right,List.append_assoc]

/-- The two-call stateful message hash retains the HMAC reply as an input
    source and the full inner digest as a second-call source. -/
def sfMessageOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (randomizer : OriginNode)
    (p : Position) (bound : Bytes) : OriginQuery OriginDigest :=
  .ask r (sfMsgFirstOrigin k randomizer p bound) fun inner =>
    let row : Entry := ⟨r,(sfMsgFirstOrigin k randomizer p bound).eval k past,
      inner⟩
    .ask r (sfMsgSecondOrigin randomizer past.length p) fun output =>
      .done (OriginDigest.fromReply (past ++ [row]) output)

theorem sf_message_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (randomizer : OriginNode)
    (p : Position) (bound : Bytes)
    (valid : randomizer.Valid k past) :
    (sfMessageOriginQuery r k past randomizer p bound).SourceSound k past := by
  obtain ⟨well,active,_⟩ := sf_msg_first_sound k past randomizer p bound valid
  refine ⟨well,active,?_⟩
  intro inner
  let input := (sfMsgFirstOrigin k randomizer p bound).eval k past
  obtain ⟨well2,active2,_⟩ :=
    sf_msg_second_sound k past r randomizer p input inner valid
  exact ⟨well2,active2,fun _ => trivial⟩

theorem sf_message_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (randomizer : OriginNode)
    (p : Position) (bound : Bytes) :
    (sfMessageOriginQuery r k past randomizer p bound).AllDoneAt k past
      (fun digest tr => digest.Valid k tr) := by
  intro inner output
  let input := (sfMsgFirstOrigin k randomizer p bound).eval k past
  let row : Entry := ⟨r,input,inner⟩
  exact OriginDigest.fromReply_valid k (past ++ [row]) r
    ((sfMsgSecondOrigin randomizer past.length p).eval k (past ++ [row]))
    output

theorem sf_message_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (randomizer : OriginNode)
    (p : Position) (bound : Bytes)
    (valid : randomizer.Valid k past) :
    ((sfMessageOriginQuery r k past randomizer p bound).erase k past >>=
      fun digest => pure digest.value) =
      messageHash (query r) randomizer.value k.publicKey.seed
        k.publicKey.sfRoot p bound := by
  let input := (sfMsgFirstOrigin k randomizer p bound).eval k past
  have first := (sf_msg_first_sound k past randomizer p bound valid).2.2
  change input = _ at first
  have second (d : Digest) :=
    (sf_msg_second_sound k past r randomizer p input d valid).2.2
  change Query.ask r input (fun d =>
      Query.ask r ((sfMsgSecondOrigin randomizer past.length p).eval k
        (past ++ [⟨r,input,d⟩])) (fun output => .done output)) =
    Query.ask r
      ((randomizer.value.val ++ k.publicKey.seed.val) ++
        k.publicKey.sfRoot.val ++ p.bytes ++ bound)
      (fun d => Query.ask r
        ((randomizer.value.val ++ k.publicKey.seed.val) ++ d.val ++ p.bytes)
        (fun output => .done output))
  rw [first]
  congr 1
  funext d
  have second' := second d
  rw [first] at second'
  rw [second']

def sfGrindOrigin (k : StatefulSecretKey) (p : Position)
    (digest : OriginDigest) (counter : UInt16) : OriginExpr :=
  .append (.literal (paddedSeed k.publicKey.seed ++
    (addressBytes p .grind).take 10))
    (.append digest.source (.literal
      (List.replicate 8 (0 : UInt8) ++
        [(counter >>> 8).toUInt8,counter.toUInt8])))

theorem sf_grind_origin_sound (k : StatefulSecretKey)
    (past : Trace) (p : Position) (digest : OriginDigest)
    (counter : UInt16) (valid : digest.Valid k past) :
    (sfGrindOrigin k p digest counter).WellFormed past past.length ∧
    (sfGrindOrigin k p digest counter).HasActiveSource k past ∧
    (sfGrindOrigin k p digest counter).eval k past =
      grindInput k.publicKey.seed p digest.value counter := by
  rcases valid with ⟨well,exact,active⟩
  refine ⟨?_,?_,?_⟩
  · simpa [sfGrindOrigin,OriginExpr.WellFormed] using well
  · exact OriginExpr.active_append_right k past _ _
      (OriginExpr.active_append_left k past _ _ active)
  · simp [sfGrindOrigin,OriginExpr.eval,grindInput,exact,List.append_assoc]

def sfGrindOriginQuery (r : Phase) (k : StatefulSecretKey)
    (p : Position) (digest : OriginDigest) (counter : UInt16) :
    OriginQuery Node :=
  .ask r (sfGrindOrigin k p digest counter) fun output =>
    .done (truncate16 output)

theorem sf_grind_origin_query_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (digest : OriginDigest) (counter : UInt16)
    (valid : digest.Valid k past) :
    (sfGrindOriginQuery r k p digest counter).SourceSound k past := by
  obtain ⟨well,active,_⟩ :=
    sf_grind_origin_sound k past p digest counter valid
  exact ⟨well,active,fun _ => trivial⟩

theorem sf_grind_origin_query_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (digest : OriginDigest) (counter : UInt16)
    (valid : digest.Valid k past) :
    (sfGrindOriginQuery r k p digest counter).erase k past =
      grindHash (query r) k.publicKey.seed p digest.value counter := by
  have bytes := (sf_grind_origin_sound k past p digest counter valid).2.2
  change Query.ask r ((sfGrindOrigin k p digest counter).eval k past)
      (fun output => .done (truncate16 output)) =
    Query.ask r (grindInput k.publicKey.seed p digest.value counter)
      (fun output => .done (truncate16 output))
  rw [bytes]

/-- Every failed candidate is retained in the source-aware grinding loop. -/
def sfGrindSearchOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (digest : OriginDigest)
    (start : Nat) : Nat → OriginQuery (Option (UInt16 × List Nat))
  | 0 => .done none
  | n+1 =>
      (sfGrindOriginQuery r k p digest start.toUInt16).bindAt k past
        fun word tr =>
          match wotsDigits word with
          | some ds => .done (some (start.toUInt16,ds))
          | none => sfGrindSearchOriginQuery r k tr p digest (start+1) n

theorem sf_grind_search_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (digest : OriginDigest)
    (start attempts : Nat) (valid : digest.Valid k past) :
    (sfGrindSearchOriginQuery r k past p digest start attempts).SourceSound
      k past := by
  induction attempts generalizing past start with
  | zero => trivial
  | succ n ih =>
      let candidate := sfGrindOriginQuery r k p digest start.toUInt16
      change (candidate.bindAt k past (fun word tr =>
        match wotsDigits word with
        | some ds => .done (some (start.toUInt16,ds))
        | none => sfGrindSearchOriginQuery r k tr p digest (start+1) n)).SourceSound
          k past
      apply OriginQuery.bindAt_sound_reachable k past candidate _
        (sf_grind_origin_query_sound r k past p digest start.toUInt16 valid)
      apply OriginQuery.allDoneAt_mono k past candidate
        (fun _ tr => ∃ suffix, tr = past ++ suffix) _
        (OriginQuery.allDoneAt_extends k past candidate)
      intro word tr ⟨suffix,eq⟩
      cases digits : wotsDigits word with
      | some ds => trivial
      | none =>
          subst tr
          exact ih (past ++ suffix) (start+1)
            (digest.valid_append k past suffix valid)

theorem sf_grind_search_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (digest : OriginDigest)
    (start attempts : Nat) (valid : digest.Valid k past) :
    (sfGrindSearchOriginQuery r k past p digest start attempts).erase k past =
      Oracle.grind (fun j => wotsDigits <$>
        grindHash (query r) k.publicKey.seed p digest.value j)
        start attempts := by
  induction attempts generalizing past start with
  | zero => rfl
  | succ n ih =>
      let candidate := sfGrindOriginQuery r k p digest start.toUInt16
      let follow : Node → Trace → OriginQuery (Option (UInt16 × List Nat)) :=
        fun word tr => match wotsDigits word with
          | some ds => .done (some (start.toUInt16,ds))
          | none => sfGrindSearchOriginQuery r k tr p digest (start+1) n
      let ordinary : Node → Query (Option (UInt16 × List Nat)) :=
        fun word => match wotsDigits word with
          | some ds => pure (some (start.toUInt16,ds))
          | none => Oracle.grind
              (fun j => wotsDigits <$>
                grindHash (query r) k.publicKey.seed p digest.value j)
              (start+1) n
      have back : candidate.AllDoneAt k past
          (fun word tr => ((follow word tr).erase k tr >>=
            fun result => pure (id result)) = ordinary word) := by
        apply OriginQuery.allDoneAt_mono k past candidate
          (fun _ tr => ∃ suffix, tr = past ++ suffix) _
          (OriginQuery.allDoneAt_extends k past candidate)
        intro word tr ⟨suffix,eq⟩
        cases digits : wotsDigits word with
        | some ds =>
            simp [follow,ordinary,digits]
            rfl
        | none =>
            subst tr
            simpa [follow,ordinary,digits] using
              ih (past ++ suffix) (start+1)
                (digest.valid_append k past suffix valid)
      have mapped := OriginQuery.erase_bindAt_map_reachable k past candidate
        follow id ordinary back
      have mapped' : (candidate.bindAt k past follow).erase k past =
          candidate.erase k past >>= ordinary := by simpa using mapped
      change (candidate.bindAt k past follow).erase k past = _
      rw [mapped',sf_grind_origin_query_erases r k past p digest
        start.toUInt16 valid]
      simp [Oracle.grind,ordinary]
      rfl

end Shrincs.Security.ROM.FirstHidden
