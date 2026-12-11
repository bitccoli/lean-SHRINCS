import Proofs.OriginSignerPrefix

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def sfSignTailOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) (randomizer : Node)
    (choice : Option (UInt16 × List Nat)) : OriginQuery (Except Error Bytes) :=
  match choice with
  | none => .done (.error .wotsCGrindExhausted)
  | some (counter,digits) =>
      (sfOpeningOriginQuery r k past loc Fxmss.root k.layout.depth).bindAt
        k past fun auth tr =>
          match auth with
          | none => .done (.error .invalidFxmssStructure)
          | some path =>
              (sfChainsOriginQuery r k tr loc.position 0 digits).bindAt k tr
                fun chains _ => .done (.ok
                  (StatefulSignature.mk loc.position randomizer counter
                    chains path).bytes)

theorem sf_sign_tail_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) (randomizer : Node)
    (choice : Option (UInt16 × List Nat)) :
    (sfSignTailOriginQuery r k past loc randomizer choice).SourceSound k past := by
  cases choice with
  | none => trivial
  | some pair =>
      obtain ⟨counter,digits⟩ := pair
      apply OriginQuery.bindAt_sound
        (sf_opening_origin_sound r k past loc Fxmss.root k.layout.depth)
      intro auth tr
      cases auth with
      | none => trivial
      | some path =>
          apply OriginQuery.bindAt_sound
            (sf_chains_origin_sound r k tr loc.position 0 digits)
          intro chains tr'
          trivial

def sfSignTailOracle (r : Phase) (k : StatefulSecretKey)
    (loc : Location) (randomizer : Node)
    (choice : Option (UInt16 × List Nat)) : Query (Except Error Bytes) :=
  match choice with
  | none => pure (.error .wotsCGrindExhausted)
  | some (counter,digits) => do
      let some auth ← Oracle.fxOpening (query r) k loc Fxmss.root k.layout.depth
        | return .error .invalidFxmssStructure
      let chains ← Oracle.chains (Oracle.sfSecret (query r) k loc.position)
        (Oracle.sfStep (query r) k.publicKey.seed loc.position) 0 digits
      return .ok (StatefulSignature.mk loc.position randomizer counter
        chains auth).bytes

theorem sf_sign_tail_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) (randomizer : Node)
    (choice : Option (UInt16 × List Nat)) :
    (sfSignTailOriginQuery r k past loc randomizer choice).erase k past =
      sfSignTailOracle r k loc randomizer choice := by
  cases choice with
  | none => rfl
  | some pair =>
      obtain ⟨counter,digits⟩ := pair
      let openingQ := sfOpeningOriginQuery r k past loc Fxmss.root
        k.layout.depth
      let ordinary : Option (List Node) → Query (Except Error Bytes) :=
        fun auth => match auth with
          | none => pure (.error .invalidFxmssStructure)
          | some path =>
              Oracle.chains (Oracle.sfSecret (query r) k loc.position)
                (Oracle.sfStep (query r) k.publicKey.seed loc.position)
                0 digits >>= fun chains =>
                  pure (.ok (StatefulSignature.mk loc.position randomizer
                    counter chains path).bytes)
      have back (auth : Option (List Node)) (tr : Trace) :
          ((match auth with
            | none => OriginQuery.done (Except.error Error.invalidFxmssStructure)
            | some path =>
                (sfChainsOriginQuery r k tr loc.position 0 digits).bindAt
                  k tr fun chains _ => .done (Except.ok
                    (StatefulSignature.mk loc.position randomizer counter
                      chains path).bytes)).erase k tr) = ordinary auth := by
        cases auth with
        | none => rfl
        | some path =>
            let chainQ := sfChainsOriginQuery r k tr loc.position 0 digits
            let next : List Node → Trace → OriginQuery (Except Error Bytes) :=
              fun chains _ => .done (.ok
                (StatefulSignature.mk loc.position randomizer counter
                  chains path).bytes)
            let final : List Node → Query (Except Error Bytes) :=
              fun chains => pure (.ok
                (StatefulSignature.mk loc.position randomizer counter
                  chains path).bytes)
            have step : (chainQ.bindAt k tr next).erase k tr =
                chainQ.erase k tr >>= final :=
              OriginQuery.erase_bindAt k tr chainQ next final
                (by intro chains tr'; rfl)
            change (chainQ.bindAt k tr next).erase k tr = ordinary (some path)
            rw [step]
            rw [sf_chains_origin_erases]
      simp only [sfSignTailOriginQuery]
      change (openingQ.bindAt k past (fun auth tr => match auth with
        | none => .done (Except.error Error.invalidFxmssStructure)
        | some path =>
            (sfChainsOriginQuery r k tr loc.position 0 digits).bindAt k tr
              fun chains _ => .done (Except.ok
                (StatefulSignature.mk loc.position randomizer counter
                  chains path).bytes))).erase k past = _
      rw [OriginQuery.erase_bindAt k past openingQ _ ordinary back]
      rw [sf_opening_origin_erases]
      simp [sfSignTailOracle,ordinary]
      apply congrArg (fun f : Option (List Node) →
        Query (Except Error Bytes) =>
          Oracle.fxOpening (query r) k loc Fxmss.root k.layout.depth >>= f)
      funext auth
      cases auth <;> rfl

def sfSignAfterMsgOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) (randomizer : Node)
    (digest : OriginDigest) : OriginQuery (Except Error Bytes) :=
  (sfGrindSearchOriginQuery r k past loc.position digest 0 65536).bindAt
    k past fun choice tr =>
      sfSignTailOriginQuery r k tr loc randomizer choice

def sfSignAfterMsgOracle (r : Phase) (k : StatefulSecretKey)
    (loc : Location) (randomizer : Node) (digest : Digest) :
    Query (Except Error Bytes) :=
  Oracle.grind (fun j => wotsDigits <$>
    grindHash (query r) k.publicKey.seed loc.position digest j) 0 65536 >>=
      sfSignTailOracle r k loc randomizer

theorem sf_sign_after_msg_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) (randomizer : Node)
    (digest : OriginDigest) (valid : digest.Valid k past) :
    (sfSignAfterMsgOriginQuery r k past loc randomizer digest).SourceSound
      k past := by
  apply OriginQuery.bindAt_sound
    (sf_grind_search_origin_sound r k past loc.position digest 0 65536 valid)
  intro choice tr
  exact sf_sign_tail_origin_sound r k tr loc randomizer choice

theorem sf_sign_after_msg_origin_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (loc : Location)
    (randomizer : Node) (digest : OriginDigest)
    (valid : digest.Valid k past) :
    (sfSignAfterMsgOriginQuery r k past loc randomizer digest).erase
      k past = sfSignAfterMsgOracle r k loc randomizer digest.value := by
  let grindQ := sfGrindSearchOriginQuery r k past loc.position
    digest 0 65536
  change (grindQ.bindAt k past (fun choice tr =>
    sfSignTailOriginQuery r k tr loc randomizer choice)).erase k past = _
  rw [OriginQuery.erase_bindAt k past grindQ
    (fun choice tr => sfSignTailOriginQuery r k tr loc randomizer choice)
    (sfSignTailOracle r k loc randomizer)
    (fun choice tr => sf_sign_tail_origin_erases r k tr loc randomizer choice)]
  rw [sf_grind_search_origin_erases r k past loc.position digest 0 65536 valid]
  rfl

def sfSignAfterRandomizerOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) (bound : Bytes)
    (randomizer : OriginNode) : OriginQuery (Except Error Bytes) :=
  (sfMessageOriginQuery r k past randomizer loc.position bound).bindAt
    k past fun digest tr =>
      sfSignAfterMsgOriginQuery r k tr loc randomizer.value digest

def sfSignAfterRandomizerOracle (r : Phase) (k : StatefulSecretKey)
    (loc : Location) (bound : Bytes) (randomizer : Node) :
    Query (Except Error Bytes) :=
  messageHash (query r) randomizer k.publicKey.seed k.publicKey.sfRoot
    loc.position bound >>=
      sfSignAfterMsgOracle r k loc randomizer

theorem sf_sign_after_randomizer_origin_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (loc : Location)
    (bound : Bytes) (randomizer : OriginNode)
    (valid : randomizer.Valid k past) :
    (sfSignAfterRandomizerOriginQuery r k past loc bound randomizer).SourceSound
      k past := by
  let msgQ := sfMessageOriginQuery r k past randomizer loc.position bound
  apply OriginQuery.bindAt_sound_reachable k past msgQ _
    (sf_message_origin_sound r k past randomizer loc.position bound valid)
  apply OriginQuery.allDoneAt_mono k past msgQ
    (fun digest tr => digest.Valid k tr) _
    (sf_message_origin_allDone r k past randomizer loc.position bound)
  intro digest tr digestValid
  exact sf_sign_after_msg_origin_sound r k tr loc randomizer.value
    digest digestValid

theorem sf_sign_after_randomizer_origin_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (loc : Location)
    (bound : Bytes) (randomizer : OriginNode)
    (valid : randomizer.Valid k past) :
    (sfSignAfterRandomizerOriginQuery r k past loc bound randomizer).erase
      k past = sfSignAfterRandomizerOracle r k loc bound randomizer.value := by
  let msgQ := sfMessageOriginQuery r k past randomizer loc.position bound
  let ordinary : OriginDigest → Query (Except Error Bytes) :=
    fun digest => sfSignAfterMsgOracle r k loc randomizer.value digest.value
  have back : msgQ.AllDoneAt k past
      (fun digest tr =>
        ((sfSignAfterMsgOriginQuery r k tr loc randomizer.value digest).erase
          k tr >>= fun result => pure (id result)) = ordinary digest) := by
    apply OriginQuery.allDoneAt_mono k past msgQ
      (fun digest tr => digest.Valid k tr) _
      (sf_message_origin_allDone r k past randomizer loc.position bound)
    intro digest tr digestValid
    simpa using sf_sign_after_msg_origin_erases r k tr loc
      randomizer.value digest digestValid
  have mapped := OriginQuery.erase_bindAt_map_reachable k past msgQ
    (fun digest tr =>
      sfSignAfterMsgOriginQuery r k tr loc randomizer.value digest)
    id ordinary back
  have mapped' :
      (msgQ.bindAt k past (fun digest tr =>
        sfSignAfterMsgOriginQuery r k tr loc randomizer.value digest)).erase
          k past = msgQ.erase k past >>= ordinary := by simpa using mapped
  change (msgQ.bindAt k past (fun digest tr =>
    sfSignAfterMsgOriginQuery r k tr loc randomizer.value digest)).erase
      k past = _
  rw [mapped']
  have mapBind : (msgQ.erase k past >>= ordinary) =
      ((msgQ.erase k past >>= fun digest => pure digest.value) >>=
        sfSignAfterMsgOracle r k loc randomizer.value) := by simp [ordinary]
  rw [mapBind,sf_message_origin_erases r k past randomizer loc.position bound
    valid]
  rfl

def sfSignOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) (bound : Bytes) :
    OriginQuery (Except Error Bytes) :=
  (hmacNodeOriginQuery r k past
    (k.publicKey.seed.val ++ loc.position.bytes ++ bound)).bindAt k past
      fun randomizer tr =>
        sfSignAfterRandomizerOriginQuery r k tr loc bound randomizer

theorem sf_sign_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) (bound : Bytes) :
    (sfSignOriginQuery r k past loc bound).SourceSound k past := by
  let hmacQ := hmacNodeOriginQuery r k past
    (k.publicKey.seed.val ++ loc.position.bytes ++ bound)
  apply OriginQuery.bindAt_sound_reachable k past hmacQ _
    (hmac_node_origin_sound r k past _)
  apply OriginQuery.allDoneAt_mono k past hmacQ
    (fun randomizer tr => randomizer.Valid k tr) _
    (hmac_node_origin_allDone r k past _)
  intro randomizer tr valid
  exact sf_sign_after_randomizer_origin_sound r k tr loc bound randomizer
    valid

theorem sf_sign_origin_erases_to_components (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (loc : Location)
    (bound : Bytes) :
    (sfSignOriginQuery r k past loc bound).erase k past =
      Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 255)
        (k.publicKey.seed.val ++ loc.position.bytes ++ bound) >>=
        sfSignAfterRandomizerOracle r k loc bound := by
  let hmacQ := hmacNodeOriginQuery r k past
    (k.publicKey.seed.val ++ loc.position.bytes ++ bound)
  let ordinary : OriginNode → Query (Except Error Bytes) :=
    fun randomizer =>
      sfSignAfterRandomizerOracle r k loc bound randomizer.value
  have back : hmacQ.AllDoneAt k past
      (fun randomizer tr =>
        ((sfSignAfterRandomizerOriginQuery r k tr loc bound randomizer).erase
          k tr >>= fun result => pure (id result)) = ordinary randomizer) := by
    apply OriginQuery.allDoneAt_mono k past hmacQ
      (fun randomizer tr => randomizer.Valid k tr) _
      (hmac_node_origin_allDone r k past _)
    intro randomizer tr valid
    simpa using sf_sign_after_randomizer_origin_erases r k tr loc bound
      randomizer valid
  have mapped := OriginQuery.erase_bindAt_map_reachable k past hmacQ
    (fun randomizer tr =>
      sfSignAfterRandomizerOriginQuery r k tr loc bound randomizer)
    id ordinary back
  have mapped' :
      (hmacQ.bindAt k past (fun randomizer tr =>
        sfSignAfterRandomizerOriginQuery r k tr loc bound randomizer)).erase
          k past = hmacQ.erase k past >>= ordinary := by simpa using mapped
  change (hmacQ.bindAt k past (fun randomizer tr =>
    sfSignAfterRandomizerOriginQuery r k tr loc bound randomizer)).erase
      k past = _
  rw [mapped']
  have mapBind : (hmacQ.erase k past >>= ordinary) =
      ((hmacQ.erase k past >>= fun randomizer => pure randomizer.value) >>=
        sfSignAfterRandomizerOracle r k loc bound) := by simp [ordinary]
  rw [mapBind,hmac_node_origin_erases]

theorem sf_sign_oracle_decompose (r : Phase) (k : StatefulSecretKey)
    (loc : Location) (bound : Bytes) :
    (Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 255)
      (k.publicKey.seed.val ++ loc.position.bytes ++ bound) >>=
        sfSignAfterRandomizerOracle r k loc bound) =
      Oracle.sfSign (query r) k loc bound := by
  unfold Oracle.sfSign
  apply congrArg (fun f : Node → Query (Except Error Bytes) =>
    Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 255)
      (k.publicKey.seed.val ++ loc.position.bytes ++ bound) >>= f)
  funext randomizer
  change (messageHash (query r) randomizer k.publicKey.seed
      k.publicKey.sfRoot loc.position bound >>=
        fun msg => Oracle.grind (fun j => wotsDigits <$>
          grindHash (query r) k.publicKey.seed loc.position msg j) 0 65536 >>=
            sfSignTailOracle r k loc randomizer) = _
  apply congrArg (fun f : Digest → Query (Except Error Bytes) =>
    messageHash (query r) randomizer k.publicKey.seed
      k.publicKey.sfRoot loc.position bound >>= f)
  funext msg
  apply congrArg (fun f : Option (UInt16 × List Nat) →
      Query (Except Error Bytes) =>
    Oracle.grind (fun j => wotsDigits <$>
      grindHash (query r) k.publicKey.seed loc.position msg j) 0 65536 >>= f)
  funext choice
  cases choice with
  | none => rfl
  | some pair =>
      obtain ⟨counter,digits⟩ := pair
      change sfSignTailOracle r k loc randomizer (some (counter,digits)) = _
      simp only [sfSignTailOracle]
      apply congrArg (fun f : Option (List Node) → Query (Except Error Bytes) =>
        Oracle.fxOpening (query r) k loc Fxmss.root k.layout.depth >>= f)
      funext auth
      cases auth <;> rfl

theorem sf_sign_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) (bound : Bytes) :
    (sfSignOriginQuery r k past loc bound).erase k past =
      Oracle.sfSign (query r) k loc bound := by
  rw [sf_sign_origin_erases_to_components,sf_sign_oracle_decompose]

end Shrincs.Security.ROM.FirstHidden
