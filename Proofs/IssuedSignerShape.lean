import Proofs.IssuedVerify

namespace Shrincs.Security

variable [HashSemantics]

theorem signStateful_parsed_position
    (k : StatefulSecretKey) (message ctx sig : Bytes) (q : UInt64)
    (signed : signStateful message ctx k q = .ok sig) :
    ∃ loc s, k.layout.select q.toNat = some loc ∧
      parseStateful sig = some s ∧
      decodeSignature sig = some (.stateful s) ∧
      s.position = loc.position := by
  unfold signStateful at signed
  cases hb : boundMessage ctx k.publicKey.slRoot message with
  | error err => simp [hb, bind, Except.bind] at signed
  | ok framed =>
      rw [hb] at signed
      cases hs : k.layout.select q.toNat with
      | none => simp [hs, bind, Except.bind, throw] at signed
      | some loc =>
          simp only [bind, Except.bind, hs] at signed
          unfold signAt at signed
          let p := loc.position
          let pk := k.publicKey
          let r := k.randomizer p framed
          let m := Id.run (messageHash evalHash r pk.seed pk.sfRoot p framed)
          cases hg : WotsC.grind (WotsC.digitsAt pk.seed p m) 0 65536 with
          | none => simp [p,pk,r,m,Id.run] at hg; simp [hg,throw] at signed
          | some g =>
              obtain ⟨c,ds⟩ := g
              have valid := WotsC.grind_sound hg
              let op := Fxmss.opening k.layout.shape (WotsC.publicLeaf k)
                pk.seed loc Fxmss.root k.layout.depth
              obtain ⟨path,ho⟩ := Fxmss.selected_opening_exists
                k.layout (WotsC.publicLeaf k) pk.seed hs
              change op = some path at ho
              have hopen := Fxmss.opening_correct _ _ _ _ _ _ _ ho
              obtain ⟨pathDepth,_,_⟩ := hopen
              change loc.depth = 0 + path.length at pathDepth
              have lengthDs := (WotsC.digit_facts valid).1
              have bounds := k.layout.select_bounds hs
              have posRound := k.layout.selected_location hs
              have indexRound := congrArg Location.index posRound
              change p.index.toNat = loc.index at indexRound
              let st := StatefulSignature.mk p r c (WotsC.chains k p 0 ds) path
              have parse : parseStateful st.bytes = some st := by
                apply parse_written
                · exact posRound ▸ bounds.1
                · change p.index.toNat < 2^p.location.depth
                  rw [indexRound]; exact posRound ▸ bounds.2.2.1
                · simpa [st] using lengthDs
                · change path.length = loc.position.location.depth
                  rw [posRound]; omega
              have wire : st.bytes = sig := by
                dsimp [op,pk] at ho
                dsimp [p,pk,r,m,Id.run] at hg
                simpa only [hg,ho,pure,Except.pure,Except.ok.injEq] using signed
              have wellformed : (Signature.stateful st).WellFormed := by
                exact ⟨posRound ▸ bounds.1,
                  by rw [indexRound]; exact posRound ▸ bounds.2.2.1,
                  by simpa [st,Params.chainCount] using lengthDs,
                  by change path.length = loc.position.location.depth
                     rw [posRound]; omega⟩
              have decoded := decode_encode (.stateful st) wellformed
              exact ⟨loc,st,rfl,wire ▸ parse,wire ▸ decoded,rfl⟩

/-- Separate an actual successful combined-signer response into the selected
    stateful arm or the exact stateless signature object returned by `sign`. -/
theorem signer_result_shape (k : StatefulSecretKey) (z : Triple)
    (counter : Option UInt64) (randomness : Option Node)
    (signed : Shrincs.sign z.message z.context k.bytes counter randomness =
      .ok z.signature) :
    (∃ (q : UInt64),
      counter.filter (fun q => (k.layout.select q.toNat).isSome) = some q ∧
      signStateful z.message z.context k q = .ok z.signature) ∨
    (∃ (framed : Bytes),
      counter.filter (fun q => (k.layout.select q.toNat).isSome) = none ∧
      boundMessage z.context k.publicKey.sfRoot z.message = .ok framed ∧
      z.signature = (Stateless.sign k framed randomness).bytes) := by
  by_cases context : z.context.length > 255
  · simp [Shrincs.sign,context,bind,Except.bind,throw] at signed
  · simp only [Shrincs.sign,context,↓reduceIte,bind,Except.bind,
      Shrincs.parse_secretKey] at signed
    cases selected : counter.filter (fun q =>
        (k.layout.select q.toNat).isSome) with
    | some q =>
        left
        simp only [selected] at signed
        exact ⟨q,rfl,signed⟩
    | none =>
        right
        simp only [selected] at signed
        cases framed : boundMessage z.context k.publicKey.sfRoot z.message with
        | error err => simp [framed] at signed
        | ok message =>
            simp only [framed,pure,Except.pure,Except.ok.injEq] at signed
            exact ⟨message,rfl,rfl,signed.symm⟩

theorem issued_signer_shape (k : StatefulSecretKey) (z : Triple)
    (origin : IssuedFromSigner k z) :
    (∃ (q : UInt64),
      signStateful z.message z.context k q = .ok z.signature) ∨
    (∃ (randomness : Option Node) (framed : Bytes),
      boundMessage z.context k.publicKey.sfRoot z.message = .ok framed ∧
      z.signature = (Stateless.sign k framed randomness).bytes) := by
  obtain ⟨counter,randomness,signed⟩ := origin
  rcases signer_result_shape k z counter randomness signed with
    ⟨q,_,signedSf⟩ | ⟨framed,_,frame,wire⟩
  · exact Or.inl ⟨q,signedSf⟩
  · exact Or.inr ⟨randomness,framed,frame,wire⟩

def sfPosition? (z : Triple) : Option Position :=
  match decodeSignature z.signature with
  | some (.stateful s) => some s.position
  | _ => none

theorem signer_none_no_sf (k : StatefulSecretKey) (z : Triple)
    (randomness : Option Node)
    (signed : Shrincs.sign z.message z.context k.bytes none randomness =
      .ok z.signature) : sfPosition? z = none := by
  rcases signer_result_shape k z none randomness signed with
    ⟨q,selected,_⟩ | ⟨framed,_,_,wire⟩
  · simp at selected
  · have decoded := decode_encode
      (.stateless (Stateless.sign k framed randomness)) trivial
    change decodeSignature (Stateless.sign k framed randomness).bytes =
      some (.stateless (Stateless.sign k framed randomness)) at decoded
    unfold sfPosition?
    rw [wire,decoded]

theorem signer_some_sf_position (k : StatefulSecretKey) (z : Triple)
    (q : UInt64) (randomness : Option Node) (loc : Location)
    (usable : k.layout.select q.toNat = some loc)
    (signed : Shrincs.sign z.message z.context k.bytes (some q) randomness =
      .ok z.signature) : sfPosition? z = some loc.position := by
  have filtered : (some q).filter
      (fun q => (k.layout.select q.toNat).isSome) = some q := by
    simp [usable]
  rcases signer_result_shape k z (some q) randomness signed with
    ⟨q',selected,source⟩ | ⟨_,selected,_,_⟩
  · rw [filtered] at selected
    cases Option.some.inj selected
    obtain ⟨loc',s,selectedLoc,_,decoded,same⟩ :=
      signStateful_parsed_position k z.message z.context z.signature q source
    rw [usable] at selectedLoc
    cases Option.some.inj selectedLoc
    simp [sfPosition?,decoded,same]
  · rw [filtered] at selected
    cases selected

/-- An honestly issued stateful signature's parsed leaf is the selected
    reservation leaf. The stateless arm has no stateful position. -/
theorem issued_sf_position_selected
    (k : StatefulSecretKey) (z : Triple)
    (origin : IssuedFromSigner k z)
    {p : Position} (position : sfPosition? z = some p) :
    ∃ (q : UInt64) (loc : Location), k.layout.select q.toNat = some loc ∧
      loc.position = p := by
  rcases issued_signer_shape k z origin with
    ⟨q,signed⟩ | ⟨randomness,framed,_,wire⟩
  · obtain ⟨loc,s,selectedLoc,_,decoded,same⟩ :=
      signStateful_parsed_position k z.message z.context z.signature q signed
    have pEq : s.position = p := by
      simpa only [sfPosition?,decoded,Option.some.injEq] using position
    exact ⟨q,loc,selectedLoc,same.symm.trans pEq⟩
  · have decoded := decode_encode
      (.stateless (Stateless.sign k framed randomness)) trivial
    unfold sfPosition? at position
    rw [wire] at position
    change decodeSignature (Stateless.sign k framed randomness).bytes =
      some (.stateless (Stateless.sign k framed randomness)) at decoded
    rw [decoded] at position
    cases position

theorem issued_stateless_exact
    (k : StatefulSecretKey) (z : Triple)
    (origin : IssuedFromSigner k z)
    (s : Stateless.Signature)
    (decoded : decodeSignature z.signature = some (.stateless s)) :
    ∃ framed randomness,
      boundMessage z.context k.publicKey.sfRoot z.message = .ok framed ∧
      s = Stateless.sign k framed randomness := by
  rcases issued_signer_shape k z origin with
    ⟨q,signed⟩ | ⟨randomness,framed,frame,wire⟩
  · obtain ⟨_,sig,_,_,stateful,_⟩ :=
      signStateful_parsed_position k z.message z.context z.signature q signed
    rw [stateful] at decoded
    cases decoded
  · have parsed := decode_encode
      (.stateless (Stateless.sign k framed randomness)) trivial
    change decodeSignature (Stateless.sign k framed randomness).bytes =
      some (.stateless (Stateless.sign k framed randomness)) at parsed
    rw [wire,parsed] at decoded
    have equal := Signature.stateless.inj (Option.some.inj decoded.symm)
    exact ⟨framed,randomness,frame,equal⟩

end Shrincs.Security
