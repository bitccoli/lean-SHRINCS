import Proofs.Signing
import Proofs.StatefulCodec
import Proofs.Opening

namespace Shrincs

variable [HashSemantics]

/-- The BIP signer consumes a secret key whose stored FXMSS root agrees with
    its seeds and layout. The stateless root may be any 16 bytes for this theorem. -/
theorem signStateful_verifies (k : StatefulSecretKey) (message ctx sig : Bytes) (q : UInt64)
    (keyValid : k.treeRoot = k.publicKey.sfRoot)
    (signed : signStateful message ctx k q = .ok sig) :
    verifyStateful message sig ctx k.publicKey.bytes = true := by
  unfold signStateful at signed
  cases hb : boundMessage ctx k.publicKey.slRoot message with
  | error e => simp [hb, bind, Except.bind] at signed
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
      | none => simp [p, pk, r, m, Id.run] at hg; simp [hg, throw] at signed
      | some g =>
        obtain ⟨c, ds⟩ := g
        have valid := WotsC.grind_sound hg
        let op := Fxmss.opening k.layout.shape (WotsC.publicLeaf k) pk.seed loc Fxmss.root k.layout.depth
        obtain ⟨path, ho⟩ := Fxmss.selected_opening_exists k.layout (WotsC.publicLeaf k) pk.seed hs
        change op = some path at ho
        have hopen := Fxmss.opening_correct _ _ _ _ _ _ _ ho
        obtain ⟨pathDepth, _, folds⟩ := hopen
        change loc.depth = 0 + path.length at pathDepth
        have recovers := WotsC.recover_signed k loc m valid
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
          dsimp [op, pk] at ho
          dsimp [p, pk, r, m, Id.run] at hg
          simpa only [hg, ho, pure, Except.pure, Except.ok.injEq] using signed
        have ctxOK : ¬ ctx.length > 255 := by
          intro h; simp [boundMessage, h] at hb
        rw [← wire]
        unfold verifyStateful verifyStatefulWith
        simp only [ctxOK, ↓reduceIte, parse_publicKey, parse, hb, Id.run,
          st, bind, pure]
        dsimp only [pk, p, m, r, Id.run] at recovers
        rw [recovers]
        change (rootFromPath evalHash pk.seed p (WotsC.publicLeaf k loc) path).val == pk.sfRoot.val
        rw [Fxmss.wire_fold _ _ _ _ (by rw [posRound]; omega)]
        rw [posRound, folds]
        exact beq_iff_eq.mpr (congrArg Subtype.val keyValid)

theorem signStatefulBytes_verifies (message ctx key sig : Bytes) (counter : Option UInt64)
    (k : StatefulSecretKey) (parsed : StatefulSecretKey.parse key = .ok k)
    (keyValid : k.treeRoot = k.publicKey.sfRoot)
    (signed : signStatefulBytes message ctx key counter = .ok sig) :
    verifyStateful message sig ctx k.publicKey.bytes = true := by
  by_cases hc : ctx.length > 255
  · cases counter <;> simp [signStatefulBytes, hc, bind, Except.bind, throw] at signed
  · cases counter with
    | none => simp [signStatefulBytes, hc, parsed, bind, Except.bind, throw] at signed
    | some q =>
      exact signStateful_verifies k _ _ _ q keyValid
        (by simpa [signStatefulBytes, hc, parsed, bind, Except.bind] using signed)

end Shrincs
