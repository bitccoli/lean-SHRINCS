import Proofs.AdaptiveSignCoupling

namespace Shrincs.Security.ROM.FirstHidden
open Shared Oracle

private def hmacInnerInput (key input : Bytes) : Bytes :=
  key.map (· ^^^ 0x36) ++ input

private def hmacOuterInput (key : Bytes) (inner : Digest) : Bytes :=
  key.map (· ^^^ 0x5c) ++ inner.val

private theorem sample_hmac_of_answers (key input : Bytes)
    {s mid last : Table} {d₁ d₂ : Digest}
    (inner : s.answer (hmacInnerInput key input) = some (d₁,mid))
    (outer : mid.answer (hmacOuterInput key d₁) = some (d₂,last)) :
    (hmac (query .signing) key input).sample s =
      some (truncate16 d₂,
        [⟨.signing,hmacInnerInput key input,d₁⟩,
         ⟨.signing,hmacOuterInput key d₁,d₂⟩],last) := by
  unfold hmac
  rw [sample_bind_trace]
  have first : (query .signing (hmacInnerInput key input)).sample s =
      some (d₁,[⟨.signing,hmacInnerInput key input,d₁⟩],mid) := by
    simp [query,Query.sample,inner]
  have second : (truncate16 <$> query .signing (hmacOuterInput key d₁)).sample mid =
      some (truncate16 d₂,[⟨.signing,hmacOuterInput key d₁,d₂⟩],last) := by
    change ((query .signing (hmacOuterInput key d₁) >>= fun d =>
      pure (truncate16 d)) : Query Node).sample mid = _
    rw [sample_bind_trace]
    have pureSample : (pure (truncate16 d₂) : Query Node).sample last =
        some (truncate16 d₂,[],last) := rfl
    simp [query,Query.sample,outer,pureSample]
  change (do
      let (value,front,middle) ← (query .signing (hmacInnerInput key input)).sample s
      let (result,back,last) ←
        (truncate16 <$> query .signing (hmacOuterInput key value)).sample middle
      pure (result,front ++ back,last)) = _
  simp [first,second]

private theorem joint_hmac_of_answers (release : Disclosure) (key input : Bytes)
    {s mid last : Table} {past : Trace} {d₁ d₂ : Digest}
    (inner : s.answer (hmacInnerInput key input) = some (d₁,mid))
    (outer : mid.answer (hmacOuterInput key d₁) = some (d₂,last))
    (noReuseInner : prequeryReuse past .signing (hmacInnerInput key input) = false)
    (noReuseOuter : prequeryReuse
      (⟨.signing,hmacInnerInput key input,d₁⟩::past) .signing
      (hmacOuterInput key d₁) = false) :
    jointStopped release (hmac (query .signing) key input) s past =
      .done (truncate16 d₂)
        (⟨.signing,hmacOuterInput key d₁,d₂⟩ ::
         ⟨.signing,hmacInnerInput key input,d₁⟩ :: past) := by
  have firstSample : (query .signing (hmacInnerInput key input)).sample s =
      some (d₁,[⟨.signing,hmacInnerInput key input,d₁⟩],mid) := by
    simp [query,Query.sample,inner]
  have firstStop : jointStopped release
      (query .signing (hmacInnerInput key input)) s past =
      .done d₁ (⟨.signing,hmacInnerInput key input,d₁⟩::past) := by
    simp [query,jointStopped,hidden,ordinary,noReuseInner,inner]
  unfold hmac
  change jointStopped release
    (query .signing (hmacInnerInput key input) >>= fun d =>
      truncate16 <$> query .signing (hmacOuterInput key d)) s past = _
  rw [joint_bind_done release _ _ _ _ _ _ _ firstSample (by
    simpa only [List.reverse_singleton,List.singleton_append] using firstStop)]
  have secondSample : (query .signing (hmacOuterInput key d₁)).sample mid =
      some (d₂,[⟨.signing,hmacOuterInput key d₁,d₂⟩],last) := by
    simp [query,Query.sample,outer]
  have secondStop : jointStopped release
      (query .signing (hmacOuterInput key d₁)) mid
      (⟨.signing,hmacInnerInput key input,d₁⟩::past) =
      .done d₂ (⟨.signing,hmacOuterInput key d₁,d₂⟩ ::
        ⟨.signing,hmacInnerInput key input,d₁⟩::past) := by
    simp [query,jointStopped,hidden,ordinary,noReuseOuter,outer]
  change jointStopped release
    (query .signing (hmacOuterInput key d₁) >>= fun d => pure (truncate16 d))
    mid (⟨.signing,hmacInnerInput key input,d₁⟩::past) = _
  rw [joint_bind_done release _ _ _ _ _ _ _ secondSample (by
    simpa only [List.reverse_singleton,List.singleton_append] using secondStop)]
  rfl

/-- The two HMAC hash calls couple under private-seed resampling when both
    sides miss their caches. Earlier public prequeries and private cache reuse
    are kept as explicit branch conditions for the adaptive game. -/
theorem hmac_two_fresh_seed_pair {forbidden : List Bytes}
    {sL sR : Table} {pastL pastR : Trace}
    (related : SignRel forbidden sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (keyL keyR input : Bytes) (d₁ d₂ : Digest) (rest : List Digest)
    (fresh : sL.fresh = d₁ :: d₂ :: rest)
    (missInnerL : sL.answers.lookup (hmacInnerInput keyL input) = none)
    (missInnerR : sR.answers.lookup (hmacInnerInput keyR input) = none)
    (missOuterL : ((hmacInnerInput keyL input,d₁)::sL.answers).lookup
      (hmacOuterInput keyL d₁) = none)
    (missOuterR : ((hmacInnerInput keyR input,d₁)::sR.answers).lookup
      (hmacOuterInput keyR d₁) = none) :
    ∃ nextL nextR,
      (hmac (query .signing) keyL input).sample sL =
        some (truncate16 d₂,
          [⟨.signing,hmacInnerInput keyL input,d₁⟩,
           ⟨.signing,hmacOuterInput keyL d₁,d₂⟩],nextL) ∧
      (hmac (query .signing) keyR input).sample sR =
        some (truncate16 d₂,
          [⟨.signing,hmacInnerInput keyR input,d₁⟩,
           ⟨.signing,hmacOuterInput keyR d₁,d₂⟩],nextR) ∧
      jointStopped releaseL (hmac (query .signing) keyL input) sL pastL =
        .done (truncate16 d₂)
          (⟨.signing,hmacOuterInput keyL d₁,d₂⟩ ::
           ⟨.signing,hmacInnerInput keyL input,d₁⟩ :: pastL) ∧
      jointStopped releaseR (hmac (query .signing) keyR input) sR pastR =
        .done (truncate16 d₂)
          (⟨.signing,hmacOuterInput keyR d₁,d₂⟩ ::
           ⟨.signing,hmacInnerInput keyR input,d₁⟩ :: pastR) ∧
      SignRel
        (hmacOuterInput keyL d₁ :: hmacOuterInput keyR d₁ ::
          hmacInnerInput keyL input :: hmacInnerInput keyR input :: forbidden)
        nextL nextR
        (⟨.signing,hmacOuterInput keyL d₁,d₂⟩ ::
          ⟨.signing,hmacInnerInput keyL input,d₁⟩ :: pastL)
        (⟨.signing,hmacOuterInput keyR d₁,d₂⟩ ::
          ⟨.signing,hmacInnerInput keyR input,d₁⟩ :: pastR) := by
  obtain ⟨midL,midR,answerInnerL,answerInnerR,firstRel⟩ :=
    related.private_fresh_pair .signing rfl
      (hmacInnerInput keyL input) (hmacInnerInput keyR input)
      d₁ (d₂::rest) missInnerL missInnerR fresh
  have midLShape : midL = ⟨(hmacInnerInput keyL input,d₁)::sL.answers,d₂::rest⟩ := by
    simp [Table.answer,missInnerL,fresh] at answerInnerL
    exact answerInnerL.symm
  have midRShape : midR = ⟨(hmacInnerInput keyR input,d₁)::sR.answers,d₂::rest⟩ := by
    have freshR : sR.fresh = d₁ :: d₂ :: rest := related.away.fresh.symm.trans fresh
    simp [Table.answer,missInnerR,freshR] at answerInnerR
    exact answerInnerR.symm
  have outerMissL : midL.answers.lookup (hmacOuterInput keyL d₁) = none := by
    simpa [midLShape] using missOuterL
  have outerMissR : midR.answers.lookup (hmacOuterInput keyR d₁) = none := by
    simpa [midRShape] using missOuterR
  obtain ⟨nextL,nextR,answerOuterL,answerOuterR,lastRel⟩ :=
    firstRel.private_fresh_pair .signing rfl
      (hmacOuterInput keyL d₁) (hmacOuterInput keyR d₁)
      d₂ rest outerMissL outerMissR (by simp [midLShape])
  have noReuseInnerL := related.no_reuse_of_missL .signing missInnerL
  have noReuseInnerR := related.no_reuse_of_missR .signing missInnerR
  have noReuseOuterL := firstRel.no_reuse_of_missL .signing outerMissL
  have noReuseOuterR := firstRel.no_reuse_of_missR .signing outerMissR
  refine ⟨nextL,nextR,?_,?_,?_,?_,lastRel⟩
  · exact sample_hmac_of_answers keyL input answerInnerL answerOuterL
  · exact sample_hmac_of_answers keyR input answerInnerR answerOuterR
  · exact joint_hmac_of_answers releaseL keyL input
      answerInnerL answerOuterL noReuseInnerL noReuseOuterL
  · exact joint_hmac_of_answers releaseR keyR input
      answerInnerR answerOuterR noReuseInnerR noReuseOuterR

end Shrincs.Security.ROM.FirstHidden
