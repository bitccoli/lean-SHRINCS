import Proofs.FreshStatefulPhaseA
import Proofs.IssuedSignerShape

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

/-- Once the combined signing command selects a stateful leaf and accepts the
    framed message, its audited raw inputs are exactly those of `sfSign`. -/
theorem selected_sign_inputs [HashSemantics]
    (k : StatefulSecretKey) (msg ctx : Bytes)
    (counter : Option UInt64) (rand : Option Node)
    (loc : Location) (f : Bytes)
    (short : ¬ ctx.length > 255)
    (selected : counter.bind (fun q => k.layout.select q.toNat) = some loc)
    (framed : boundMessage ctx k.publicKey.slRoot msg = .ok f) :
    inputs evalHash (Oracle.sign (query .signing) msg ctx k counter rand) =
      inputs evalHash (Oracle.sfSign (query .signing) k loc f) := by
  simp only [Oracle.sign, short, ↓reduceIte, selected, framed,
    inputs_bind, inputs, Query.audit, List.nil_append]

private theorem signed_stateful_framed [HashSemantics]
    (k : StatefulSecretKey) (msg ctx wire : Bytes) (q : UInt64)
    (signed : signStateful msg ctx k q = .ok wire) :
    ∃ f, boundMessage ctx k.publicKey.slRoot msg = .ok f := by
  cases framed : boundMessage ctx k.publicKey.slRoot msg with
  | error err => simp [signStateful,framed,bind,Except.bind] at signed
  | ok f => exact ⟨f,rfl⟩

/-- A successful stateful wire response forces the audited combined signer
    through the selected stateful arm, with no assumption on randomizer. -/
theorem successful_stateful_dispatch [HashSemantics]
    (k : StatefulSecretKey) (msg ctx : Bytes)
    (counter : Option UInt64) (rand : Option Node) (wire : Bytes)
    (signed : (Oracle.sign (query .signing) msg ctx k counter rand).read evalHash =
      .ok wire)
    (tag : wire.head? ≠ some 255) :
    ∃ loc f,
      counter.bind (fun q => k.layout.select q.toNat) = some loc ∧
      boundMessage ctx k.publicKey.slRoot msg = .ok f ∧
      inputs evalHash (Oracle.sign (query .signing) msg ctx k counter rand) =
        inputs evalHash (Oracle.sfSign (query .signing) k loc f) := by
  have signed' : Shrincs.sign msg ctx k.bytes counter rand = .ok wire := by
    simpa only [Shared.read_sign,Oracle.sign_sha256] using signed
  rcases signer_result_shape k ⟨ctx,msg,wire⟩ counter rand signed' with
    ⟨q,filtered,signedSf⟩ | ⟨f,_,_,wireEq⟩
  · have counterEq : counter = some q := by
      cases counter with
      | none => simp at filtered
      | some q' =>
          simp only [Option.filter_some] at filtered
          split at filtered <;> simp_all
    have selectedQ : (k.layout.select q.toNat).isSome = true := by
      rw [counterEq] at filtered
      simpa using filtered
    obtain ⟨loc,selectedLoc⟩ := Option.isSome_iff_exists.mp selectedQ
    obtain ⟨f,framed⟩ := signed_stateful_framed k msg ctx wire q signedSf
    have short : ¬ ctx.length > 255 := by
      intro bad
      simp [Shrincs.sign,bad,bind,Except.bind,throw] at signed'
    have selected : counter.bind (fun q => k.layout.select q.toNat) = some loc := by
      simp [counterEq,selectedLoc]
    exact ⟨loc,f,selected,framed,
      selected_sign_inputs k msg ctx counter rand loc f short selected framed⟩
  · have head : wire.head? = some 255 := by
      change wire = (Stateless.sign k f rand).bytes at wireEq
      rw [wireEq]
      rfl
    exact False.elim (tag head)

/-- Every successful BXMSS stateful invocation is excluded as a fresh eligible
    operand source, even when the existential signer origin chose a different
    counter from the one recorded by the wallet. -/
theorem eligible_not_bx_dispatch [HashSemantics]
    (sk prf seed : Node) (layout : Layout) (k : StatefulSecretKey)
    (hsk : k.skSeed = sk) (hlay : k.layout = layout)
    (hseed : k.publicKey.seed = seed) (shape : k.layout.shape = .bx)
    (msg ctx : Bytes) (counter : Option UInt64) (rand : Option Node)
    (wire : Bytes)
    (signed : (Oracle.sign (query .signing) msg ctx k counter rand).read evalHash =
      .ok wire)
    (tag : wire.head? ≠ some 255)
    {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible k.publicKey t o a y)
    (nonzero : k.publicKey.seed.val ≠ List.replicate 16 0)
    (notKeygen : a ∉ inputs evalHash
      (Oracle.generateKey (query .keygen) sk prf seed layout)) :
    a ∉ inputs evalHash (Oracle.sign (query .signing) msg ctx k counter rand) := by
  obtain ⟨loc,f,selected,_,sameInputs⟩ :=
    successful_stateful_dispatch k msg ctx counter rand wire signed tag
  obtain ⟨q,_,chosen⟩ := Option.bind_eq_some_iff.mp selected
  rw [sameInputs]
  exact eligible_not_bx_selected_sign sk prf seed layout k hsk hlay hseed
    shape q.toNat loc chosen f eligible nonzero notKeygen

/-- The same exclusion holds for every selected depth-eight UXMSS leaf. -/
theorem eligible_not_ux_dispatch [HashSemantics]
    (sk prf seed : Node) (layout : Layout) (k : StatefulSecretKey)
    (hsk : k.skSeed = sk) (hlay : k.layout = layout)
    (hseed : k.publicKey.seed = seed)
    (shape : k.layout.shape = .ux) (depth : k.layout.depth = 8)
    (msg ctx : Bytes) (counter : Option UInt64) (rand : Option Node)
    (wire : Bytes)
    (signed : (Oracle.sign (query .signing) msg ctx k counter rand).read evalHash =
      .ok wire)
    (tag : wire.head? ≠ some 255)
    {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible k.publicKey t o a y)
    (nonzero : k.publicKey.seed.val ≠ List.replicate 16 0)
    (notKeygen : a ∉ inputs evalHash
      (Oracle.generateKey (query .keygen) sk prf seed layout)) :
    a ∉ inputs evalHash (Oracle.sign (query .signing) msg ctx k counter rand) := by
  obtain ⟨loc,f,selected,_,sameInputs⟩ :=
    successful_stateful_dispatch k msg ctx counter rand wire signed tag
  obtain ⟨q,_,chosen⟩ := Option.bind_eq_some_iff.mp selected
  rw [sameInputs]
  exact eligible_not_ux_selected_sign sk prf seed layout k hsk hlay hseed
    shape depth q.toNat loc chosen f eligible nonzero notKeygen

/-- The first UXMSS reservation has the cache-replay property needed by the
    stateful-only profile. -/
theorem eligible_not_ux_first_dispatch [HashSemantics]
    (sk prf seed : Node) (layout : Layout) (k : StatefulSecretKey)
    (hsk : k.skSeed = sk) (hlay : k.layout = layout)
    (hseed : k.publicKey.seed = seed)
    (shape : k.layout.shape = .ux) (depth : k.layout.depth = 8)
    (msg ctx : Bytes) (rand : Option Node) (wire : Bytes)
    (signed : (Oracle.sign (query .signing) msg ctx k (some 0) rand).read evalHash =
      .ok wire)
    (tag : wire.head? ≠ some 255)
    (first : k.layout.select 0 = some (Fxmss.child Fxmss.root 1))
    {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible k.publicKey t o a y)
    (nonzero : k.publicKey.seed.val ≠ List.replicate 16 0)
    (notKeygen : a ∉ inputs evalHash
      (Oracle.generateKey (query .keygen) sk prf seed layout)) :
    a ∉ inputs evalHash
      (Oracle.sign (query .signing) msg ctx k (some 0) rand) := by
  obtain ⟨loc,f,selected,_,sameInputs⟩ :=
    successful_stateful_dispatch k msg ctx (some 0) rand wire signed tag
  have locEq : loc = Fxmss.child Fxmss.root 1 := by
    simpa [first] using selected.symm
  subst loc
  rw [sameInputs]
  exact eligible_not_ux_first_sign sk prf seed layout k hsk hlay hseed
    shape depth f eligible nonzero notKeygen

end Shrincs.Security.ROM.FirstHidden
