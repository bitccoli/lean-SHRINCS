import Proofs.FreshStatelessOrigin

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
attribute [local irreducible] game keyProgram keyFromTape

private theorem decoded_stateful_not_tag {wire : Bytes}
    {s : StatefulSignature}
    (decoded : decodeSignature wire = some (.stateful s)) :
    wire.head? ≠ some 255 := by
  cases wire with
  | nil => decide
  | cons head tail =>
      by_cases tag : head = 255
      · subst head
        simp [decodeSignature] at decoded
      · intro eq
        exact tag (Option.some.inj eq)

private theorem inputs_return_ok (H : Bytes → Digest) (p : Query Bytes) :
    inputs H (do let v ← p; pure (.ok v : Except Error Bytes)) = inputs H p := by
  change inputs H (p >>= fun v => pure (.ok v : Except Error Bytes)) = _
  rw [inputs_bind]
  have pureInputs (v : Except Error Bytes) :
      inputs H (pure v : Query (Except Error Bytes)) = [] := rfl
  simp only [pureInputs,List.append_nil]

theorem stateless_sign_inputs [HashSemantics]
    (k : StatefulSecretKey) (msg ctx : Bytes)
    (counter : Option UInt64) (rand : Option Node) (f : Bytes)
    (short : ¬ ctx.length > 255)
    (selected : counter.bind (fun q => k.layout.select q.toNat) = none)
    (framed : boundMessage ctx k.publicKey.sfRoot msg = .ok f) :
    inputs evalHash (Oracle.sign (query .signing) msg ctx k counter rand) =
      inputs evalHash (Oracle.slSign (query .signing) k f rand) := by
  simpa only [Oracle.sign,short,↓reduceIte,selected,framed]
    using inputs_return_ok evalHash (Oracle.slSign (query .signing) k f rand)

/-- A successful 255-tagged wire must have been produced by the stateless
    branch of the actual combined signer. -/
theorem successful_stateless_dispatch [HashSemantics]
    (k : StatefulSecretKey) (msg ctx : Bytes)
    (counter : Option UInt64) (rand : Option Node) (wire : Bytes)
    (signed : (Oracle.sign (query .signing) msg ctx k counter rand).read evalHash =
      .ok wire)
    (tag : wire.head? = some 255) :
    ∃ f,
      counter.bind (fun q => k.layout.select q.toNat) = none ∧
      boundMessage ctx k.publicKey.sfRoot msg = .ok f ∧
      wire = (Stateless.sign k f rand).bytes ∧
      inputs evalHash (Oracle.sign (query .signing) msg ctx k counter rand) =
        inputs evalHash (Oracle.slSign (query .signing) k f rand) := by
  have signed' : Shrincs.sign msg ctx k.bytes counter rand = .ok wire := by
    simpa only [Shared.read_sign,Oracle.sign_sha256] using signed
  rcases signer_result_shape k ⟨ctx,msg,wire⟩ counter rand signed' with
    ⟨q,_,signedSf⟩ | ⟨f,filtered,framed,wireEq⟩
  · obtain ⟨_,s,_,_,decoded,_⟩ :=
      signStateful_parsed_position k msg ctx wire q signedSf
    exact False.elim ((decoded_stateful_not_tag decoded) tag)
  · have selected : counter.bind (fun q => k.layout.select q.toNat) = none := by
      cases counter with
      | none => rfl
      | some q =>
          cases chosen : k.layout.select q.toNat with
          | none => simp only [Option.bind_some,chosen]
          | some loc => simp [chosen] at filtered
    have short : ¬ ctx.length > 255 := by
      intro bad
      simp [Shrincs.sign,bad,bind,Except.bind,throw] at signed'
    exact ⟨f,selected,framed,wireEq,
      stateless_sign_inputs k msg ctx counter rand f short selected framed⟩

/-- The remaining fresh-residual source is an input of the pinned stateless
    signer itself, with the exact framed message and randomness from its
    issued response. -/
theorem fresh_prequery_slSign_origin
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (depth : l.depth = 8)
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    (fresh : FreshPrequery pk t x tr last) :
    letI : HashSemantics := world last
    ∃ o a y, opening pk x = some o ∧
      y ∈ exposedTargets pk t ∧ Eligible pk t o a y ∧
      a ∉ inputs evalHash (keyProgram l e) ∧
      (∃ z ∈ t.issued, ∃ f rand,
        boundMessage z.context ((keyProgram l e).read evalHash).publicKey.sfRoot
          z.message = .ok f ∧
        z.signature = (Stateless.sign ((keyProgram l e).read evalHash) f rand).bytes ∧
        a ∈ inputs evalHash
          (Oracle.slSign (query .signing)
            ((keyProgram l e).read evalHash) f rand)) ∧
      FirstOrdinaryOperand tr a := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,opened,target,eligible,notKeygen,
    ⟨z,issued,tag,q,rand,signed,input⟩,firstOrd⟩ :=
      fresh_prequery_stateless_signer_origin run depth nonzero fresh
  obtain ⟨f,_,framed,wireEq,sameInputs⟩ := successful_stateless_dispatch
    ((keyProgram l e).read evalHash) z.message z.context q rand
    z.signature signed tag
  have slInput : a ∈ inputs evalHash
      (Oracle.slSign (query .signing) ((keyProgram l e).read evalHash) f rand) := by
    exact (congrArg (fun xs : List Bytes => a ∈ xs) sameInputs).mp input
  exact ⟨o,a,y,opened,target,eligible,notKeygen,
    ⟨z,issued,f,rand,framed,wireEq,slInput⟩,firstOrd⟩

end Shrincs.Security.ROM.FirstHidden
