import Proofs.UxReleaseSeparation

namespace Shrincs.Security.Work
open Replay

variable [HashSemantics]

/-- Exact public hash calls made while inspecting a well-formed stateful
    signature. The descriptor consists of H_msg's two calls and H_grind's
    winning call; all remaining calls belong to WOTS+C and the Merkle path. -/
theorem stateful_inspect_inputs
    (pk : StatefulPublicKey) (x : Triple) (s : StatefulSignature)
    (f : Bytes) (ds : List Nat)
    (wire : decodeSignature x.signature = some (.stateful s))
    (frame : boundMessage x.context pk.slRoot x.message = .ok f)
    (digits : wotsDigits (grindHash evalHash pk.seed s.position
      (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
      s.counter) = some ds)
    (sized : (s.chains.length == ds.length) = true) :
    inputs evalHash (inspect pk x) =
      [s.randomizer.val ++ pk.seed.val ++ pk.sfRoot.val ++ s.position.bytes ++ f,
       s.randomizer.val ++ pk.seed.val ++
         (evalHash (s.randomizer.val ++ pk.seed.val ++ pk.sfRoot.val ++ s.position.bytes ++ f)).val ++
         s.position.bytes,
       grindInput pk.seed s.position
         (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f) s.counter] ++
      inputs evalHash (tree pk.seed
        (sfPath s.position
          (chainTree (.sf s.position) (.input
            (grindHash evalHash pk.seed s.position
              (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f) s.counter))
            s.chains) s.path)) := by
  simp only [inspect,wire,frame,inputs_bind]
  simp only [shrincs_audit, messageHash, grindHash] at digits ⊢
  simp only [digits, sized, shrincs_audit]
  have query_inputs (bs : Bytes) :
      inputs evalHash (Shared.query .verification bs) = [bs] := rfl
  have pure_inputs : inputs evalHash (pure () : Shared.Query Unit) = [] := rfl
  simp only [ite_true, inputs_bind, query_inputs, pure_inputs,
    List.append_nil, List.cons_append, List.nil_append]

/-- Any keygen-shaped input in a well-formed stateful public replay must
    occur in the WOTS+C or Merkle computation. The message and grinding
    descriptor inputs are structurally disjoint from keygen inputs. -/
theorem keygen_stateful_inspect_in_tree
    (pk : StatefulPublicKey) (x : Triple) (s : StatefulSignature)
    (f : Bytes) (ds : List Nat)
    (wire : decodeSignature x.signature = some (.stateful s))
    (frame : boundMessage x.context pk.slRoot x.message = .ok f)
    (digits : wotsDigits (grindHash evalHash pk.seed s.position
      (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
      s.counter) = some ds)
    (sized : (s.chains.length == ds.length) = true)
    (nonzeroHeight : s.position.height ≠ 0)
    {a : Bytes} (keygen : IsKeygenInput a)
    (published : a ∈ inputs evalHash (inspect pk x)) :
    a ∈ inputs evalHash (tree pk.seed
      (sfPath s.position
        (chainTree (.sf s.position) (.input
          (grindHash evalHash pk.seed s.position
            (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f) s.counter))
          s.chains) s.path)) := by
  rw [stateful_inspect_inputs pk x s f ds wire frame digits sized] at published
  rcases List.mem_append.mp published with descriptor | tree
  · rcases List.mem_cons.mp descriptor with first | rest
    · subst a
      exact False.elim ((not_keygen_msg_inner s.randomizer pk.seed pk.sfRoot
        s.position f nonzeroHeight) keygen)
    · rcases List.mem_cons.mp rest with second | rest
      · subst a
        exact False.elim ((not_keygen_msg_outer s.randomizer pk.seed
          (evalHash (s.randomizer.val ++ pk.seed.val ++ pk.sfRoot.val ++
            s.position.bytes ++ f)) s.position) keygen)
      · rcases List.mem_cons.mp rest with third | impossible
        · subst a
          exact False.elim ((not_keygen_grind pk.seed s.position
            (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
            s.counter) keygen)
        · cases impossible
  · exact tree

/-- The same classification specialized to a divergence of two sampled
    keygen caches. It reduces the release-stability proof to WOTS+C and the
    Merkle path, even when the two raw cache keys differ. -/
theorem keygen_divergence_stateful_inspect_in_tree
    {sk prf seed : Node} {layout : Layout}
    {ds₁ ds₂ : List Digest} {k₁ k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Shared.Trace} {t₁ t₂ : Shared.Table}
    (run₁ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₁⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₂⟩ = some (k₂,tr₂,t₂))
    (pk : StatefulPublicKey) (x : Triple) (s : StatefulSignature)
    (f : Bytes) (ds : List Nat)
    (wire : decodeSignature x.signature = some (.stateful s))
    (frame : boundMessage x.context pk.slRoot x.message = .ok f)
    (digits : wotsDigits (grindHash evalHash pk.seed s.position
      (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
      s.counter) = some ds)
    (sized : (s.chains.length == ds.length) = true)
    (nonzeroHeight : s.position.height ≠ 0)
    {a : Bytes} (changed : a ∈ ROM.FirstHidden.cacheDivergences t₁ t₂)
    (published : a ∈ inputs evalHash (inspect pk x)) :
    a ∈ inputs evalHash (tree pk.seed
      (sfPath s.position
        (chainTree (.sf s.position) (.input
          (grindHash evalHash pk.seed s.position
            (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f) s.counter))
          s.chains) s.path)) :=
  keygen_stateful_inspect_in_tree pk x s f ds wire frame digits sized
    nonzeroHeight (keygen_divergences_isKeygen run₁ run₂ changed) published

end Shrincs.Security.Work
