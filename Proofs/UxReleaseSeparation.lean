import Proofs.UxSignResampling
import Proofs.DisclosureSchedule

namespace Shrincs.Security.Work
open ROM.FirstHidden

variable [HashSemantics]

/-- Rejected H_grind inputs reconstructed from an honest stateful signature
    have the grind address tag, so none can be a keygen cache input. -/
theorem publicGrind_not_keygen (pk : StatefulPublicKey)
    (x : Triple) (a : Bytes)
    (published : publicGrind pk x a = true) :
    ¬ IsKeygenInput a := by
  unfold publicGrind at published
  cases decoded : decodeSignature x.signature with
  | none => simp [decoded] at published
  | some sig =>
      cases sig with
      | stateless s => simp [decoded] at published
      | stateful s =>
          cases framed : boundMessage x.context pk.slRoot x.message with
          | error err => simp [decoded,framed] at published
          | ok f =>
              simp only [decoded,framed,Id.run] at published
              change (List.range s.counter.toNat).any (fun j =>
                a == grindInput pk.seed s.position
                  (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
                  j.toUInt16) = true at published
              obtain ⟨j,_,equal⟩ := List.any_eq_true.mp published
              have inputEq : a = grindInput pk.seed s.position
                  (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
                  j.toUInt16 := by
                exact beq_iff_eq.mp equal
              rw [inputEq]
              exact not_keygen_grind pk.seed s.position
                (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
                j.toUInt16

/-- A changed keygen-cache key cannot become public merely because the
    signer tried an earlier grinding counter. -/
theorem keygen_divergence_not_publicGrind
    {sk prf seed : Node} {layout : Layout}
    {ds₁ ds₂ : List Digest} {k₁ k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Shared.Trace} {t₁ t₂ : Shared.Table}
    (run₁ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₁⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₂⟩ = some (k₂,tr₂,t₂))
    {a : Bytes} (changed : a ∈ ROM.FirstHidden.cacheDivergences t₁ t₂)
    (pk : StatefulPublicKey) (x : Triple) :
    publicGrind pk x a = false := by
  by_cases published : publicGrind pk x a = true
  · exact False.elim ((publicGrind_not_keygen pk x a published)
      (keygen_divergences_isKeygen run₁ run₂ changed))
  · exact Bool.eq_false_iff.mpr published

end Shrincs.Security.Work
