import Proofs.OneSignSchedule
import Proofs.SampledReduction

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option exponentiation.threshold 512

/-- A completed sampled Bitcoin game with one permitted signing attempt has
    at most one successful signing reply in its actual ideal-oracle schedule. -/
theorem sampled_game_one_schedule_unique
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {ok : Bool}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,ok)),tr,last))
    (one : b.stateful + b.stateless ≤ 1)
    {event₁ event₂ : Nat × Reply} {u v : Triple}
    (mem₁ : event₁ ∈ @bitcoinSchedule (world last) n l b A e r)
    (mem₂ : event₂ ∈ @bitcoinSchedule (world last) n l b A e r)
    (signed₁ : signed event₁ = some u)
    (signed₂ : signed event₂ = some v) : u = v := by
  letI := world last
  have audit := sampled_audit run
  have resultEq := ROM.result l b A e r
  have playEq := Shared.experiment_result l b A e r
  have readEq : (game l b A e r).read evalHash =
      (pk,some (t,x,ok)) := by
    rw [← audit_read]
    exact congrArg Prod.fst audit
  rw [resultEq,playEq] at readEq
  cases hplay : play l b A e r with
  | none => simp [hplay] at readEq
  | some result =>
      obtain ⟨final,candidate⟩ := result
      exact bitcoinSchedule_unique hplay one mem₁ mem₂ signed₁ signed₂

theorem sampled_game_one_schedule_only
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {ok : Bool}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,ok)),tr,last))
    (one : b.stateful + b.stateless ≤ 1)
    {anchor : Nat × Reply} {signedTriple : Triple}
    (anchorMem : anchor ∈ @bitcoinSchedule (world last) n l b A e r)
    (anchorSigned : signed anchor = some signedTriple) :
    ∀ event ∈ @bitcoinSchedule (world last) n l b A e r,
      ∀ y, signed event = some y → y = signedTriple := by
  intro event mem y signedY
  exact sampled_game_one_schedule_unique run one mem anchorMem signedY anchorSigned

end Shrincs.Security.ROM.FirstHidden
