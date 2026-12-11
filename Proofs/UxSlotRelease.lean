import Proofs.StatefulInspectInputs
import Proofs.DisclosureSchedule
import Proofs.OneSignSchedule

namespace Shrincs.Security.Work
open Replay ROM.FirstHidden
set_option exponentiation.threshold 512

variable [HashSemantics]

/-- Release through a completed signing response is impossible when a
    keygen-cache divergence is absent from the response's public replay.
    Grinding inputs are disjoint from all keygen inputs. -/
theorem keygen_divergence_unreleased_only
    {sk prf seed : Node} {layout : Layout}
    {ds₁ ds₂ : List Digest} {k₁ k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Shared.Trace} {t₁ t₂ : Shared.Table}
    (run₁ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₁⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₂⟩ = some (k₂,tr₂,t₂))
    (pk : StatefulPublicKey) (x : Triple)
    {a : Bytes} (changed : a ∈ cacheDivergences t₁ t₂)
    (notReplay : a ∉ inputs evalHash (inspect pk x))
    (events : Schedule)
    (only : ∀ event ∈ events, ∀ y, signed event = some y → y = x)
    (past : Shared.Trace) :
    released pk events past a = false := by
  have notGrind : publicGrind pk x a = false :=
    keygen_divergence_not_publicGrind run₁ run₂ changed pk x
  cases h : released pk events past a with
  | false => rfl
  | true =>
      obtain ⟨event,member,_,y,signedY,source⟩ :=
        (released_iff pk events past a).mp h
      have same := only event member y signedY
      subst y
      rcases source with replay | grind
      · exact False.elim (notReplay replay)
      · rw [notGrind] at grind
        cases grind

/-- The generic release criterion instantiated to the actual one-attempt
    Bitcoin schedule. -/
theorem keygen_divergence_unreleased_bitcoin
    {sk prf seed : Node} {layout : Layout}
    {ds₁ ds₂ : List Digest} {k₁ k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Shared.Trace} {t₁ t₂ : Shared.Table}
    (run₁ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₁⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₂⟩ = some (k₂,tr₂,t₂))
    {b : Budget} {A : Adversary n} {e : Fin (2^384)} {r : Fin n}
    {final : Transcript} {candidate : Triple}
    (gameRun : play layout b A e r = some (final,candidate))
    (one : b.stateful + b.stateless ≤ 1)
    (pk : StatefulPublicKey) (x : Triple)
    {a : Bytes} (changed : a ∈ cacheDivergences t₁ t₂)
    (notReplay : a ∉ inputs evalHash (inspect pk x))
    {anchor : Nat × Reply}
    (anchorMem : anchor ∈ bitcoinSchedule layout b A e r)
    (anchorSigned : signed anchor = some x)
    (past : Shared.Trace) :
    released pk (bitcoinSchedule layout b A e r) past a = false :=
  keygen_divergence_unreleased_only run₁ run₂ pk x changed notReplay
    (bitcoinSchedule layout b A e r)
    (bitcoinSchedule_only gameRun one anchorMem anchorSigned) past

/-- Under a schedule whose successful signing replies all carry this one
    first-leaf UXMSS signature, a pre-digit keygen cache input stays
    unreleased at every clock. This discharges the release hypothesis for
    that class of cache divergences, including after the signing response. -/
theorem first_leaf_predigit_unreleased
    {sk prf seed : Node} {layout : Layout}
    {ds₁ ds₂ : List Digest} {k₁ k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Shared.Trace} {t₁ t₂ : Shared.Table}
    (run₁ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₁⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₂⟩ = some (k₂,tr₂,t₂))
    (pk : StatefulPublicKey) (x : Triple) (s : StatefulSignature)
    (f : Bytes) (ds : List Nat) (sibling : Node)
    (wire : decodeSignature x.signature = some (.stateful s))
    (frame : boundMessage x.context pk.slRoot x.message = .ok f)
    (digits : wotsDigits (grindHash evalHash pk.seed s.position
      (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
      s.counter) = some ds)
    (sized : (s.chains.length == ds.length) = true)
    (nonzeroHeight : s.position.height ≠ 0)
    (onePath : s.path = [sibling])
    (size : ds.length = 32) (bounded : ∀ v ∈ ds, v ≤ 15)
    {c j d : Nat} (digit : ds[c]? = some d) (early : j < d)
    (small : j < 15)
    {a : Bytes} (changed : a ∈ cacheDivergences t₁ t₂)
    (address : inputAddress a =
      addressBytes s.position (.chain c.toUInt32 j.toUInt32))
    (events : Schedule)
    (only : ∀ event ∈ events, ∀ y, signed event = some y → y = x)
    (past : Shared.Trace) :
    released pk events past a = false := by
  have notReplay : a ∉ inputs evalHash (inspect pk x) :=
    first_leaf_predigit_not_replayed run₁ run₂ pk x s f ds sibling
      wire frame digits sized nonzeroHeight onePath size bounded digit early
      small changed address
  exact keygen_divergence_unreleased_only run₁ run₂ pk x changed
    notReplay events only past

/-- The preceding release lemma with `events` instantiated to the actual
    Bitcoin response schedule. The only schedule premise is a completed
    one-attempt run with one known successful first-leaf response. -/
theorem first_leaf_predigit_unreleased_bitcoin
    {sk prf seed : Node} {layout : Layout}
    {ds₁ ds₂ : List Digest} {k₁ k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Shared.Trace} {t₁ t₂ : Shared.Table}
    (run₁ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₁⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₂⟩ = some (k₂,tr₂,t₂))
    {b : Budget} {A : Adversary n} {e : Fin (2^384)} {r : Fin n}
    {final : Transcript} {candidate : Triple}
    (gameRun : play layout b A e r = some (final,candidate))
    (one : b.stateful + b.stateless ≤ 1)
    (pk : StatefulPublicKey) (x : Triple) (s : StatefulSignature)
    (f : Bytes) (ds : List Nat) (sibling : Node)
    (wire : decodeSignature x.signature = some (.stateful s))
    (frame : boundMessage x.context pk.slRoot x.message = .ok f)
    (digits : wotsDigits (grindHash evalHash pk.seed s.position
      (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
      s.counter) = some ds)
    (sized : (s.chains.length == ds.length) = true)
    (nonzeroHeight : s.position.height ≠ 0)
    (onePath : s.path = [sibling])
    (size : ds.length = 32) (bounded : ∀ v ∈ ds, v ≤ 15)
    {c j d : Nat} (digit : ds[c]? = some d) (early : j < d)
    (small : j < 15)
    {a : Bytes} (changed : a ∈ cacheDivergences t₁ t₂)
    (address : inputAddress a =
      addressBytes s.position (.chain c.toUInt32 j.toUInt32))
    {anchor : Nat × Reply}
    (anchorMem : anchor ∈ bitcoinSchedule layout b A e r)
    (anchorSigned : signed anchor = some x)
    (past : Shared.Trace) :
    released pk (bitcoinSchedule layout b A e r) past a = false :=
  first_leaf_predigit_unreleased run₁ run₂ pk x s f ds sibling
    wire frame digits sized nonzeroHeight onePath size bounded digit early
    small changed address (bitcoinSchedule layout b A e r)
    (bitcoinSchedule_only gameRun one anchorMem anchorSigned) past

end Shrincs.Security.Work
