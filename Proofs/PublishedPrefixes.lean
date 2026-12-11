import Proofs.OriginDisclosureEdges

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- A 128-bit digest prefix is explicitly present in the public key, after
    key generation completes, or in a successful signing response already
    delivered by this SHA-call clock.
    Substring matching is deliberately conservative: an incidental equality
    classifies the prefix as public. -/
def publishedPrefix (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd clock : Nat) (node : Node) : Bool :=
  (decide (keygenEnd ≤ clock) && decide (node = pk.sfRoot)) ||
    (decide (keygenEnd ≤ clock) && decide (node = pk.slRoot)) ||
      events.any fun event =>
        decide (event.1 ≤ clock) &&
          (signed event).any (fun response =>
            containsBytes response.signature node.val)

theorem published_prefix_iff (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd clock : Nat) (node : Node) :
    publishedPrefix pk events keygenEnd clock node = true ↔
      (keygenEnd ≤ clock ∧ node = pk.sfRoot) ∨
      (keygenEnd ≤ clock ∧ node = pk.slRoot) ∨
        ∃ event ∈ events, event.1 ≤ clock ∧
          ∃ response, signed event = some response ∧
            containsBytes response.signature node.val = true := by
  simp [publishedPrefix,List.any_eq_true,Option.any_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,or_assoc]

theorem public_sf_root (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd clock : Nat)
    (ready : keygenEnd ≤ clock) :
    publishedPrefix pk events keygenEnd clock pk.sfRoot = true := by
  exact (published_prefix_iff pk events keygenEnd clock pk.sfRoot).mpr
    (Or.inl ⟨ready,rfl⟩)

theorem public_sl_root (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd clock : Nat)
    (ready : keygenEnd ≤ clock) :
    publishedPrefix pk events keygenEnd clock pk.slRoot = true := by
  exact (published_prefix_iff pk events keygenEnd clock pk.slRoot).mpr
    (Or.inr (Or.inl ⟨ready,rfl⟩))

theorem published_prefix_mono (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd earlier later : Nat) (node : Node)
    (order : earlier ≤ later)
    (known : publishedPrefix pk events keygenEnd earlier node = true) :
    publishedPrefix pk events keygenEnd later node = true := by
  rcases (published_prefix_iff pk events keygenEnd earlier node).mp known with
    ⟨ready,root⟩ | ⟨ready,root⟩ | ⟨event,member,clock,response,signed,bytes⟩
  · exact (published_prefix_iff pk events keygenEnd later node).mpr
      (Or.inl ⟨Nat.le_trans ready order,root⟩)
  · exact (published_prefix_iff pk events keygenEnd later node).mpr
      (Or.inr (Or.inl ⟨Nat.le_trans ready order,root⟩))
  · exact (published_prefix_iff pk events keygenEnd later node).mpr
      (Or.inr (Or.inr
        ⟨event,member,Nat.le_trans clock order,response,signed,bytes⟩))

/-- Only the first sixteen bytes of an oracle reply can be declared public
    through a root or a signature node. Full digest knowledge from a public
    hash input is handled separately by ByteEdge.knownByInput. -/
def ByteEdge.knownByPublication (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd : Nat) (tr : Trace)
    (edge : ByteEdge) : Bool :=
  (tr[edge.producer]?).any fun producer =>
    decide (edge.producerOffset < 16) &&
      publishedPrefix pk events keygenEnd edge.consumer (truncate16 producer.output)

theorem ByteEdge.knownByPublication_iff
    (pk : StatefulPublicKey) (events : Schedule) (keygenEnd : Nat)
    (tr : Trace) (edge : ByteEdge) :
    edge.knownByPublication pk events keygenEnd tr = true ↔
      edge.producerOffset < 16 ∧
        ∃ producer, tr[edge.producer]? = some producer ∧
          publishedPrefix pk events keygenEnd edge.consumer
            (truncate16 producer.output) = true := by
  cases found : tr[edge.producer]? with
  | none => simp [ByteEdge.knownByPublication,found]
  | some producer =>
      simp [ByteEdge.knownByPublication,found,
        Bool.and_eq_true,decide_eq_true_eq]

/-- The two explicit ways a reply byte is publicly reproducible at a
    consumer call: its full input was public, or its 128-bit output prefix
    appeared in the public key or an earlier successful signature. -/
def ByteEdge.explicitlyKnown (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd : Nat) (tr : Trace)
    (edge : ByteEdge) : Bool :=
  edge.knownByInput pk events tr ||
    edge.knownByPublication pk events keygenEnd tr

theorem ByteEdge.explicitlyKnown_iff
    (pk : StatefulPublicKey) (events : Schedule) (keygenEnd : Nat)
    (tr : Trace) (edge : ByteEdge) :
    edge.explicitlyKnown pk events keygenEnd tr = true ↔
      (∃ producer, tr[edge.producer]? = some producer ∧
        (firstVisibleAt pk events tr edge.consumer
          producer.input).isSome = true) ∨
      (edge.producerOffset < 16 ∧
        ∃ producer, tr[edge.producer]? = some producer ∧
          publishedPrefix pk events keygenEnd edge.consumer
            (truncate16 producer.output) = true) := by
  simp only [ByteEdge.explicitlyKnown,Bool.or_eq_true,
    edge.knownByInput_iff pk events tr,
    edge.knownByPublication_iff pk events keygenEnd tr]

end Shrincs.Security.ROM.FirstHidden
