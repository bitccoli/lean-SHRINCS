import Proofs.OriginDisclosureEdges

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option exponentiation.threshold 512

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

section Clock
variable [HashSemantics]

/-- Response clocks never precede the prefix clock at which the public
    adversary program starts. -/
theorem responses_clock_ge (k : StatefulSecretKey) (b : Budget)
    (fuel : Nat) (t : Transcript) (program : Program) (clock : Nat) :
    ∀ event ∈ responses k b fuel t program clock, clock ≤ event.1 := by
  induction fuel generalizing t program clock with
  | zero =>
      intro event member
      simp [responses] at member
  | succ fuel ih =>
      cases program with
      | finish _ =>
          intro event member
          simp [responses] at member
      | hash input next =>
          intro event member
          simp only [responses] at member
          split at member
          · rcases List.mem_cons.mp member with rfl | tail
            · omega
            · exact Nat.le_trans (by omega)
                (ih _ _ (clock+1) event tail)
          · contradiction
      | sign request next =>
          intro event member
          simp only [responses] at member
          generalize er :
            (if request.reserve then Wallet.reserve k.layout t.wallet
              else (t.wallet,none)) = reservation at member
          split at member
          · contradiction
          · rcases List.mem_cons.mp member with rfl | tail
            · omega
            · exact Nat.le_trans (by omega)
                (ih _ _ _ event tail)

/-- In the actual Bitcoin experiment, every response is delivered at or
    after the complete key-generation trace. -/
theorem bitcoin_schedule_after_keygen (l : Layout) (b : Budget)
    (A : Adversary n) (e : Fin (2^384)) (r : Fin n) :
    let key := keyFromTape l e
    let gen := Oracle.generateKey (query .keygen)
      key.skSeed key.skPrf key.publicKey.seed l
    ∀ event ∈ bitcoinSchedule l b A e r,
      (gen.audit evalHash).2.length ≤ event.1 := by
  intro key gen event member
  exact responses_clock_ge key b
    (b.stateful+b.stateless+b.hash+1) {}
    (A r key.publicKey.bytes) (gen.audit evalHash).2.length
    event member

end Clock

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

/-- If all signing responses occur after key generation, no public root or
    signature prefix is published during key generation itself. -/
theorem published_prefix_before_keygen (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd clock : Nat) (node : Node)
    (after : ∀ event ∈ events, keygenEnd ≤ event.1)
    (early : clock < keygenEnd) :
    publishedPrefix pk events keygenEnd clock node = false := by
  cases known : publishedPrefix pk events keygenEnd clock node with
  | false => rfl
  | true =>
      exfalso
      rcases (published_prefix_iff pk events keygenEnd clock node).mp known with
        ⟨ready,_⟩ | ⟨ready,_⟩ |
          ⟨event,member,issued,_,_,_⟩
      · omega
      · omega
      · have lower := after event member
        omega

section ActualClock
variable [HashSemantics]

theorem bitcoin_prefix_before_keygen (l : Layout) (b : Budget)
    (A : Adversary n) (e : Fin (2^384)) (r : Fin n)
    (clock : Nat) (node : Node)
    (early :
      clock <
        ((Oracle.generateKey (query .keygen)
          (keyFromTape l e).skSeed (keyFromTape l e).skPrf
          (keyFromTape l e).publicKey.seed l).audit evalHash).2.length) :
    publishedPrefix (keyFromTape l e).publicKey
      (bitcoinSchedule l b A e r)
      ((Oracle.generateKey (query .keygen)
        (keyFromTape l e).skSeed (keyFromTape l e).skPrf
        (keyFromTape l e).publicKey.seed l).audit evalHash).2.length
      clock node = false := by
  exact published_prefix_before_keygen _ _ _ clock node
    (bitcoin_schedule_after_keygen l b A e r) early

end ActualClock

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

theorem ByteEdge.no_publication_before_keygen
    (pk : StatefulPublicKey) (events : Schedule)
    (keygenEnd : Nat) (tr : Trace) (edge : ByteEdge)
    (after : ∀ event ∈ events, keygenEnd ≤ event.1)
    (early : edge.consumer < keygenEnd) :
    edge.knownByPublication pk events keygenEnd tr = false := by
  cases found : tr[edge.producer]? with
  | none => simp [ByteEdge.knownByPublication,found]
  | some producer =>
      have absent := published_prefix_before_keygen pk events keygenEnd
        edge.consumer (truncate16 producer.output) after early
      simp [ByteEdge.knownByPublication,found,absent]

section ActualPublication
variable [HashSemantics]

theorem ByteEdge.bitcoin_no_publication_before_keygen
    (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n)
    (tr : Trace) (edge : ByteEdge)
    (early :
      edge.consumer <
        ((Oracle.generateKey (query .keygen)
          (keyFromTape l e).skSeed (keyFromTape l e).skPrf
          (keyFromTape l e).publicKey.seed l).audit evalHash).2.length) :
    edge.knownByPublication (keyFromTape l e).publicKey
      (bitcoinSchedule l b A e r)
      ((Oracle.generateKey (query .keygen)
        (keyFromTape l e).skSeed (keyFromTape l e).skPrf
        (keyFromTape l e).publicKey.seed l).audit evalHash).2.length
      tr = false := by
  exact edge.no_publication_before_keygen _ _ _ tr
    (bitcoin_schedule_after_keygen l b A e r) early

end ActualPublication

variable [HashSemantics]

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

/-- During a private key-generation prefix, no reply byte is explicitly
    public through an earlier query, response, root, or signature. This is a
    chronology result; it does not bound prediction from the eventual roots. -/
theorem ByteEdge.not_explicitly_known_before_keygen
    (pk : StatefulPublicKey) (events : Schedule)
    (keygenEnd : Nat) (tr : Trace) (edge : ByteEdge)
    (after : ∀ event ∈ events, keygenEnd ≤ event.1)
    (early : edge.consumer < keygenEnd)
    (onlyPrivate : ∀ entry ∈ tr.take edge.consumer,
      ordinary entry.phase = false) :
    edge.explicitlyKnown pk events keygenEnd tr = false := by
  have noInput := edge.no_known_input_before_keygen pk events
    keygenEnd tr after early onlyPrivate
  have noPrefix := edge.no_publication_before_keygen pk events
    keygenEnd tr after early
  simp [ByteEdge.explicitlyKnown,noInput,noPrefix]

end Shrincs.Security.ROM.FirstHidden
