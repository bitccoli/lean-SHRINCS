import Proofs.KeygenScheduleLink
import Proofs.PublishedPrefixes

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512

section CausalClock
variable [HashSemantics]

/-- At the first ordinary (public) use of `input` at trace position `t`,
    no earlier ordinary query in `tr.take t` named `input`, so visibility
    reduces strictly to `released pk events`. -/
theorem visible_at_first_public_use (pk : StatefulPublicKey) (events : Schedule)
    (tr : Trace) (t : Nat) (input : Bytes)
    (firstUse : ∀ e ∈ tr.take t, ordinary e.phase = true → e.input ≠ input) :
    visible (released pk events) (tr.take t).reverse input =
      released pk events (tr.take t).reverse input := by
  have hno : (tr.take t).reverse.any (fun e => ordinary e.phase && e.input == input) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.mem_reverse] at h
    obtain ⟨e,he,ho,heq⟩ := h
    exact firstUse e he ho heq
  simp [visible,hno]

theorem visible_at_first_public_use_iff (pk : StatefulPublicKey) (events : Schedule)
    (tr : Trace) (t : Nat) (input : Bytes) (ht : t ≤ tr.length)
    (firstUse : ∀ e ∈ tr.take t, ordinary e.phase = true → e.input ≠ input) :
    visible (released pk events) (tr.take t).reverse input = true ↔
      ∃ ev ∈ events, ev.1 ≤ t ∧ ∃ z, signed ev = some z ∧
        (input ∈ inputs evalHash (inspect pk z) ∨ publicGrind pk z input = true) := by
  rw [visible_at_first_public_use pk events tr t input firstUse,released_iff]
  have hlen : (tr.take t).reverse.length = t := by
    simp [Nat.min_eq_left ht]
  rw [hlen]

/-- Whether an edge's producer input is visible (either via an earlier public
    query or via `released pk events`) at an arbitrary trace clock `clock`. -/
def ByteEdge.knownByInputAt (pk : StatefulPublicKey)
    (events : Schedule) (tr : Trace) (clock : Nat) (edge : ByteEdge) : Bool :=
  (tr[edge.producer]?).any fun row =>
    visible (released pk events) (tr.take clock).reverse row.input

/-- Whether an edge's producer 16-byte prefix has been explicitly published
    in `pk` or an earlier successful signature by trace clock `clock`. -/
def ByteEdge.knownByPublicationAt (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd : Nat) (tr : Trace) (clock : Nat) (edge : ByteEdge) : Bool :=
  (tr[edge.producer]?).any fun producer =>
    decide (edge.producerOffset < 16) &&
      publishedPrefix pk events keygenEnd clock (truncate16 producer.output)

/-- Combined explicit knowledge of a causal byte edge at an arbitrary trace
    clock `clock` (such as the first public use of the consumer's input). -/
def ByteEdge.explicitlyKnownAt (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd : Nat) (tr : Trace) (clock : Nat) (edge : ByteEdge) : Bool :=
  edge.knownByInputAt pk events tr clock ||
    edge.knownByPublicationAt pk events keygenEnd tr clock

theorem ByteEdge.knownByInputAt_consumer (pk : StatefulPublicKey)
    (events : Schedule) (tr : Trace) (edge : ByteEdge) :
    edge.knownByInputAt pk events tr edge.consumer = edge.knownByInput pk events tr := rfl

omit [HashSemantics] in
theorem ByteEdge.knownByPublicationAt_consumer (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd : Nat) (tr : Trace) (edge : ByteEdge) :
    edge.knownByPublicationAt pk events keygenEnd tr edge.consumer =
      edge.knownByPublication pk events keygenEnd tr := rfl

theorem ByteEdge.explicitlyKnownAt_consumer (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd : Nat) (tr : Trace) (edge : ByteEdge) :
    edge.explicitlyKnownAt pk events keygenEnd tr edge.consumer =
      edge.explicitlyKnown pk events keygenEnd tr := rfl

theorem ByteEdge.knownByInputAt_mono (pk : StatefulPublicKey)
    (events : Schedule) (tr : Trace) (earlier later : Nat) (edge : ByteEdge)
    (order : earlier ≤ later)
    (known : edge.knownByInputAt pk events tr earlier = true) :
    edge.knownByInputAt pk events tr later = true := by
  cases h : tr[edge.producer]? with
  | none => simp [ByteEdge.knownByInputAt,h] at known
  | some row =>
      simp only [ByteEdge.knownByInputAt,h,Option.any_some] at known ⊢
      have hsplit : tr.take later = tr.take earlier ++ (tr.drop earlier).take (later - earlier) := by
        have h1 : earlier + (later - earlier) = later := Nat.add_sub_of_le order
        calc
          tr.take later = tr.take (earlier + (later - earlier)) := by rw [h1]
          _ = tr.take earlier ++ (tr.drop earlier).take (later - earlier) := List.take_add
      rw [hsplit,List.reverse_append]
      exact visible_append_left pk events _ (tr.take earlier).reverse row.input known

omit [HashSemantics] in
theorem ByteEdge.knownByPublicationAt_mono (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd : Nat) (tr : Trace) (earlier later : Nat) (edge : ByteEdge)
    (order : earlier ≤ later)
    (known : edge.knownByPublicationAt pk events keygenEnd tr earlier = true) :
    edge.knownByPublicationAt pk events keygenEnd tr later = true := by
  cases h : tr[edge.producer]? with
  | none => simp [ByteEdge.knownByPublicationAt,h] at known
  | some producer =>
      simp only [ByteEdge.knownByPublicationAt,h,Option.any_some,Bool.and_eq_true] at known ⊢
      exact ⟨known.1,published_prefix_mono pk events keygenEnd earlier later _ order known.2⟩

theorem ByteEdge.explicitlyKnownAt_mono (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd : Nat) (tr : Trace) (earlier later : Nat) (edge : ByteEdge)
    (order : earlier ≤ later)
    (known : edge.explicitlyKnownAt pk events keygenEnd tr earlier = true) :
    edge.explicitlyKnownAt pk events keygenEnd tr later = true := by
  simp only [ByteEdge.explicitlyKnownAt,Bool.or_eq_true] at known ⊢
  rcases known with hIn | hPub
  · exact Or.inl (edge.knownByInputAt_mono pk events tr earlier later order hIn)
  · exact Or.inr (edge.knownByPublicationAt_mono pk events keygenEnd tr earlier later order hPub)

/-- Exact characterization of a causal byte edge's explicit knowledge at any
    trace clock `useClock ≤ tr.length`: either its producer input was released
    by an earlier signing response, or its producer input was publicly queried
    before `useClock`, or its 16-byte producer prefix was published by `useClock`. -/
theorem ByteEdge.explicitlyKnownAt_iff (pk : StatefulPublicKey)
    (events : Schedule) (keygenEnd : Nat) (tr : Trace) (useClock : Nat)
    (bound : useClock ≤ tr.length) (edge : ByteEdge) :
    edge.explicitlyKnownAt pk events keygenEnd tr useClock = true ↔
      ∃ producer, tr[edge.producer]? = some producer ∧
        ((∃ ev ∈ events, ev.1 ≤ useClock ∧ ∃ z, signed ev = some z ∧
            (producer.input ∈ inputs evalHash (inspect pk z) ∨
             publicGrind pk z producer.input = true)) ∨
         (∃ e ∈ tr.take useClock, ordinary e.phase = true ∧ e.input = producer.input) ∨
         (edge.producerOffset < 16 ∧
            publishedPrefix pk events keygenEnd useClock (truncate16 producer.output) = true)) := by
  have hlen : (tr.take useClock).reverse.length = useClock := by
    simp [Nat.min_eq_left bound]
  cases h : tr[edge.producer]? with
  | none =>
      simp [ByteEdge.explicitlyKnownAt,ByteEdge.knownByInputAt,ByteEdge.knownByPublicationAt,h]
  | some producer =>
      simp only [ByteEdge.explicitlyKnownAt,ByteEdge.knownByInputAt,ByteEdge.knownByPublicationAt,
        h,Option.any_some,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        visible,released_iff,hlen,List.any_eq_true,beq_iff_eq,List.mem_reverse,
        Option.some.injEq,exists_eq_left']
      exact or_assoc

end CausalClock

/-- In a completed sampled Bitcoin game, every causal byte edge from keygen or
    any admitted adaptive signing segment has a concrete producer and consumer
    in the final trace (`edge.producer < edge.consumer`), and its explicit
    knowledge at any public-use clock `useClock` (`edge.consumer ≤ useClock ≤ tr.length`)
    decomposes into the exact `bitcoinSchedule` release, earlier public query,
    and `publishedPrefix` alternatives. -/
theorem sampled_game_causal_edge_at_use
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last)) :
    letI := world last
    let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
    let gen := Oracle.generateKey (query .keygen)
      (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
    ∃ key keyTrace afterKey interTrace afterInter result keyRows,
      gen.sample ⟨[],ds⟩ = some (key,keyTrace,afterKey) ∧
      (interact key b (b.stateful+b.stateless+b.hash+1) {}
        (A r key.publicKey.bytes)).sample afterKey =
          some (result,interTrace,afterInter) ∧
      (∀ edge ∈ selectedByteEdges key [] keyRows,
        ∀ useClock, edge.consumer ≤ useClock → useClock ≤ tr.length →
          edge.producer < edge.consumer ∧
          (∃ producer consumer,
            tr[edge.producer]? = some producer ∧
            tr[edge.consumer]? = some consumer) ∧
          (edge.explicitlyKnownAt key.publicKey (bitcoinSchedule l b A e r)
              keyTrace.length tr useClock = true ↔
            ∃ producer, tr[edge.producer]? = some producer ∧
              ((∃ ev ∈ bitcoinSchedule l b A e r, ev.1 ≤ useClock ∧ ∃ z, signed ev = some z ∧
                  (producer.input ∈ inputs evalHash (inspect key.publicKey z) ∨
                   publicGrind key.publicKey z producer.input = true)) ∨
               (∃ row ∈ tr.take useClock, ordinary row.phase = true ∧ row.input = producer.input) ∨
               (edge.producerOffset < 16 ∧
                  publishedPrefix key.publicKey (bitcoinSchedule l b A e r)
                    keyTrace.length useClock (truncate16 producer.output) = true)))) ∧
      (∀ segment ∈ selectedSignSegments key b (world afterInter).digest
          (b.stateful+b.stateless+b.hash+1) {}
          (A r key.publicKey.bytes) keyTrace,
        ∀ edge ∈ selectedByteEdges key segment.1 segment.2,
          ∀ useClock, edge.consumer ≤ useClock → useClock ≤ tr.length →
            edge.producer < edge.consumer ∧
            (∃ producer consumer,
              tr[edge.producer]? = some producer ∧
              tr[edge.consumer]? = some consumer) ∧
            (edge.explicitlyKnownAt key.publicKey (bitcoinSchedule l b A e r)
                keyTrace.length tr useClock = true ↔
              ∃ producer, tr[edge.producer]? = some producer ∧
                ((∃ ev ∈ bitcoinSchedule l b A e r, ev.1 ≤ useClock ∧ ∃ z, signed ev = some z ∧
                    (producer.input ∈ inputs evalHash (inspect key.publicKey z) ∨
                     publicGrind key.publicKey z producer.input = true)) ∨
                 (∃ row ∈ tr.take useClock, ordinary row.phase = true ∧ row.input = producer.input) ∨
                 (edge.producerOffset < 16 ∧
                    publishedPrefix key.publicKey (bitcoinSchedule l b A e r)
                      keyTrace.length useClock (truncate16 producer.output) = true)))) := by
  letI := world last
  obtain ⟨key,keyTrace,afterKey,interTrace,afterInter,result,keyRows,
    genRun,interRun,keyDag,segDags⟩ := sampled_game_byte_dags run
  refine ⟨key,keyTrace,afterKey,interTrace,afterInter,result,keyRows,genRun,interRun,?_,?_⟩
  · intro edge hEdge useClock _ hBound
    obtain ⟨_,_,hKey⟩ := keyDag
    obtain ⟨hAcyc,producer,consumer,hProd,hCons,_,_⟩ := hKey edge hEdge
    exact ⟨hAcyc,⟨producer,consumer,hProd,hCons⟩,
      edge.explicitlyKnownAt_iff key.publicKey (bitcoinSchedule l b A e r)
        keyTrace.length tr useClock hBound⟩
  · intro segment hSeg edge hEdge useClock _ hBound
    obtain ⟨_,_,hSegDag⟩ := segDags segment hSeg
    obtain ⟨hAcyc,producer,consumer,hProd,hCons,_,_⟩ := hSegDag edge hEdge
    exact ⟨hAcyc,⟨producer,consumer,hProd,hCons⟩,
      edge.explicitlyKnownAt_iff key.publicKey (bitcoinSchedule l b A e r)
        keyTrace.length tr useClock hBound⟩

end Shrincs.Security.ROM.FirstHidden
