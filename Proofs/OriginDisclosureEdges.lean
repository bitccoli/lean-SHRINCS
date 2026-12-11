import Proofs.DisclosureMonotone

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option exponentiation.threshold 512

/-- A dependency between individual oracle bytes. The consumer input offset
    is computed from the selected expression, before the consumer is answered. -/
structure ByteEdge where
  producer : Nat
  producerOffset : Nat
  consumer : Nat
  consumerOffset : Nat
  deriving Repr, DecidableEq

def selectedByteEdges (k : StatefulSecretKey) :
    Trace → List (OriginExpr × Entry) → List ByteEdge
  | _, [] => []
  | past, (expr,row)::tail =>
      (expr.byteSources k past).filterMap (fun (position,source) =>
        match source with
        | .reply parent offset =>
            some ⟨parent,offset,past.length,position⟩
        | _ => none) ++ selectedByteEdges k (past ++ [row]) tail

/-- Every active reply-byte edge points strictly forward on the actual
    selected trace, even across keygen and adaptive signing segments. -/
theorem selected_byte_edges_acyclic (k : StatefulSecretKey)
    (past : Trace) (rows : List (OriginExpr × Entry))
    (selected : SelectedRows k past rows) :
    ∀ edge ∈ selectedByteEdges k past rows,
      edge.producer < edge.consumer := by
  induction rows generalizing past with
  | nil =>
      intro edge member
      simp [selectedByteEdges] at member
  | cons pair tail ih =>
      obtain ⟨expr,row⟩ := pair
      obtain ⟨well,_,_,selectedTail⟩ := selected
      intro edge member
      rcases List.mem_append.mp member with head | later
      · obtain ⟨source,sourceMem,eq⟩ := List.mem_filterMap.mp head
        cases source with
        | mk position origin =>
            cases origin with
            | skSeed _ => simp at eq
            | skPrf _ => simp at eq
            | reply parent offset =>
                cases eq
                exact expr.byte_reply_precedes k past past.length well sourceMem
      · exact ih (past ++ [row]) selectedTail edge
          (by simpa [selectedByteEdges] using later)

/-- Every producer-byte offset is within the 32-byte digest that supplied it.
    This excludes phantom dependencies caused by out-of-range reply access. -/
theorem selected_byte_edges_digest_offset (k : StatefulSecretKey)
    (past : Trace) (rows : List (OriginExpr × Entry))
    (selected : SelectedRows k past rows) :
    ∀ edge ∈ selectedByteEdges k past rows,
      edge.producerOffset < 32 := by
  induction rows generalizing past with
  | nil =>
      intro edge member
      simp [selectedByteEdges] at member
  | cons pair tail ih =>
      obtain ⟨expr,row⟩ := pair
      obtain ⟨_,_,_,selectedTail⟩ := selected
      intro edge member
      rcases List.mem_append.mp member with head | later
      · obtain ⟨source,sourceMem,eq⟩ := List.mem_filterMap.mp head
        cases source with
        | mk position origin =>
            cases origin with
            | skSeed _ => simp at eq
            | skPrf _ => simp at eq
            | reply parent offset =>
                cases eq
                obtain ⟨producer,_,bound⟩ :=
                  expr.reply_byte_exists k past sourceMem
                simpa [producer.output.property] using bound
      · exact ih (past ++ [row]) selectedTail edge
          (by simpa [selectedByteEdges] using later)

/-- The input-byte offset of each edge exists in the corresponding
    constructor-selected oracle row of the combined chronological trace. -/
theorem selected_byte_edges_consumer_valid (k : StatefulSecretKey)
    (past : Trace) (rows : List (OriginExpr × Entry))
    (selected : SelectedRows k past rows) :
    ∀ edge ∈ selectedByteEdges k past rows,
      ∃ row,
        (past ++ rows.map Prod.snd)[edge.consumer]? = some row ∧
          edge.consumerOffset < row.input.length := by
  induction rows generalizing past with
  | nil =>
      intro edge member
      simp [selectedByteEdges] at member
  | cons pair tail ih =>
      obtain ⟨expr,row⟩ := pair
      obtain ⟨_,_,exact,selectedTail⟩ := selected
      intro edge member
      rcases List.mem_append.mp member with head | later
      · obtain ⟨source,sourceMem,eq⟩ := List.mem_filterMap.mp head
        cases source with
        | mk position origin =>
            cases origin with
            | skSeed _ => simp at eq
            | skPrf _ => simp at eq
            | reply parent offset =>
                cases eq
                refine ⟨row,?_,?_⟩
                · simp
                · rw [exact]
                  exact expr.byte_source_position_lt k past sourceMem
      · have valid := ih (past ++ [row]) selectedTail edge
          (by simpa [selectedByteEdges] using later)
        simpa only [List.map_cons,List.append_assoc,List.singleton_append] using valid

/-- The producer offset also names a real byte of the producer's digest in
    the same combined trace. -/
theorem selected_byte_edges_producer_valid (k : StatefulSecretKey)
    (past : Trace) (rows : List (OriginExpr × Entry))
    (selected : SelectedRows k past rows) :
    ∀ edge ∈ selectedByteEdges k past rows,
      ∃ producer,
        (past ++ rows.map Prod.snd)[edge.producer]? = some producer ∧
          edge.producerOffset < producer.output.val.length := by
  induction rows generalizing past with
  | nil =>
      intro edge member
      simp [selectedByteEdges] at member
  | cons pair tail ih =>
      obtain ⟨expr,row⟩ := pair
      obtain ⟨well,_,_,selectedTail⟩ := selected
      intro edge member
      rcases List.mem_append.mp member with head | later
      · obtain ⟨source,sourceMem,eq⟩ := List.mem_filterMap.mp head
        cases source with
        | mk position origin =>
            cases origin with
            | skSeed _ => simp at eq
            | skPrf _ => simp at eq
            | reply parent offset =>
                cases eq
                obtain ⟨producer,located,bound⟩ :=
                  expr.reply_byte_exists k past sourceMem
                refine ⟨producer,?_,bound⟩
                rw [List.getElem?_append_left
                  (expr.byte_reply_precedes k past past.length well sourceMem)]
                exact located
      · have valid := ih (past ++ [row]) selectedTail edge
          (by simpa [selectedByteEdges] using later)
        simpa only [List.map_cons,List.append_assoc,List.singleton_append] using valid

private theorem lookup_extended {xs ys : Trace} {i : Nat} {row : Entry}
    (found : xs[i]? = some row) :
    (xs ++ ys)[i]? = some row := by
  obtain ⟨within,_⟩ := List.getElem?_eq_some_iff.mp found
  rw [List.getElem?_append_left within]
  exact found

/-- The byte DAG remains valid in the full sampled game trace when a selected
    keygen or adaptive-signing segment is embedded as a chronological prefix. -/
theorem selected_byte_edges_embedded (k : StatefulSecretKey)
    (past : Trace) (rows : List (OriginExpr × Entry))
    (selected : SelectedRows k past rows)
    (full suffix : Trace)
    (embedded : full = past ++ rows.map Prod.snd ++ suffix) :
    ∀ edge ∈ selectedByteEdges k past rows,
      edge.producer < edge.consumer ∧
        ∃ producer consumer,
          full[edge.producer]? = some producer ∧
          full[edge.consumer]? = some consumer ∧
          edge.producerOffset < producer.output.val.length ∧
          edge.consumerOffset < consumer.input.length := by
  intro edge member
  have early := selected_byte_edges_acyclic k past rows selected edge member
  obtain ⟨producer,hproducer,bproducer⟩ :=
    selected_byte_edges_producer_valid k past rows selected edge member
  obtain ⟨consumer,hconsumer,bconsumer⟩ :=
    selected_byte_edges_consumer_valid k past rows selected edge member
  refine ⟨early,producer,consumer,?_,?_,bproducer,bconsumer⟩
  · rw [embedded]
    exact lookup_extended hproducer
  · rw [embedded]
    exact lookup_extended hconsumer

def EmbeddedByteDAG (k : StatefulSecretKey) (full past : Trace)
    (rows : List (OriginExpr × Entry)) : Prop :=
  ∃ suffix, full = past ++ rows.map Prod.snd ++ suffix ∧
    ∀ edge ∈ selectedByteEdges k past rows,
      edge.producer < edge.consumer ∧
        ∃ producer consumer,
          full[edge.producer]? = some producer ∧
          full[edge.consumer]? = some consumer ∧
          edge.producerOffset < producer.output.val.length ∧
          edge.consumerOffset < consumer.input.length

theorem embedded_byte_dag_of_selected (k : StatefulSecretKey)
    (full past : Trace) (rows : List (OriginExpr × Entry))
    (selected : SelectedRows k past rows)
    (suffix : Trace)
    (embedded : full = past ++ rows.map Prod.snd ++ suffix) :
    EmbeddedByteDAG k full past rows :=
  ⟨suffix,embedded,selected_byte_edges_embedded k past rows
    selected full suffix embedded⟩

attribute [local irreducible] Oracle.generateKey

/-- The actual sampled Bitcoin game has valid byte-level provenance for its
    returned key-generation trace and each admitted adaptive signing segment.
    This certifies the graph's structure; it does not assert that its sources
    remain secret after disclosure. -/
theorem sampled_game_byte_dags
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last)) :
    let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
    let gen := Oracle.generateKey (query .keygen)
      (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
    ∃ key keyTrace afterKey interTrace afterInter result keyRows,
      gen.sample ⟨[],ds⟩ = some (key,keyTrace,afterKey) ∧
      (interact key b (b.stateful+b.stateless+b.hash+1) {}
        (A r key.publicKey.bytes)).sample afterKey =
          some (result,interTrace,afterInter) ∧
      EmbeddedByteDAG key tr [] keyRows ∧
      ∀ segment ∈ selectedSignSegments key b (world afterInter).digest
          (b.stateful+b.stateless+b.hash+1) {}
          (A r key.publicKey.bytes) keyTrace,
        EmbeddedByteDAG key tr segment.1 segment.2 := by
  obtain ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    keyRows,genRun,interRun,_,traceEq,keySource,keyTraceEq,segments⟩ :=
    sampled_game_all_selected run
  refine ⟨key,keyTrace,afterKey,interTrace,afterInter,result,keyRows,
    genRun,interRun,?_,?_⟩
  · apply embedded_byte_dag_of_selected key tr [] keyRows keySource
      (interTrace ++ finalTrace)
    simpa [keyTraceEq,List.append_assoc] using traceEq
  · intro segment member
    obtain ⟨source,suffix,embedded⟩ := segments segment member
    exact embedded_byte_dag_of_selected key tr segment.1 segment.2
      source suffix embedded

variable [HashSemantics]

/-- An edge is replayable from its producer's input when that input was
    public at the consumer's chronological prefix. This is only one source
    of disclosure: a public root or a signature can reveal an output prefix
    without revealing the producer's input. -/
def ByteEdge.knownByInput (pk : StatefulPublicKey)
    (events : Schedule) (tr : Trace) (edge : ByteEdge) : Bool :=
  (tr[edge.producer]?).any fun row =>
    visible (released pk events) (tr.take edge.consumer).reverse row.input

theorem ByteEdge.knownByInput_iff (pk : StatefulPublicKey)
    (events : Schedule) (tr : Trace) (edge : ByteEdge) :
    edge.knownByInput pk events tr = true ↔
      ∃ row, tr[edge.producer]? = some row ∧
        (firstVisibleAt pk events tr edge.consumer row.input).isSome = true := by
  cases h : tr[edge.producer]? with
  | none => simp [ByteEdge.knownByInput,h]
  | some row =>
      simp only [ByteEdge.knownByInput,h,Option.any_some]
      simpa using (first_visible_iff_current
        (pk := pk) (events := events) (tr := tr)
        (i := edge.consumer) (input := row.input)).symm

theorem ByteEdge.no_known_input_before_keygen
    (pk : StatefulPublicKey) (events : Schedule)
    (keygenEnd : Nat) (tr : Trace) (edge : ByteEdge)
    (after : ∀ event ∈ events, keygenEnd ≤ event.1)
    (early : edge.consumer < keygenEnd)
    (onlyPrivate : ∀ entry ∈ tr.take edge.consumer,
      ordinary entry.phase = false) :
    edge.knownByInput pk events tr = false := by
  cases found : tr[edge.producer]? with
  | none => simp [ByteEdge.knownByInput,found]
  | some producer =>
      have hidden := invisible_before_response_start pk events keygenEnd
        (tr.take edge.consumer).reverse producer.input after
        (by simp; omega)
        (fun entry member =>
          onlyPrivate entry (List.mem_reverse.mp member))
      simp [ByteEdge.knownByInput,found,hidden]

end Shrincs.Security.ROM.FirstHidden
