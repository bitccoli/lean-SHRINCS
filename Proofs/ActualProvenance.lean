import Proofs.DisclosureSchedule
import Proofs.KeygenAddresses
import Proofs.KeygenSeedDomain

namespace Shrincs.Security.ROM.FirstHidden
open Shared Work

/-- A byte occurrence is evidence that a previous digest could supply an
    operand. It is not by itself evidence of a causal dependency: an unrelated
    constant can have the same bytes. -/
def containsBytes (input needle : Bytes) : Bool :=
  (List.range (input.length + 1)).any fun offset =>
    (input.drop offset).take needle.length == needle

theorem containsBytes_of_prefix {input needle : Bytes}
    (pref : input.take needle.length = needle) : containsBytes input needle = true := by
  unfold containsBytes
  apply List.any_eq_true.mpr
  refine ⟨0,List.mem_range.mpr (by omega),?_⟩
  simpa using congrArg (fun x => x == needle) pref

theorem containsBytes_append_right (head tail : Bytes) :
    containsBytes (head ++ tail) tail = true := by
  unfold containsBytes
  apply List.any_eq_true.mpr
  refine ⟨head.length,List.mem_range.mpr (by simp; omega),?_⟩
  simp

theorem containsBytes_append_middle (head middle tail : Bytes) :
    containsBytes (head ++ middle ++ tail) middle = true := by
  unfold containsBytes
  apply List.any_eq_true.mpr
  refine ⟨head.length,List.mem_range.mpr (by simp; omega),?_⟩
  simp [List.append_assoc]

/-- Each chain-step operand contains the previous 128-bit chain value. -/
theorem sf_step_predecessor (seed : Node) (p : Position) (c j : UInt32)
    (value : Node) :
    containsBytes (paddedSeed seed ++ addressBytes p (.chain c j) ++ value.val)
      value.val = true := by
  simpa only [List.append_assoc] using
    containsBytes_append_right (paddedSeed seed ++ addressBytes p (.chain c j)) value.val

theorem sl_step_predecessor (seed : Node) (s : Stateless.Site) (c j : Nat)
    (value : Node) :
    containsBytes (paddedSeed seed ++ statelessAddressBytes s.position
      (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32) ++ value.val)
      value.val = true := by
  simpa only [List.append_assoc] using
    containsBytes_append_right (paddedSeed seed ++ statelessAddressBytes s.position
      (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32)) value.val

/-- The two inputs of a Merkle parent are present at fixed offsets. -/
theorem sf_parent_children (seed : Node) (p : Position) (left right : Node) :
    containsBytes (paddedSeed seed ++ addressBytes p .tree ++
      (left.val ++ right.val)) left.val = true ∧
    containsBytes (paddedSeed seed ++ addressBytes p .tree ++
      (left.val ++ right.val)) right.val = true := by
  constructor
  · simpa only [List.append_assoc] using
      containsBytes_append_middle (paddedSeed seed ++ addressBytes p .tree)
        left.val right.val
  · simpa only [List.append_assoc] using
      containsBytes_append_right (paddedSeed seed ++ addressBytes p .tree ++ left.val)
        right.val

theorem sl_parent_children (seed : Node) (p : Position) (h i : Nat)
    (left right : Node) :
    containsBytes (paddedSeed seed ++ statelessAddressBytes p
      (.xmss h.toUInt32 i.toUInt32) ++ (left.val ++ right.val)) left.val = true ∧
    containsBytes (paddedSeed seed ++ statelessAddressBytes p
      (.xmss h.toUInt32 i.toUInt32) ++ (left.val ++ right.val)) right.val = true := by
  constructor
  · simpa only [List.append_assoc] using
      containsBytes_append_middle (paddedSeed seed ++ statelessAddressBytes p
        (.xmss h.toUInt32 i.toUInt32)) left.val right.val
  · simpa only [List.append_assoc] using
      containsBytes_append_right (paddedSeed seed ++ statelessAddressBytes p
        (.xmss h.toUInt32 i.toUInt32) ++ left.val) right.val

/-- The private seed is an explicit operand of each stateful WOTS PRF call. -/
theorem sf_secret_seed_source (H : Bytes → Digest) (r : Phase)
    (k : StatefulSecretKey) (p : Position) (c : Nat) :
    ∀ e ∈ (Oracle.sfSecret (query r) k p c).audit H |>.2,
      containsBytes e.input k.skSeed.val = true := by
  intro e mem
  change e ∈ ((Query.ask r
    (paddedSeed k.publicKey.seed ++
      addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32) ++ k.skSeed.val)
    (fun d => .done (truncate16 d))).audit H).2 at mem
  simp [Query.audit] at mem
  subst e
  simpa only [List.append_assoc] using
    containsBytes_append_right
      (paddedSeed k.publicKey.seed ++
        addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32)) k.skSeed.val

/-- The private seed is an explicit operand of each stateless WOTS PRF call. -/
theorem sl_secret_seed_source (H : Bytes → Digest) (r : Phase)
    (seed sk : Node) (s : Stateless.Site) (c : Nat) :
    ∀ e ∈ (Oracle.slSecret (query r) seed sk s c).audit H |>.2,
      containsBytes e.input sk.val = true := by
  intro e mem
  change e ∈ ((Query.ask r
    (paddedSeed seed ++ statelessAddressBytes s.position
      (.wotsPrf s.keypair.toUInt32 c.toUInt32) ++ sk.val)
    (fun d => .done (truncate16 d))).audit H).2 at mem
  simp [Query.audit] at mem
  subst e
  simpa only [List.append_assoc] using
    containsBytes_append_right
      (paddedSeed seed ++ statelessAddressBytes s.position
        (.wotsPrf s.keypair.toUInt32 c.toUInt32)) sk.val

/-- The graph is built from the chronological trace of the actual shared-table
    execution. Its edges deliberately include every earlier matching digest. -/
structure ProvenanceRow where
  index : Nat
  entry : Entry
  before : Trace
  rawAddress : Bytes
  candidateParents : List Nat
  cacheReplay : Bool
  seedCandidates : List Node
  firstVisible : Option Nat

def parents (tr : Trace) (i : Nat) : List Nat :=
  (List.range i).filter fun j =>
    (tr[j]?).any fun producer =>
      (tr[i]?).any fun consumer =>
        containsBytes consumer.input (truncate16 producer.output).val

variable [HashSemantics]

def firstVisibleAt (pk : StatefulPublicKey) (events : Schedule)
    (tr : Trace) (i : Nat) (a : Bytes) : Option Nat :=
  (List.range (i+1)).find? fun n =>
    visible (released pk events) (tr.take n).reverse a

def row (pk : StatefulPublicKey) (events : Schedule) (seeds : List Node)
    (tr : Trace) (i : Nat) : Option ProvenanceRow := do
  let entry ← tr[i]?
  return {
    index := i
    entry
    before := tr.take i
    rawAddress := Work.inputAddress entry.input
    candidateParents := parents tr i
    cacheReplay := (tr.take i).any fun old => old.input == entry.input
    seedCandidates := seeds.filter fun seed => containsBytes entry.input seed.val
    firstVisible := firstVisibleAt pk events tr i entry.input
  }

def actualGraph (pk : StatefulPublicKey) (events : Schedule)
    (seeds : List Node) (tr : Trace) : List ProvenanceRow :=
  (List.range tr.length).filterMap (row pk events seeds tr)

theorem row_facts {pk events seeds tr i node}
    (h : row pk events seeds tr i = some node) :
    node.index = i ∧ node.before = tr.take i ∧
    node.rawAddress = Work.inputAddress node.entry.input ∧
    node.candidateParents = parents tr i ∧
    node.seedCandidates = seeds.filter (fun seed => containsBytes node.entry.input seed.val) ∧
    node.firstVisible = firstVisibleAt pk events tr i node.entry.input := by
  unfold row at h
  cases get : tr[i]? with
  | none => simp [get] at h
  | some entry =>
    simp [get] at h
    cases h
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem row_entry {pk events seeds tr i node}
    (h : row pk events seeds tr i = some node) : tr[i]? = some node.entry := by
  unfold row at h
  cases get : tr[i]? with
  | none => simp [get] at h
  | some entry =>
    simp [get] at h
    cases h
    simp

theorem row_replay {pk events seeds tr i node}
    (h : row pk events seeds tr i = some node) :
    node.cacheReplay = (tr.take i).any fun old => old.input == node.entry.input := by
  unfold row at h
  cases get : tr[i]? with
  | none => simp [get] at h
  | some entry =>
    simp [get] at h
    cases h
    rfl

omit [HashSemantics] in
theorem parent_precedes {tr i j} (h : j ∈ parents tr i) : j < i := by
  exact List.mem_range.mp (List.mem_filter.mp h).1

omit [HashSemantics] in
theorem parent_has_matching_bytes {tr i j} (h : j ∈ parents tr i) :
    ∃ producer consumer, tr[j]? = some producer ∧ tr[i]? = some consumer ∧
      containsBytes consumer.input (truncate16 producer.output).val = true := by
  have matchBytes := (List.mem_filter.mp h).2
  cases producer : tr[j]? with
  | none => simp [producer] at matchBytes
  | some p =>
    cases consumer : tr[i]? with
    | none => simp [producer,consumer] at matchBytes
    | some c =>
      simp [producer,consumer] at matchBytes
      exact ⟨p,c,rfl,rfl,matchBytes⟩

theorem first_visible_sound {pk events tr i a n}
    (found : firstVisibleAt pk events tr i a = some n) :
    n ≤ i ∧ visible (released pk events) (tr.take n).reverse a = true := by
  have mem := List.mem_of_find?_eq_some found
  have visible := List.find?_some found
  exact ⟨by have bound := List.mem_range.mp mem; omega,
    by simpa [firstVisibleAt] using visible⟩

theorem first_visible_earliest {pk events tr i a n}
    (found : firstVisibleAt pk events tr i a = some n)
    {m : Nat} (earlier : m < n) :
    visible (released pk events) (tr.take m).reverse a = false := by
  change (List.range (i+1)).find?
    (fun j => visible (released pk events) (tr.take j).reverse a) = some n at found
  obtain ⟨_,j,hj,eq,prior⟩ := List.find?_eq_some_iff_getElem.mp found
  have same : j = n := by simpa using eq
  have bound : m < (List.range (i+1)).length := by simp at hj ⊢; omega
  have falseAt := prior m (by omega)
  simpa using falseAt

theorem replay_has_prior {pk events seeds tr i node}
    (h : row pk events seeds tr i = some node)
    (replay : node.cacheReplay = true) :
    ∃ e ∈ tr.take i, e.input = node.entry.input := by
  unfold row at h
  cases get : tr[i]? with
  | none => simp [get] at h
  | some entry =>
    simp [get] at h
    cases h
    simpa [List.any_eq_true, beq_iff_eq] using replay

omit [HashSemantics] in
theorem no_replay_of_unique {tr : Trace} {i : Nat}
    (unique : (tr.map Entry.input).Nodup) (hi : i < tr.length) :
    ((tr.take i).any fun old => old.input == tr[i].input) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨old,mem,eq⟩ := List.any_eq_true.mp yes
  obtain ⟨j,hj,located⟩ := List.mem_take_iff_getElem.mp mem
  have small : j < tr.length := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj (Nat.min_le_right ..)) (Nat.le_refl _)
  have sj : j < (tr.map Entry.input).length := by simpa using small
  have si : i < (tr.map Entry.input).length := by simpa using hi
  have same : (tr.map Entry.input)[j]'sj = (tr.map Entry.input)[i]'si := by
    simp only [List.getElem_map]
    rw [located]
    exact beq_iff_eq.mp eq
  have indices := unique.eq_of_getElem_eq sj si same
  omega

omit [HashSemantics] in
/-- This theorem connects graph rows to the actual ideal-oracle Bitcoin game.
    It does not classify every input as a seed or causal digest descendant. -/
theorem actual_game_row {l b} {A : Adversary n} {e r ds out tr last}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last))
    {node : ProvenanceRow}
    (member : letI := world last
      node ∈ actualGraph out.1 (bitcoinSchedule l b A e r)
      [((keyFromTape l e).skSeed), ((keyFromTape l e).skPrf), out.1.seed] tr) :
    node.index < tr.length ∧ node.entry ∈ ((game l b A e r).audit (world last).digest).2 ∧
    node.before = tr.take node.index ∧
    node.rawAddress = Work.inputAddress node.entry.input := by
  letI := world last
  have audited := sampled_audit run
  obtain ⟨i,hi,hr⟩ := List.mem_filterMap.mp member
  have index : i < tr.length := List.mem_range.mp hi
  have facts := row_facts hr
  have entry : node.entry ∈ tr := by
    have lookup : tr[i]? = some node.entry := by
      unfold row at hr
      cases h : tr[i]? with
      | none => simp [h] at hr
      | some v =>
        simp [h] at hr
        cases hr
        simp
    exact List.mem_of_getElem? lookup
  rcases facts with ⟨position, before, address, _, _, _⟩
  refine ⟨position ▸ index, ?_, ?_, address⟩
  · simpa only [audited] using entry
  simpa only [position] using before

/-- Every row of an actual key-generation trace carries the public seed in
    its serialized input. This certifies a real source label, while the
    candidate-parent edges still need constructor-level causal proofs. -/
theorem keygen_graph_public_seed {sk prf seed : Node} {l : Layout} {ds k tr last}
    (ran : (Oracle.generateKey (query .keygen) sk prf seed l).sample ⟨[],ds⟩ =
      some (k,tr,last)) {node : ProvenanceRow}
    (member : node ∈ actualGraph k.publicKey [] [sk,prf,seed] tr) :
    seed ∈ node.seedCandidates := by
  obtain ⟨i,_,hr⟩ := List.mem_filterMap.mp member
  have facts := row_facts hr
  have lookup := row_entry hr
  have source := Work.keygen_sample_seed_domain ran (List.mem_map_of_mem (List.mem_of_getElem? lookup))
  have contains : containsBytes node.entry.input seed.val = true := by
    apply containsBytes_of_prefix
    simpa [seed.property] using source
  rw [facts.2.2.2.2.1]
  exact List.mem_filter.mpr ⟨by simp,contains⟩

/-- No key-generation row in the depth-eight UXMSS profile is a cache replay.
    This is a property of the sampled execution, not merely of the syntax. -/
theorem ux_keygen_graph_fresh {sk prf seed : Node} {l : Layout} {ds k tr last}
    (shape : l.shape = .ux) (depth : l.depth = 8)
    (ran : (Oracle.generateKey (query .keygen) sk prf seed l).sample ⟨[],ds⟩ =
      some (k,tr,last)) {node : ProvenanceRow}
    (member : node ∈ actualGraph k.publicKey [] [sk,prf,seed] tr) :
    node.cacheReplay = false := by
  obtain ⟨i,_,hr⟩ := List.mem_filterMap.mp member
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp (row_entry hr)
  have unique : (tr.map Entry.input).Nodup := by
    have uniqueAudit := Work.ux_keygen_unique (world last).digest sk prf seed l shape depth
    simpa only [sampled_audit ran] using uniqueAudit
  rw [row_replay hr]
  simpa only [eq] using no_replay_of_unique unique hi

end Shrincs.Security.ROM.FirstHidden
