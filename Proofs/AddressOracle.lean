import Proofs.CachedReplay
import Proofs.OraclePatching
import Proofs.UxMultiDrawPrivacy

namespace Shrincs.Security.Work
open Shared Replay

/-- The completed keygen cache viewed by compressed address. Address
    uniqueness makes this a table of draw coordinates rather than raw inputs. -/
def addressCache (trace : Trace) : List (Bytes × Digest) :=
  trace.map fun row => (inputAddress row.input,row.output)

def addressWorld (trace : Trace) (input : Bytes) : Digest :=
  ((addressCache trace).lookup (inputAddress input)).getD
    ⟨List.replicate 32 0,by simp⟩

/-- Address order and output order determine the address-indexed cache. Raw
    input bytes may differ between the two traces. -/
theorem addressCache_eq_of_maps {left right : Trace}
    (addresses : left.map (inputAddress ∘ Entry.input) =
      right.map (inputAddress ∘ Entry.input))
    (outputs : left.map Entry.output = right.map Entry.output) :
    addressCache left = addressCache right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rfl
      | cons row rest => simp at addresses
  | cons row rest ih =>
      cases right with
      | nil => simp at addresses
      | cons other more =>
          simp only [List.map_cons,List.cons.injEq] at addresses outputs
          obtain ⟨address,tailAddress⟩ := addresses
          obtain ⟨output,tailOutput⟩ := outputs
          change inputAddress row.input = inputAddress other.input at address
          simp only [addressCache,List.map_cons,List.cons.injEq,
            Prod.mk.injEq]
          exact ⟨⟨address,output⟩,ih tailAddress tailOutput⟩

theorem addressWorld_eq_of_maps {left right : Trace}
    (addresses : left.map (inputAddress ∘ Entry.input) =
      right.map (inputAddress ∘ Entry.input))
    (outputs : left.map Entry.output = right.map Entry.output)
    (input : Bytes) :
    addressWorld left input = addressWorld right input := by
  simp [addressWorld,addressCache_eq_of_maps addresses outputs]

theorem addressCache_row {trace : Trace}
    (distinct : (trace.map (inputAddress ∘ Entry.input)).Nodup)
    {row : Entry} (member : row ∈ trace) :
    (addressCache trace).lookup (inputAddress row.input) =
      some row.output := by
  induction trace with
  | nil => cases member
  | cons head tail ih =>
      obtain ⟨away,tailDistinct⟩ := List.nodup_cons.mp distinct
      rcases List.mem_cons.mp member with same | rest
      · subst row
        simp [addressCache]
      · have different : inputAddress row.input ≠
            inputAddress head.input := by
          intro equal
          apply away
          have rowAddress : inputAddress row.input ∈
              tail.map (inputAddress ∘ Entry.input) :=
            List.mem_map_of_mem rest
          rwa [equal] at rowAddress
        simpa [addressCache,List.lookup_cons,
          beq_eq_false_iff_ne.mpr different] using ih tailDistinct rest

theorem addressWorld_row {trace : Trace}
    (distinct : (trace.map (inputAddress ∘ Entry.input)).Nodup)
    {row : Entry} (member : row ∈ trace) :
    addressWorld trace row.input = row.output := by
  simp [addressWorld,addressCache_row distinct member]

/-- On every keygen input, the raw cache oracle agrees with the address
    oracle built from the same sampled trace. Signing replay can therefore be
    evaluated by fixed addresses even when descendant raw keys mutate. -/
theorem keygen_world_eq_addressWorld {keygen : Query α}
    {ds : List Digest} {key : α} {trace : Trace} {afterKey : Table}
    (run : keygen.sample ⟨[],ds⟩ = some (key,trace,afterKey))
    (distinct : (trace.map (inputAddress ∘ Entry.input)).Nodup)
    {input : Bytes}
    (member : input ∈ inputs (ROM.world afterKey).digest keygen) :
    (ROM.world afterKey).digest input = addressWorld trace input := by
  have audited := ROM.sampled_audit run
  have covered : input ∈ trace.map Entry.input := by
    simpa [inputs,audited] using member
  obtain ⟨row,rowMember,rowInput⟩ := List.mem_map.mp covered
  have cached := keygen_row_cached run rowMember
  rw [← rowInput]
  change (afterKey.answers.lookup row.input).getD _ = addressWorld trace row.input
  rw [cached]
  exact (addressWorld_row distinct rowMember).symm

/-- A cached signing subprogram has the same result when evaluated against
    the keygen table or against its address-indexed projection. The latter
    does not depend on the raw payload bytes of replayed calls. -/
theorem replay_read_by_address {keygen : Query β} {p : Query α}
    {ds : List Digest} {key : β} {trace : Trace} {afterKey : Table}
    (run : keygen.sample ⟨[],ds⟩ = some (key,trace,afterKey))
    (distinct : (trace.map (inputAddress ∘ Entry.input)).Nodup)
    (subset : inputs (ROM.world afterKey).digest p ⊆
      inputs (ROM.world afterKey).digest keygen) :
    p.read (ROM.world afterKey).digest = p.read (addressWorld trace) := by
  have same := ROM.FirstHidden.audit_eq_of_answers_on_trace p
    (ROM.world afterKey).digest (addressWorld trace) (by
      intro row member
      exact keygen_world_eq_addressWorld run distinct
        (subset (by exact List.mem_map_of_mem member)))
  simpa only [audit_read] using congrArg Prod.fst same

inductive RowsAlignedAway (changed : Bytes) : Trace → Trace → Prop where
  | nil : RowsAlignedAway changed [] []
  | cons {old new : Entry} {oldTail newTail : Trace}
      (sameAddress : inputAddress old.input = inputAddress new.input)
      (sameOutput : inputAddress old.input ≠ changed →
        old.output = new.output)
      (tail : RowsAlignedAway changed oldTail newTail) :
      RowsAlignedAway changed (old::oldTail) (new::newTail)

theorem rowsAlignedAway_of_indexed {left right : Trace}
    {changed : Bytes}
    (sameAddresses : left.map (inputAddress ∘ Entry.input) =
      right.map (inputAddress ∘ Entry.input))
    (sameOutputs : ∀ index : Nat,
      (left.map (inputAddress ∘ Entry.input))[index]? ≠ some changed →
      (left.map Entry.output)[index]? =
        (right.map Entry.output)[index]?) :
    RowsAlignedAway changed left right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => exact .nil
      | cons row rest => simp at sameAddresses
  | cons old oldTail ih =>
      cases right with
      | nil => simp at sameAddresses
      | cons new newTail =>
          simp only [List.map_cons,List.cons.injEq] at sameAddresses
          obtain ⟨headAddress,tailAddresses⟩ := sameAddresses
          apply RowsAlignedAway.cons headAddress
          · intro away
            have atZero := sameOutputs 0 (by simpa using away)
            simpa using atZero
          · apply ih tailAddresses
            intro index away
            have atNext := sameOutputs (index+1) (by simpa using away)
            simpa using atNext

/-- Two keygen traces agree as address oracles outside one possibly changed
    draw address when corresponding rows retain the same digest there. -/
theorem addressCache_lookup_aligned_away {left right : Trace}
    {changed address : Bytes}
    (aligned : RowsAlignedAway changed left right)
    (away : address ≠ changed) :
    (addressCache left).lookup address =
      (addressCache right).lookup address := by
  induction aligned with
  | nil => rfl
  | @cons old new oldTail newTail sameAddress sameOutput rest ih =>
      by_cases here : address = inputAddress old.input
      · have unchanged : old.output = new.output :=
          sameOutput (by simpa [← here] using away)
        simp [addressCache,← here,
          ← sameAddress,unchanged]
      · have rightAway : address ≠ inputAddress new.input := by
          rwa [← sameAddress]
        simpa [addressCache,List.lookup_cons,
          beq_eq_false_iff_ne.mpr here,
          beq_eq_false_iff_ne.mpr rightAway] using ih

theorem addressWorld_aligned_away {left right : Trace}
    {changed input : Bytes}
    (aligned : RowsAlignedAway changed left right)
    (away : inputAddress input ≠ changed) :
    addressWorld left input = addressWorld right input := by
  unfold addressWorld
  rw [addressCache_lookup_aligned_away aligned away]

/-- Replacing one tape draw changes the address-indexed keygen oracle only
    at the address occupying that draw coordinate. No raw-input equality is
    needed for later rows. -/
theorem rowsAlignedAway_of_one_draw {left right : Trace}
    {draws : List Digest} {cap index : Nat} {replacement : Digest}
    {changed : Bytes}
    (sameAddresses : left.map (inputAddress ∘ Entry.input) =
      right.map (inputAddress ∘ Entry.input))
    (oldOutputs : left.map Entry.output = draws.take cap)
    (newOutputs : right.map Entry.output =
      (draws.set index replacement).take cap)
    (changedAt : (left.map (inputAddress ∘ Entry.input))[index]? =
      some changed) :
    RowsAlignedAway changed left right := by
  apply rowsAlignedAway_of_indexed sameAddresses
  intro coordinate away
  have different : index ≠ coordinate := by
    intro equal
    subst coordinate
    exact away changedAt
  rw [oldOutputs,newOutputs,List.getElem?_take,List.getElem?_take,
    List.getElem?_set_ne different]

/-- The actual depth-eight UXMSS key generator admits an address-based
    coupling after one nonroot draw is resampled. The two raw cache tables may
    have different keys, but their address oracles agree away from that row. -/
theorem ux_nonroot_address_worlds (sk prf seed : Node)
    (layout : Layout) (shape : layout.shape = .ux)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : uxKeygenDraws ≤ ds.length)
    {key : StatefulSecretKey} {trace : Trace} {afterKey : Table}
    (run : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (key,trace,afterKey))
    (index : Nat)
    (notSl : index ≠ 287742) (notSf : index ≠ 292367)
    (replacement : Digest) (changed : Bytes)
    (changedAt :
      (trace.map (inputAddress ∘ Entry.input))[index]? = some changed) :
    ∃ newTrace newTable,
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample
        ⟨[],ds.set index replacement⟩ =
          some (key,newTrace,newTable) ∧
      RowsAlignedAway changed trace newTrace ∧
      ∀ input, inputAddress input ≠ changed →
        addressWorld trace input = addressWorld newTrace input := by
  have nonroot : ∀ patch ∈ [(index,replacement)],
      patch.1 ≠ 287742 ∧ patch.1 ≠ 292367 := by
    intro patch member
    simp only [List.mem_singleton] at member
    subst patch
    exact ⟨notSl,notSf⟩
  obtain ⟨newTrace,newTable,newRun,sameAddresses,oldOutputs,newOutputs⟩ :=
    ux_nonroot_draws_aligned sk prf seed layout shape depth
      length run [(index,replacement)] nonroot
  have patched : patchDraws ds [(index,replacement)] =
      ds.set index replacement := rfl
  rw [patched] at newRun newOutputs
  have aligned := rowsAlignedAway_of_one_draw sameAddresses
    oldOutputs newOutputs changedAt
  exact ⟨newTrace,newTable,newRun,aligned,
    fun input away => addressWorld_aligned_away aligned away⟩

/-- Corresponding cached keygen calls answer identically after one hidden
    draw changes, provided their address is not that draw's address. This is
    the relation needed by the signing opening and shortened WOTS chains. -/
theorem ux_nonroot_replay_answers (sk prf seed : Node)
    (layout : Layout) (shape : layout.shape = .ux)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : uxKeygenDraws ≤ ds.length)
    {key : StatefulSecretKey} {trace : Trace} {afterKey : Table}
    (run : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (key,trace,afterKey))
    (index : Nat) (notSl : index ≠ 287742)
    (notSf : index ≠ 292367)
    (replacement : Digest) (changed : Bytes)
    (changedAt :
      (trace.map (inputAddress ∘ Entry.input))[index]? = some changed) :
    ∃ newTrace newTable,
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample
        ⟨[],ds.set index replacement⟩ =
          some (key,newTrace,newTable) ∧
      ∀ {oldInput newInput : Bytes},
        oldInput ∈ inputs (ROM.world afterKey).digest
          (Oracle.generateKey (query .keygen) sk prf seed layout) →
        newInput ∈ inputs (ROM.world newTable).digest
          (Oracle.generateKey (query .keygen) sk prf seed layout) →
        inputAddress oldInput = inputAddress newInput →
        inputAddress oldInput ≠ changed →
        (ROM.world afterKey).digest oldInput =
          (ROM.world newTable).digest newInput := by
  obtain ⟨newTrace,newTable,newRun,aligned,_⟩ :=
    ux_nonroot_address_worlds sk prf seed layout shape depth
      length run index notSl notSf replacement changed changedAt
  have oldDistinct :
      (trace.map (inputAddress ∘ Entry.input)).Nodup := by
    have unique := ux_keygen_addresses_unique
      (ROM.world afterKey).digest sk prf seed layout shape depth
    simpa [addresses,ROM.sampled_audit run] using unique
  have newDistinct :
      (newTrace.map (inputAddress ∘ Entry.input)).Nodup := by
    have unique := ux_keygen_addresses_unique
      (ROM.world newTable).digest sk prf seed layout shape depth
    simpa [addresses,ROM.sampled_audit newRun] using unique
  refine ⟨newTrace,newTable,newRun,?_⟩
  intro oldInput newInput oldMember newMember sameAddress away
  calc
    (ROM.world afterKey).digest oldInput = addressWorld trace oldInput :=
      keygen_world_eq_addressWorld run oldDistinct oldMember
    _ = addressWorld trace newInput := by
      simp only [addressWorld,sameAddress]
    _ = addressWorld newTrace newInput :=
      addressWorld_aligned_away aligned (by rwa [← sameAddress])
    _ = (ROM.world newTable).digest newInput :=
      (keygen_world_eq_addressWorld newRun newDistinct newMember).symm

end Shrincs.Security.Work
