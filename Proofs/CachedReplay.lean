import Proofs.SignCache
import Proofs.SampledReduction
import Proofs.KeygenAddresses

namespace Shrincs.Security.Work
open Shared Replay

/-- A query program whose complete audit is already cached neither consumes
    tape nor changes the table. This applies even when a second program uses
    different raw inputs that occupy corresponding keygen rows. -/
theorem sample_cached (H : Bytes → Digest) (p : Query α) (t : Table)
    (cached : ∀ a ∈ inputs H p, t.answers.lookup a = some (H a)) :
    p.sample t = some ((p.audit H).1,(p.audit H).2,t) := by
  induction p with
  | done v => rfl
  | ask role bs next ih =>
      have head : t.answers.lookup bs = some (H bs) :=
        cached bs (by simp [inputs,Query.audit])
      have tail : ∀ a ∈ inputs H (next (H bs)),
          t.answers.lookup a = some (H a) := by
        intro a ha
        exact cached a (by simpa [inputs,Query.audit] using
          (List.mem_cons_of_mem _ ha))
      simp [Query.sample,answer_cached head,ih (H bs) tail,Query.audit]

/-- Existing cache answers are preserved by any later successful sampled
    program, including direct queries and signing-prefix calls. -/
theorem sample_cached_after {p : Query α} {before after : Table}
    {value : α} {trace : Trace}
    (run : p.sample before = some (value,trace,after))
    {input : Bytes} {digest : Digest}
    (cached : before.answers.lookup input = some digest) :
    after.answers.lookup input = some digest :=
  (sample_lookup run).2 input digest cached

/-- The completed keygen table answers every keygen audit row with the
    digest recorded at that row. -/
theorem keygen_row_cached {p : Query α} {ds : List Digest}
    {value : α} {trace : Trace} {after : Table}
    (run : p.sample ⟨[],ds⟩ = some (value,trace,after))
    {row : Entry} (member : row ∈ trace) :
    after.answers.lookup row.input = some row.output :=
  (sample_lookup run).1 row member

/-- A later table may contain additional public or signing-prefix answers.
    Once it preserves the keygen cache, any program whose audit inputs are
    among the keygen inputs still replays without consuming a fresh digest. -/
theorem replay_from_keygen {keygen : Query β} {p : Query α}
    {ds : List Digest} {key : β} {keyTrace : Trace}
    {afterKey later : Table}
    (keyRun : keygen.sample ⟨[],ds⟩ = some (key,keyTrace,afterKey))
    (preserve : ∀ a d, afterKey.answers.lookup a = some d →
      later.answers.lookup a = some d)
    (subset : inputs (ROM.world afterKey).digest p ⊆
      inputs (ROM.world afterKey).digest keygen) :
    p.sample later = some ((p.audit (ROM.world afterKey).digest).1,
      (p.audit (ROM.world afterKey).digest).2,later) := by
  apply sample_cached (ROM.world afterKey).digest p later
  intro a member
  have audited := ROM.sampled_audit keyRun
  have covered : a ∈ keyTrace.map Entry.input := by
    simpa [inputs,audited] using subset member
  obtain ⟨row,rowMember,rowInput⟩ := List.mem_map.mp covered
  have cached := keygen_row_cached keyRun rowMember
  have value : (ROM.world afterKey).digest a = row.output := by
    rw [← rowInput]
    change (afterKey.answers.lookup row.input).getD _ = row.output
    rw [cached]
    rfl
  rw [value]
  exact preserve _ _ (by simpa [rowInput] using cached)

/-- An audited keygen address names one row. A later signing input known to
    occur in keygen and carrying that address reads the row's stored digest,
    without needing equality of raw inputs across two oracle worlds. -/
theorem replay_value_at_keygen_address {keygen : Query β}
    {ds : List Digest} {key : β} {trace : Trace} {afterKey : Table}
    (keyRun : keygen.sample ⟨[],ds⟩ = some (key,trace,afterKey))
    (distinct : (trace.map (inputAddress ∘ Entry.input)).Nodup)
    {input : Bytes}
    (replayed : input ∈ inputs (ROM.world afterKey).digest keygen)
    {row : Entry} (rowIn : row ∈ trace)
    (address : inputAddress input = inputAddress row.input) :
    (ROM.world afterKey).digest input = row.output := by
  have audited := ROM.sampled_audit keyRun
  have covered : input ∈ trace.map Entry.input := by
    simpa [inputs,audited] using replayed
  obtain ⟨actual,actualIn,actualInput⟩ := List.mem_map.mp covered
  have selected : actual = row := address_selects_unique_row
    distinct actualIn rowIn (by simpa [actualInput] using address)
  subst actual
  have cached := keygen_row_cached keyRun rowIn
  rw [← actualInput]
  change (afterKey.answers.lookup row.input).getD _ = row.output
  rw [cached]
  rfl

end Shrincs.Security.Work
