import Proofs.KeygenDisclosure
import Proofs.KeygenAddresses

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option exponentiation.threshold 512
attribute [local irreducible] Oracle.generateKey

section Clock
variable [HashSemantics]
/-- The initial response clock used by the Bitcoin disclosure schedule. -/
def bitcoinKeygenClock (l : Layout) (e : Fin (2^384)) : Nat :=
  let key := keyFromTape l e
  ((Oracle.generateKey (query .keygen)
    key.skSeed key.skPrf key.publicKey.seed l).audit evalHash).2.length
end Clock

/-- In a completed sampled Bitcoin game, the schedule's key-generation clock
    is the length of the actual sampled key-generation trace. The proof uses
    the final shared table, which agrees on every row of that prefix. -/
theorem sampled_game_keygen_clock
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last)) :
    let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
    let gen := Oracle.generateKey (query .keygen)
      (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
    ∃ key keyTrace afterKey keyRows,
      gen.sample ⟨[],ds⟩ = some (key,keyTrace,afterKey) ∧
      SelectedRows key [] keyRows ∧
      keyRows.map Prod.snd = keyTrace ∧
      (∃ suffix, tr = keyTrace ++ suffix) ∧
      @bitcoinKeygenClock (world last) l e = keyTrace.length ∧
      ∀ event ∈ @bitcoinSchedule (world last) n l b A e r,
        keyTrace.length ≤ event.1 := by
  letI := world last
  obtain ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    keyRows,genRun,_,_,traceEq,selected,projection,_⟩ :=
    sampled_game_all_selected run
  let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
  let gen := Oracle.generateKey (query .keygen)
    (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
  have agreed (entry : Entry) (member : entry ∈ keyTrace) :
      (world last).digest entry.input = entry.output := by
    have inFull : entry ∈ tr := by
      rw [traceEq]
      exact List.mem_append_left _
        (List.mem_append_left _ member)
    change (last.answers.lookup entry.input).getD _ = entry.output
    rw [(sample_lookup run).1 entry inFull]
    rfl
  have audited : gen.audit (world last).digest = (key,keyTrace) :=
    audit_of_sample genRun (world last).digest agreed
  have sameProgram :
      (Oracle.generateKey (query .keygen)
        (@keyFromTape (world last) l e).skSeed
        (@keyFromTape (world last) l e).skPrf
        (@keyFromTape (world last) l e).publicKey.seed l) = gen := by
    rfl
  have clock : @bitcoinKeygenClock (world last) l e =
      keyTrace.length := by
    change (Query.audit (world last).digest
      (Oracle.generateKey (query .keygen)
        (@keyFromTape (world last) l e).skSeed
        (@keyFromTape (world last) l e).skPrf
        (@keyFromTape (world last) l e).publicKey.seed l)).2.length =
        keyTrace.length
    rw [sameProgram,audited]
  refine ⟨key,keyTrace,afterKey,keyRows,genRun,selected,projection,
    ⟨interTrace ++ finalTrace,by
      simpa [List.append_assoc] using traceEq⟩,
    clock,?_⟩
  intro event member
  have after := @bitcoin_schedule_after_keygen (world last) n
    l b A e r event member
  change @bitcoinKeygenClock (world last) l e ≤ event.1 at after
  rw [clock] at after
  exact after

/-- On the actual sampled Bitcoin game, a compressed address selects at most
    one row of the complete depth-eight key-generation prefix. This selector
    is stable even when later signing and public queries extend the trace. -/
theorem sampled_game_keygen_address_selector
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (shape : l.shape = .ux ∨ l.shape = .bx) (depth : l.depth = 8)
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last)) :
    let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
    let gen := Oracle.generateKey (query .keygen)
      (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
    ∃ key keyTrace afterKey,
      gen.sample ⟨[],ds⟩ = some (key,keyTrace,afterKey) ∧
      (∃ suffix, tr = keyTrace ++ suffix) ∧
      (keyTrace.map (Work.inputAddress ∘ Entry.input)).Nodup ∧
      ∀ first ∈ keyTrace, ∀ second ∈ keyTrace,
        Work.inputAddress first.input = Work.inputAddress second.input →
          first = second := by
  obtain ⟨key,keyTrace,afterKey,keyRows,genRun,_,_,embedded,_,_⟩ :=
    sampled_game_keygen_clock run
  have audited := sampled_audit genRun
  have distinct : (Work.addresses (world afterKey).digest
      (Oracle.generateKey (query .keygen)
        (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node)
        (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node)
        (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) l)).Nodup := by
    rcases shape with ux | bx
    · exact Work.ux_keygen_addresses_unique (world afterKey).digest
        _ _ _ l ux depth
    · exact Work.bx_keygen_addresses_unique (world afterKey).digest
        _ _ _ l bx depth
  simp only [Work.addresses] at distinct
  rw [audited] at distinct
  refine ⟨key,keyTrace,afterKey,genRun,embedded,distinct,?_⟩
  intro first firstRow second secondRow same
  exact Work.address_selects_unique_row distinct firstRow secondRow same

/-- The actual sampled Bitcoin game's key-generation byte edges are not
    explicitly released at their use sites, under that same game's ideal
    oracle and response schedule. The eventual roots still need a deferred
    resampling argument for the first-hidden-query probability. -/
theorem sampled_game_keygen_edges_not_explicitly_known
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last)) :
    let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
    let gen := Oracle.generateKey (query .keygen)
      (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
    ∃ key keyTrace afterKey keyRows,
      gen.sample ⟨[],ds⟩ = some (key,keyTrace,afterKey) ∧
      keyRows.map Prod.snd = keyTrace ∧
      (∃ suffix, tr = keyTrace ++ suffix) ∧
      ∀ edge ∈ selectedByteEdges key [] keyRows,
        @ByteEdge.explicitlyKnown (world last) key.publicKey
          (@bitcoinSchedule (world last) n l b A e r)
          keyTrace.length keyTrace edge = false := by
  obtain ⟨key,keyTrace,afterKey,keyRows,genRun,selected,projection,
    embedded,_,after⟩ := sampled_game_keygen_clock run
  letI := world last
  refine ⟨key,keyTrace,afterKey,keyRows,genRun,projection,embedded,?_⟩
  exact sampled_keygen_edges_not_explicitly_known .keygen rfl
    (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node)
    (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node)
    (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node)
    l ⟨[],ds⟩ genRun keyRows selected projection
    (@bitcoinSchedule (world last) n l b A e r) after

end Shrincs.Security.ROM.FirstHidden
