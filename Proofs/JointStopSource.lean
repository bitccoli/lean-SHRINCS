import Proofs.InteractionPhase
import Proofs.SelectedRowLookup

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512

/-- An actual private game row is backed by an origin expression chosen before
    its oracle reply, in an embedded key-generation or signing segment. -/
def PrivateSelectedSource (tr : Trace) (row : Entry) : Prop :=
  ∃ (key : StatefulSecretKey) (pre : Trace)
      (rows : List (OriginExpr × Entry)) (suffix : Trace),
    SelectedRows key pre rows ∧
    row ∈ rows.map Prod.snd ∧
    tr = pre ++ rows.map Prod.snd ++ suffix

/-- Locate the exact private trace row inside its selected segment and expose
    one live source byte. This records the causal expression at the row's
    actual chronological prefix; it makes no secrecy claim about that byte. -/
theorem PrivateSelectedSource.locate
    {tr : Trace} {row : Entry}
    (source : PrivateSelectedSource tr row) :
    ∃ (key : StatefulSecretKey) (pre : Trace)
        (rows before after : List (OriginExpr × Entry))
        (expr : OriginExpr) (suffix : Trace),
      tr = pre ++ rows.map Prod.snd ++ suffix ∧
      rows = before ++ (expr,row) :: after ∧
      tr[pre.length + before.length]? = some row ∧
      row.input = expr.eval key (pre ++ before.map Prod.snd) ∧
      expr.WellFormed (pre ++ before.map Prod.snd)
        (pre ++ before.map Prod.snd).length ∧
      ∃ position byteSource,
        (position,byteSource) ∈ expr.byteSources key
          (pre ++ before.map Prod.snd) ∧
        position < row.input.length := by
  obtain ⟨key,pre,rows,suffix,selected,member,embedded⟩ := source
  obtain ⟨pair,pairMem,pairEq⟩ := List.mem_map.mp member
  obtain ⟨expr,entry⟩ := pair
  cases pairEq
  obtain ⟨before,after,split,input,well,active⟩ :=
    selected.locate key pre rows expr entry pairMem
  obtain ⟨position,byteSource,byteMem⟩ :=
    (expr.active_iff_byte_source key (pre ++ before.map Prod.snd)).mp active
  have located := selected_signer_row_global_index tr
    (pre,rows.map Prod.snd) suffix rows before after expr entry
    embedded rfl split
  refine ⟨key,pre,rows,before,after,expr,suffix,embedded,split,
    located,input,well,position,byteSource,byteMem,?_⟩
  rw [input]
  exact expr.byte_source_position_lt key
    (pre ++ before.map Prod.snd) byteMem

theorem sampled_game_private_row_selected
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last))
    (row : Entry) (member : row ∈ tr)
    (privateRole : ordinary row.phase = false) :
    PrivateSelectedSource tr row := by
  cases phase : row.phase with
  | keygen =>
      obtain ⟨key,rows,selected,rowMem,suffix,embedded⟩ :=
        sampled_game_keygen_row_selected run row member phase
      exact ⟨key,[],rows,suffix,selected,rowMem,by simpa using embedded⟩
  | signing =>
      obtain ⟨key,_,_,_,afterInter,_,_,segment,_,_,segmentMem,
        selected,rowMem,suffix,embedded⟩ :=
        sampled_game_signing_row_selected run row member phase
      exact ⟨key,segment.1,segment.2,suffix,selected,rowMem,embedded⟩
  | direct => simp [ordinary,phase] at privateRole
  | verification => simp [ordinary,phase] at privateRole

/-- A hidden public cache hit has an earlier private producer with selected
    byte provenance in the complete sampled game. -/
theorem sampled_game_hidden_prior_selected
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last))
    (release : Disclosure) {past : Trace} {role : Phase} {a : Bytes}
    (hit : jointStopped release (game l b A e r) ⟨[],ds⟩ [] =
      .hiddenHit past role a) :
    ∃ (producer : Entry), producer.input = a ∧
      PrivateSelectedSource tr producer := by
  obtain ⟨before,row,after,producer,split,earlier,input,privateRole,
    _,_⟩ := joint_hidden_sample_prior_private release run hit
  have member : producer ∈ tr := by
    rw [split]
    exact List.mem_append_left _ earlier
  exact ⟨producer,input,
    sampled_game_private_row_selected run producer member privateRole⟩

/-- For a private reuse of an earlier public query, the stopping consumer is
    a selected signer row. The probability clock remains the earlier public
    query, which may precede intervening signatures. -/
theorem sampled_game_prequery_selected
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last))
    (release : Disclosure) {past : Trace} {role : Phase} {a : Bytes}
    (stop : jointStopped release (game l b A e r) ⟨[],ds⟩ [] =
      .prequeryReuse past role a) :
    ∃ (consumer : Entry), consumer.input = a ∧
      consumer.phase = .signing ∧
      PrivateSelectedSource tr consumer ∧ FirstPublicUse tr a := by
  obtain ⟨before,row,after,split,_,rowRole,rowInput⟩ :=
    joint_stop_sample_row release run (Or.inr stop)
  have signing : role = .signing :=
    sampled_game_prequery_role_signing run release stop
  have member : row ∈ tr := by
    rw [split]
    exact List.mem_append_right _ List.mem_cons_self
  have source := sampled_game_private_row_selected run row member
    (by simp [rowRole,signing,ordinary])
  exact ⟨row,rowInput,rowRole.trans signing,source,
    joint_stop_first_public_use release run (Or.inr stop)⟩

end Shrincs.Security.ROM.FirstHidden
