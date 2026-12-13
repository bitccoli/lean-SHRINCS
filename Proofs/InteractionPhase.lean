import Proofs.SignerPhase
import Proofs.JointStopFirstUse
import Init.Tactics

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Neither an adversarial hash call nor signing nor candidate verification
    uses the key-generation phase. -/
def NoKeygen (p : Query α) : Prop :=
  ∀ H row, row ∈ (p.audit H).2 → row.phase ≠ .keygen

theorem noKeygen_pure (value : α) : NoKeygen (.done value) := by
  intro H row member
  cases member

theorem noKeygen_bind (p : Query α) (f : α → Query β)
    (front : NoKeygen p) (back : ∀ value, NoKeygen (f value)) :
    NoKeygen (p >>= f) := by
  intro H row member
  rw [audit_bind] at member
  exact (List.mem_append.mp member).elim
    (front H row) (back _ H row)

theorem noKeygen_of_phase (p : Query α) (role : Phase)
    (different : role ≠ .keygen)
    (only : PhaseOnly role p) : NoKeygen p := by
  intro H row member
  rw [only H row member]
  exact different

theorem noKeygen_of_ordOnly (p : Query α) (ord : OrdOnly p) :
    NoKeygen p := by
  intro H row member
  have ordinaryRow := ord.audit_rows_ordinary H row member
  cases phase : row.phase <;> simp [ordinary,phase] at ordinaryRow ⊢

/-- Every admitted request, including failures and exhausted branches, has
    no key-generation oracle row in the adaptive interaction. -/
theorem interact_no_keygen (k : StatefulSecretKey) (b : Budget) :
    ∀ fuel t program, NoKeygen (interact k b fuel t program) := by
  intro fuel
  induction fuel with
  | zero =>
      intro t program
      exact noKeygen_pure none
  | succ fuel ih =>
      intro t program
      cases program with
      | finish candidate =>
          simp only [interact]
          apply noKeygen_bind
            (Oracle.verify (query .verification) candidate.message
              candidate.signature candidate.context k.publicKey.bytes)
          · exact noKeygen_of_ordOnly _
              (ordOnly_verify candidate.message candidate.signature
                candidate.context k.publicKey.bytes)
          · intro ok
            exact noKeygen_pure _
      | hash input next =>
          simp only [interact]
          split
          · exact noKeygen_pure none
          · apply noKeygen_bind (query .direct input)
            · exact noKeygen_of_phase _ .direct (by decide)
                (phase_query .direct input)
            · intro digest
              exact ih _ _
      | sign request next =>
          simp only [interact]
          split
          all_goals
            split
            · exact noKeygen_pure none
            · apply noKeygen_bind
              · exact noKeygen_of_phase _ .signing (by decide)
                  (phase_sign .signing request.message request.context k _ _)
              · intro result
                exact ih _ _

theorem sampled_interact_no_keygen
    {k : StatefulSecretKey} {b : Budget} {fuel : Nat}
    {t : Transcript} {program : Program} {start last : Table}
    {out : Option (Transcript × Triple × Bool)} {tr : Trace}
    (run : (interact k b fuel t program).sample start =
      some (out,tr,last)) :
    ∀ row ∈ tr, row.phase ≠ .keygen := by
  have audited := sampled_audit run
  intro row member
  exact interact_no_keygen k b fuel t program
    (world last).digest row (by rw [audited]; exact member)

/-- Every key-generation row of a sampled Bitcoin game is in the selected
    key-generation prefix. Neither later signing nor final inspection can
    introduce a key-generation phase row. -/
theorem sampled_game_keygen_row_selected
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last))
    (row : Entry) (member : row ∈ tr)
    (phase : row.phase = .keygen) :
    ∃ (key : StatefulSecretKey) (rows : List (OriginExpr × Entry)),
      SelectedRows key [] rows ∧ row ∈ rows.map Prod.snd ∧
      ∃ suffix, tr = rows.map Prod.snd ++ suffix := by
  obtain ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    keyRows,_,interRun,finishRun,traceEq,selected,keyRowsEq,_⟩ :=
    sampled_game_all_selected run
  have interNo := sampled_interact_no_keygen interRun
  have finishOrd : ∀ entry ∈ finalTrace,
      ordinary entry.phase = true := by
    intro entry mem
    have audited := sampled_audit finishRun
    have memAudit : entry ∈
        ((finish key.publicKey result).audit (world last).digest).2 := by
      rw [audited]
      exact mem
    exact (ordOnly_finish key.publicKey result).audit_rows_ordinary
      (world last).digest entry memAudit
  have split : row ∈ keyTrace ∨ row ∈ interTrace ∨
      row ∈ finalTrace := by
    rw [traceEq] at member
    simpa only [List.mem_append,or_assoc] using member
  have inKey : row ∈ keyTrace := by
    rcases split with inKey | inInter | inFinal
    · exact inKey
    · exact False.elim ((interNo row inInter) phase)
    · have ord := finishOrd row inFinal
      rw [phase] at ord
      cases ord
  refine ⟨key,keyRows,selected,?_,interTrace ++ finalTrace,?_⟩
  · rw [keyRowsEq]
    exact inKey
  · rw [keyRowsEq,traceEq]
    simp only [List.append_assoc]

/-- A private reuse stop cannot occur in key generation: its prior ordinary
    query lies before the stopping row, whereas key generation is the first,
    wholly private segment of the sampled game. -/
theorem sampled_game_prequery_role_signing
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last))
    (release : Disclosure) {past : Trace} {role : Phase} {a : Bytes}
    (stop : jointStopped release (game l b A e r) ⟨[],ds⟩ [] =
      .prequeryReuse past role a) :
    role = .signing := by
  obtain ⟨before,row,after,split,pastEq,rowRole,_⟩ :=
    joint_stop_sample_row release run (Or.inr stop)
  obtain ⟨privateRole,⟨earlier,prior,ordinaryEarlier,_⟩,_⟩ :=
    joint_prequery_prior_public release stop
  have earlierBefore : earlier ∈ before := by
    rw [pastEq] at prior
    simpa only [List.append_nil,List.mem_reverse] using prior
  obtain ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    keyRows,genRun,interRun,finishRun,traceEq,_,_,_⟩ :=
    sampled_game_all_selected run
  let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
  have keyPhase : ∀ entry ∈ keyTrace, entry.phase = .keygen :=
    sampled_generate_key_phase .keygen
      (node (e.val/2^256)) (node (e.val/2^128)) (node e.val)
      l ⟨[],ds⟩ genRun
  have keyLen : keyTrace.length ≤ before.length := by
    by_cases hGoal : keyTrace.length ≤ before.length
    · exact hGoal
    exfalso
    have h : before.length ≤ keyTrace.length := Nat.le_of_lt (Nat.lt_of_not_ge hGoal)
    have takeBefore : tr.take before.length = before := by
      rw [split]
      simp
    have takeKey : tr.take before.length = keyTrace.take before.length := by
      rw [traceEq]
      simp [List.take_append_of_le_length h]
    have priorKey : earlier ∈ keyTrace := by
      have memTake : earlier ∈ keyTrace.take before.length := by
        rw [← takeKey,takeBefore]
        exact earlierBefore
      exact List.mem_of_mem_take memTake
    rw [keyPhase earlier priorKey] at ordinaryEarlier
    cases ordinaryEarlier
  have rowAt : tr[before.length]? = some row := by
    rw [split,List.getElem?_append_right (by omega)]
    simp
  have rowLater : row ∈ interTrace ++ finalTrace := by
    rw [traceEq] at rowAt
    rw [List.append_assoc] at rowAt
    rw [List.getElem?_append_right keyLen] at rowAt
    exact List.mem_of_getElem? rowAt
  have interNo := sampled_interact_no_keygen interRun
  have finishOrd : ∀ entry ∈ finalTrace,
      ordinary entry.phase = true := by
    intro entry mem
    have audited := sampled_audit finishRun
    have memAudit : entry ∈
        ((finish key.publicKey result).audit (world last).digest).2 := by
      rw [audited]
      exact mem
    exact (ordOnly_finish key.publicKey result).audit_rows_ordinary
      (world last).digest entry memAudit
  have notKeygen : row.phase ≠ .keygen := by
    rcases List.mem_append.mp rowLater with inInter | inFinal
    · exact interNo row inInter
    · have ord := finishOrd row inFinal
      intro eq
      rw [eq] at ord
      cases ord
  have notOrdinary : ordinary row.phase = false := by
    simpa [rowRole] using privateRole
  cases hPhase : row.phase with
  | keygen => exact False.elim (notKeygen hPhase)
  | signing => exact rowRole.symm.trans hPhase
  | direct => simp [ordinary,hPhase] at notOrdinary
  | verification => simp [ordinary,hPhase] at notOrdinary

end Shrincs.Security.ROM.FirstHidden
