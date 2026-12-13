import Proofs.SignerPhase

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

end Shrincs.Security.ROM.FirstHidden
