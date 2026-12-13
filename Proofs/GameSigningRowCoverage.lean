import Proofs.SigningRowCoverage
import Proofs.KeygenPhase

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
attribute [local irreducible] Oracle.generateKey

/-- A signing-phase row in a completed Bitcoin-game sample occurs inside the
    adaptive interaction. Key generation has only keygen rows and final
    inspection has only ordinary rows. -/
theorem sampled_game_signing_row_in_interaction
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last))
    (row : Entry) (member : row ∈ tr)
    (phase : row.phase = .signing) :
    let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
    let gen := Oracle.generateKey (query .keygen)
      (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
    ∃ key keyTrace afterKey interTrace afterInter result finalTrace,
      gen.sample ⟨[],ds⟩ = some (key,keyTrace,afterKey) ∧
      (interact key b (b.stateful+b.stateless+b.hash+1) {}
        (A r key.publicKey.bytes)).sample afterKey =
        some (result,interTrace,afterInter) ∧
      (finish key.publicKey result).sample afterInter =
        some (out,finalTrace,last) ∧
      tr = keyTrace ++ interTrace ++ finalTrace ∧
      row ∈ interTrace := by
  let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
  let gen := Oracle.generateKey (query .keygen)
    (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
  obtain ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    _,genRun,interRun,finishRun,traceEq,_,_,_⟩ :=
    sampled_game_all_selected run
  have keyPhase : ∀ entry ∈ keyTrace, entry.phase = .keygen :=
    sampled_generate_key_phase .keygen
      (node (e.val/2^256)) (node (e.val/2^128)) (node e.val)
      l ⟨[],ds⟩ genRun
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
  have inInter : row ∈ interTrace := by
    rcases split with inKey | inInter | inFinal
    · rw [keyPhase row inKey] at phase
      cases phase
    · exact inInter
    · have ord := finishOrd row inFinal
      rw [phase] at ord
      cases ord
  exact ⟨key,keyTrace,afterKey,interTrace,afterInter,result,
    finalTrace,genRun,interRun,finishRun,traceEq,inInter⟩

/-- Every actual Bitcoin-game signing row, including a row from a failed
    attempt, has a selected source expression in an embedded signer segment. -/
theorem sampled_game_signing_row_selected
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last))
    (row : Entry) (member : row ∈ tr)
    (phase : row.phase = .signing) :
    ∃ key keyTrace afterKey interTrace afterInter result finalTrace,
      ∃ segment : Trace × List (OriginExpr × Entry),
        (interact key b (b.stateful+b.stateless+b.hash+1) {}
          (A r key.publicKey.bytes)).sample afterKey =
          some (result,interTrace,afterInter) ∧
        tr = keyTrace ++ interTrace ++ finalTrace ∧
        segment ∈ selectedSignSegments key b (world afterInter).digest
          (b.stateful+b.stateless+b.hash+1) {}
          (A r key.publicKey.bytes) keyTrace ∧
        SelectedRows key segment.1 segment.2 ∧
        row ∈ segment.2.map Prod.snd ∧
        ∃ suffix, tr = segment.1 ++ segment.2.map Prod.snd ++ suffix := by
  obtain ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    _,interRun,_,traceEq,inInter⟩ :=
    sampled_game_signing_row_in_interaction run row member phase
  obtain ⟨segment,segmentMem,rowMem⟩ :=
    sampled_interact_signing_row_selected interRun keyTrace row inInter phase
  obtain ⟨selected,suffix,embedded⟩ :=
    sampled_selected_adaptive_segments interRun keyTrace segment segmentMem
  refine ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    segment,interRun,traceEq,segmentMem,selected,rowMem,
    suffix ++ finalTrace,?_⟩
  rw [traceEq]
  simpa [List.append_assoc] using
    congrArg (fun xs => xs ++ finalTrace) embedded

end Shrincs.Security.ROM.FirstHidden
