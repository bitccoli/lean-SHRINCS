import Proofs.OriginAdaptiveSegments
import Proofs.StoppedCoupling

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxHeartbeats 1000000

private theorem OrdOnly.audit_rows_ordinary
    (H : Bytes → Digest) {p : Query α} (ord : OrdOnly p) :
    ∀ row ∈ (p.audit H).2, ordinary row.phase = true := by
  induction ord with
  | done _ =>
      intro row mem
      cases mem
  | @ask role a next roleOrd rest ih =>
      intro row mem
      rcases List.mem_cons.mp mem with first | later
      · subst row
        exact roleOrd
      · exact ih (H a) row later

/-- Every signing-phase row in the executable adaptive interaction belongs
    to one of its admitted signing segments, including failed attempts. -/
theorem interact_signing_row_in_segment [HashSemantics]
    (k : StatefulSecretKey) (b : Budget) :
    ∀ fuel (t : Transcript) (program : Program) (past : Trace)
      (row : Entry),
      row ∈ ((interact k b fuel t program).audit evalHash).2 →
      row.phase = .signing →
      ∃ segment ∈ signSegments k b evalHash fuel t program past,
        row ∈ segment.2 := by
  intro fuel
  induction fuel with
  | zero =>
      intro t program past row mem _
      change row ∈ ([] : Trace) at mem
      cases mem
  | succ fuel ih =>
      intro t program past row mem phase
      cases program with
      | finish x =>
          have ord := ordOnly_verify x.message x.signature x.context
            k.publicKey.bytes
          have memVerify : row ∈
              ((Oracle.verify (query .verification) x.message x.signature
                x.context k.publicKey.bytes).audit evalHash).2 := by
            change row ∈
              (((fun ok => some (t,x,ok)) <$>
                Oracle.verify (query .verification) x.message x.signature
                  x.context k.publicKey.bytes).audit evalHash).2 at mem
            rwa [audit_map_trace] at mem
          have role := ord.audit_rows_ordinary evalHash row memVerify
          rw [phase] at role
          cases role
      | hash input next =>
          let used := t.direct + Cost.blocks input.length
          by_cases over : used > b.hash
          · simp [interact,used,over] at mem
            change row ∈ ([] : Trace) at mem
            cases mem
          · let entry : Entry := ⟨.direct,input,evalHash input⟩
            let nextT := {t with direct := used}
            have shape : interact k b (fuel+1) t (.hash input next) =
                (query .direct input >>= fun d =>
                  interact k b fuel nextT (next d)) := by
              simp [interact,used,over,nextT]
            rw [shape] at mem
            simp only [Replay.audit_bind] at mem
            rcases List.mem_cons.mp mem with first | later
            · subst row
              cases phase
            · obtain ⟨segment,segmentMem,inSeg⟩ :=
                ih nextT (next (evalHash input)) (past ++ [entry])
                  row later phase
              refine ⟨segment,?_,inSeg⟩
              simpa only [signSegments,used,over,ite_false] using segmentMem
      | sign req next =>
          let res := if req.reserve then Wallet.reserve k.layout t.wallet
            else (t.wallet,none)
          let sf := t.stateful + res.2.isSome.toNat
          let sl := t.stateless + res.2.isNone.toNat
          let signer := Oracle.sign (query .signing) req.message
            req.context k (res.2.map (·.counter)) req.randomness
          let answer := signer.read evalHash
          let issued := match answer with
            | .error _ => t.issued
            | .ok sig => ⟨req.context,req.message,sig⟩ :: t.issued
          let nextT : Transcript :=
            {t with wallet := res.1, issued, stateful := sf, stateless := sl}
          by_cases over : sf > b.stateful ∨ sl > b.stateless
          · simp [interact,res,sf,sl,over] at mem
            change row ∈ ([] : Trace) at mem
            cases mem
          · have shape := interact_sign_branch_shape k b fuel t req next over
            rw [shape] at mem
            simp only [Replay.audit_bind] at mem
            rcases List.mem_append.mp mem with inSigner | inTail
            · refine ⟨(past,(signer.audit evalHash).2),?_,inSigner⟩
              simp only [signSegments,res,sf,sl,over,ite_false]
              exact List.mem_cons_self
            · obtain ⟨segment,segmentMem,inSeg⟩ :=
                ih nextT (next answer)
                  (past ++ (signer.audit evalHash).2) row inTail phase
              refine ⟨segment,?_,inSeg⟩
              simp only [signSegments,res,sf,sl,over,ite_false]
              exact List.mem_cons_of_mem _ segmentMem

/-- The covering segment also carries the constructor-selected source
    expressions used by the byte provenance DAG. -/
theorem interact_signing_row_selected [HashSemantics]
    (k : StatefulSecretKey) (b : Budget) (fuel : Nat)
    (t : Transcript) (program : Program) (past : Trace)
    (row : Entry)
    (member : row ∈ ((interact k b fuel t program).audit evalHash).2)
    (phase : row.phase = .signing) :
    ∃ segment ∈ selectedSignSegments k b evalHash fuel t program past,
      row ∈ segment.2.map Prod.snd := by
  obtain ⟨segment,segmentMem,rowMem⟩ :=
    interact_signing_row_in_segment k b fuel t program past row member phase
  rw [← selected_sign_segments_project k b evalHash fuel t program past] at segmentMem
  obtain ⟨selected,selectedMem,projection⟩ := List.mem_map.mp segmentMem
  refine ⟨selected,selectedMem,?_⟩
  have rowsEq : selected.2.map Prod.snd = segment.2 :=
    congrArg Prod.snd projection
  rw [rowsEq]
  exact rowMem

/-- The selected-source coverage applies to the exact trace produced by the
    sampled interaction, not only to its pure audit. -/
theorem sampled_interact_signing_row_selected
    {k : StatefulSecretKey} {b : Budget} {fuel : Nat}
    {t : Transcript} {program : Program} {start last : Table}
    {out : Option (Transcript × Triple × Bool)} {tr : Trace}
    (run : (interact k b fuel t program).sample start =
      some (out,tr,last)) (past : Trace) (row : Entry)
    (member : row ∈ tr) (phase : row.phase = .signing) :
    ∃ segment ∈ selectedSignSegments k b (world last).digest
        fuel t program past,
      row ∈ segment.2.map Prod.snd := by
  have audited := sampled_audit run
  have memAudit : row ∈
      ((interact k b fuel t program).audit (world last).digest).2 := by
    rw [audited]
    exact member
  exact @interact_signing_row_selected (world last) k b fuel t program
    past row memAudit phase

end Shrincs.Security.ROM.FirstHidden
