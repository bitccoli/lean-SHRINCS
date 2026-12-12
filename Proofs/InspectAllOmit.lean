import Proofs.ReleasedReplayStop
import Proofs.SampledScheduleIssued

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

variable [HashSemantics]

/-- Every delivered response clock is at most the end of the interaction's
    audited trace, including runs that stop early or fail admission. -/
theorem responses_clock_le_interact
    (k : StatefulSecretKey) (b : Budget) (fuel : Nat)
    (t : Transcript) (program : Program) (clock : Nat) :
    ∀ event ∈ responses k b fuel t program clock,
      event.1 ≤ clock + ((interact k b fuel t program).audit evalHash).2.length := by
  induction fuel generalizing t program clock with
  | zero =>
      intro event member
      simp [responses] at member
  | succ fuel ih =>
      cases program with
      | finish x =>
          intro event member
          simp [responses] at member
      | hash a next =>
          intro event member
          let used := t.direct + Cost.blocks a.length
          by_cases valid : used ≤ b.hash
          · have notOver : ¬ used > b.hash := by omega
            simp [responses,used,valid] at member
            rcases member with rfl | tail
            · simp [interact,used,notOver,Replay.audit_bind,query,Query.audit,Query.read]
            · have bound := ih {t with direct := used} (next (evalHash a))
                (clock+1) event tail
              simp [interact,used,notOver,Replay.audit_bind,query,Query.audit,Query.read] at bound ⊢
              omega
          · have over : used > b.hash := by omega
            simp [responses,used,valid] at member
      | sign req next =>
          intro event member
          let reservation := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)
          let sf := t.stateful + reservation.2.isSome.toNat
          let sl := t.stateless + reservation.2.isNone.toNat
          by_cases valid : ¬ (sf > b.stateful ∨ sl > b.stateless)
          · let p := Oracle.sign (query .signing) req.message req.context k
                (reservation.2.map (·.counter)) req.randomness
            let answer := Shrincs.sign req.message req.context k.bytes
                (reservation.2.map (·.counter)) req.randomness
            have readEq : p.read evalHash = answer := by
              rw [Shared.read_sign]
              exact Oracle.sign_sha256 ..
            have sfOk : sf ≤ b.stateful := by omega
            have slOk : sl ≤ b.stateless := by omega
            have notOver :
                (decide (sf > b.stateful) || decide (sl > b.stateless)) = false := by
              simp [sfOk,slOk]
            simp [responses,reservation,sf,sl,sfOk,slOk] at member
            rcases member with rfl | tail
            · simp [interact,reservation,sf,sl,notOver,Replay.audit_bind]
            · let newIssued := (match answer with
                | .error _ => t.issued
                | .ok sig => ⟨req.context,req.message,sig⟩ :: t.issued)
              let newT : Transcript := {t with wallet := reservation.1, issued := newIssued, stateful := sf, stateless := sl}
              have bound := ih newT
                (next answer) (clock + (p.audit evalHash).2.length) event tail
              simp [interact,reservation,sf,sl,notOver,Replay.audit_bind] at bound ⊢
              simp only [Shared.read_sign,Oracle.sign_sha256] at ⊢
              change event.1 ≤ clock + ((p.audit evalHash).2.length +
                ((interact k b fuel newT (next answer)).audit evalHash).2.length)
              omega
          · have over : sf > b.stateful ∨ sl > b.stateless := by
              exact Classical.not_not.mp valid
            rcases over with hs | hl
            · simp [responses,reservation,sf,hs] at member
            · simp [responses,reservation,sl,hl] at member

end Shrincs.Security.ROM.FirstHidden
