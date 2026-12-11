import Proofs.ResidualSplit
import Proofs.UxReleaseSeparation
import Proofs.SampledScheduleIssued

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Work

section
variable [HashSemantics]

/-- A released keygen-shaped operand must come from replaying a completed
    signature. The rejected grinding-counter branch has a distinct address. -/
theorem released_keygen_input_replay (pk : StatefulPublicKey)
    (events : Schedule) (past : Trace) (a : Bytes)
    (keygen : IsKeygenInput a)
    (known : released pk events past a = true) :
    ∃ ev ∈ events, ev.1 ≤ past.length ∧
      ∃ z, signed ev = some z ∧ a ∈ inputs evalHash (inspect pk z) := by
  obtain ⟨ev,member,clock,z,signedZ,source⟩ :=
    (released_iff pk events past a).mp known
  refine ⟨ev,member,clock,z,signedZ,?_⟩
  rcases source with replay | grind
  · exact replay
  · exact False.elim ((publicGrind_not_keygen pk z a grind) keygen)

end

/-- In a sampled no-hit game, a released eligible operand replays a signature
    present in the final issued list. The schedule event itself is eliminated
    from the residual's structural witness. -/
theorem no_hit_release_issued {l b} {A : Adversary n}
    {e r ds pk t x tr last}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (op : operand (pk,some (t,x,true)) tr last = true)
    (no : actualHit l b A e r ds = false) :
    letI := world last
    ∃ o a y before entry after, opening pk x = some o ∧
      y ∈ exposedTargets pk t ∧ Eligible pk t o a y ∧
      (∃ producer ∈ produces tr y, producer.input = a) ∧
      tr = before ++ entry::after ∧ truncate16 entry.output = y ∧
      ordinary entry.phase = true ∧
      entry.input = a ∧
      (a ∉ before.map Entry.input ∨
        ∃ z ∈ t.issued,
          a ∈ inputs evalHash (inspect pk z) ∨ publicGrind pk z a = true) := by
  letI := world last
  obtain ⟨o,a,y,before,entry,after,opened,target,eligible,producer,split,outputMatch,role,eq,branch⟩ :=
    no_hit_release_witness run op no
  refine ⟨o,a,y,before,entry,after,opened,target,eligible,producer,split,outputMatch,role,eq,?_⟩
  rcases branch with fresh | ⟨event,member,_,z,signedZ,source⟩
  · exact Or.inl fresh
  · exact Or.inr ⟨z,sampled_game_schedule_signed_issued run member signedZ,source⟩

end Shrincs.Security.ROM.FirstHidden
