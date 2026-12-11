import Proofs.ResidualSplit
import Proofs.UxReleaseSeparation
import Proofs.SampledScheduleIssued
import Proofs.InspectDecompose
import Proofs.IssuedVerify

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Work
set_option exponentiation.threshold 512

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

/-- An actual released residual comes from a completed honest signature and
    has one of three precise public origins: a rejected grinding call, a
    descriptor hash, or a verifier-tree hash call (including WOTS suffixes). -/
theorem released_operand_issued_cases
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (residual : letI : HashSemantics := world last
      ReleasedOperand pk t x tr last
        (released pk (bitcoinSchedule l b A e r))) :
    letI : HashSemantics := world last
    ∃ o a y, opening pk x = some o ∧
      y ∈ exposedTargets pk t ∧ Eligible pk t o a y ∧
      ∃ z ∈ t.issued,
        publicGrind pk z a = true ∨
        ∃ oz, checked pk z = some oz ∧
          (a ∈ descriptorInputs pk z oz ∨
            ∃ c ∈ book pk t, a ∈ c.rawInputs pk.seed) := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,before,entry,after,opened,target,eligible,producer,
    split,outputMatch,role,eq,known⟩ := residual
  obtain ⟨ev,member,clock,z,signedZ,source⟩ :=
    (released_iff pk (bitcoinSchedule l b A e r) before.reverse a).mp known
  have issued : z ∈ t.issued :=
    sampled_game_schedule_signed_issued run member signedZ
  refine ⟨o,a,y,opened,target,eligible,z,issued,?_⟩
  rcases source with replay | grind
  · right
    obtain ⟨oz,checkedZ⟩ := Option.isSome_iff_exists.mp
      (sampled_game_issued_checked run z issued)
    have opz := checked_some_opening checkedZ
    rcases Replay.inspect_input_source opz replay with descriptor | ⟨c,call,raw⟩
    · exact ⟨oz,checkedZ,Or.inl descriptor⟩
    · exact ⟨oz,checkedZ,Or.inr
        ⟨c,issued_checked_call_book issued checkedZ call,raw⟩⟩
  · exact Or.inl grind

end Shrincs.Security.ROM.FirstHidden
