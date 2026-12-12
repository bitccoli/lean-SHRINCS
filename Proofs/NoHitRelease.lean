import Proofs.NoHitOperand
import Statements.BitcoinProfiles

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

/-- Expand the released branch of a no-hit operand match to the successful
    signing response and the verifier or grinding input that disclosed it. -/
theorem no_hit_release_witness {l b} {A : Adversary n}
    {e r ds pk t x tr last}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some ((pk,some (t,x,true)),tr,last))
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
        ∃ ev ∈ bitcoinSchedule l b A e r, ev.1 ≤ before.length ∧
          ∃ z, signed ev = some z ∧
            (a ∈ inputs evalHash (inspect pk z) ∨ publicGrind pk z a = true)) := by
  letI := world last
  obtain ⟨o,a,y,before,entry,after,opened,target,eligible,producer,_,split,outputMatch,role,eq,origin⟩ :=
    no_hit_operand_origin run op no
  refine ⟨o,a,y,before,entry,after,opened,target,eligible,producer,split,outputMatch,role,eq,?_⟩
  rcases origin with fresh | seen
  · exact Or.inl fresh
  · exact Or.inr (by simpa only [List.length_reverse] using
      (released_iff pk (bitcoinSchedule l b A e r) before.reverse a).mp seen)

/-- A budget-admitted depth-eight UXMSS stateful-only transcript contains at
    most one checked signed opening. Thus a released WOTS predecessor can be
    compared against a single recorded signature. -/
theorem ux_stateful_record_unique {A : Adversary n} {e r t x}
    (played : play Profiles.ux Profiles.stateful A e r = some (t,x))
    (admitted : within Profiles.stateful (keyFromTape Profiles.ux e).publicKey t x = true) :
    let pk := (keyFromTape Profiles.ux e).publicKey
    ∀ a ∈ records pk t, ∀ b ∈ records pk t, a = b := by
  have cap := records_budget played admitted
  change (records (keyFromTape Profiles.ux e).publicKey t).length ≤ 1 at cap
  change ∀ a ∈ records (keyFromTape Profiles.ux e).publicKey t,
    ∀ b ∈ records (keyFromTape Profiles.ux e).publicKey t, a = b
  generalize records (keyFromTape Profiles.ux e).publicKey t = rs at cap ⊢
  cases rs with
  | nil => simp
  | cons first tail =>
    cases tail with
    | nil => simp
    | cons second rest => simp at cap

end Shrincs.Security.ROM.FirstHidden
