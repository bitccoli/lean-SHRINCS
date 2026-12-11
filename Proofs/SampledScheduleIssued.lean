import Proofs.SampledOneSign

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option exponentiation.threshold 512

/-- Every successful response in the actual sampled game's disclosure
    schedule belongs to the final transcript's issued list. This connects a
    released verifier replay to a logged signature, at any signing quota. -/
theorem sampled_game_schedule_signed_issued
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {ok : Bool}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,ok)),tr,last))
    {event : Nat × Reply} {z : Triple}
    (member : event ∈ @bitcoinSchedule (world last) n l b A e r)
    (signedZ : signed event = some z) : z ∈ t.issued := by
  letI := world last
  have audited := sampled_audit run
  have readEq : (game l b A e r).read evalHash =
      (pk,some (t,x,ok)) := by
    rw [← audit_read]
    exact congrArg Prod.fst audited
  rw [ROM.result l b A e r,Shared.experiment_result l b A e r] at readEq
  cases played : play l b A e r with
  | none => simp [played] at readEq
  | some result =>
      obtain ⟨final,candidate⟩ := result
      simp only [played,Option.map_some,Prod.mk.injEq,
        Option.some.injEq] at readEq
      rcases readEq with ⟨_,rfl,rfl,_⟩
      have account := (account played
        (((Oracle.generateKey (query .keygen)
          (keyFromTape l e).skSeed (keyFromTape l e).skPrf
          (keyFromTape l e).publicKey.seed l).audit evalHash).2.length)).1
      have inLog : z ∈ (bitcoinSchedule l b A e r).filterMap signed :=
        List.mem_filterMap.mpr ⟨event,member,signedZ⟩
      have inFinal : z ∈ ((bitcoinSchedule l b A e r).filterMap signed).reverse :=
        List.mem_reverse.mpr inLog
      have issuedEq :
          ((bitcoinSchedule l b A e r).filterMap signed).reverse = final.issued := by
        simpa only [bitcoinSchedule,List.append_nil] using account
      exact issuedEq ▸ inFinal

end Shrincs.Security.ROM.FirstHidden
