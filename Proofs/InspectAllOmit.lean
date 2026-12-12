import Proofs.ReleasedReplayStop
import Proofs.SampledScheduleIssued

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
attribute [local irreducible] Oracle.generateKey

section Clock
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

/-- The Bitcoin schedule's final response clock is bounded by the keygen
    and interaction audit lengths, before any final verifier replay. -/
theorem bitcoin_schedule_clock_le_interaction
    (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n) :
    let key := keyFromTape l e
    let gen := Oracle.generateKey (query .keygen)
      key.skSeed key.skPrf key.publicKey.seed l
    let act := interact key b (b.stateful+b.stateless+b.hash+1) {}
      (A r key.publicKey.bytes)
    ∀ event ∈ bitcoinSchedule l b A e r,
      event.1 ≤ (gen.audit evalHash).2.length + (act.audit evalHash).2.length := by
  intro key gen act event member
  exact responses_clock_le_interact key b
    (b.stateful+b.stateless+b.hash+1) {}
    (A r key.publicKey.bytes) (gen.audit evalHash).2.length event member

end Clock

/-- Every scheduled response in a completed sampled game has been delivered
    by the end of its full trace. The sharper replay-start clock will use the
    same prefix calculation without the final verifier segment. -/
theorem sampled_game_schedule_clock_le_trace
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last)) :
    letI : HashSemantics := world last
    ∀ event ∈ bitcoinSchedule l b A e r, event.1 ≤ tr.length := by
  letI : HashSemantics := world last
  let key := keyFromTape l e
  let gen := Oracle.generateKey (query .keygen)
    key.skSeed key.skPrf key.publicKey.seed l
  let act := interact key b (b.stateful+b.stateless+b.hash+1) {}
    (A r key.publicKey.bytes)
  have sameGen :
      (Oracle.generateKey (query .keygen)
        (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node)
        (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node)
        (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) l) = gen := by
    rfl
  have readGen : gen.read evalHash = key := by
    simp only [gen,key,Shared.read_generateKey,Oracle.generateKey_sha256]
    rfl
  have audited := sampled_audit run
  have traceEq : ((game l b A e r).audit evalHash).2 = tr :=
    congrArg Prod.snd audited
  have lengthBound : (gen.audit evalHash).2.length + (act.audit evalHash).2.length ≤ tr.length := by
    rw [← traceEq]
    simp only [game,Replay.audit_bind,List.length_append]
    rw [sameGen,readGen]
    change (gen.audit evalHash).2.length + (act.audit evalHash).2.length ≤
      (gen.audit evalHash).2.length + ((act.audit evalHash).2.length +
        ((finish key.publicKey (act.read evalHash)).audit evalHash).2.length)
    omega
  intro event member
  have upper := responses_clock_le_interact key b
    (b.stateful+b.stateless+b.hash+1) {}
    (A r key.publicKey.bytes) (gen.audit evalHash).2.length event member
  exact Nat.le_trans upper lengthBound

/-- Every issued response in an actual sampled game has a matching successful
    signing event in the Bitcoin disclosure schedule. -/
theorem sampled_game_issued_in_schedule
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {ok : Bool}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,ok)),tr,last))
    {z : Triple} (issued : z ∈ t.issued) :
    letI : HashSemantics := world last
    ∃ event ∈ bitcoinSchedule l b A e r, signed event = some z := by
  letI : HashSemantics := world last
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
      have issuedEq :
          ((bitcoinSchedule l b A e r).filterMap signed).reverse = final.issued := by
        simpa only [bitcoinSchedule,List.append_nil] using account
      have inLog : z ∈ (bitcoinSchedule l b A e r).filterMap signed :=
        List.mem_reverse.mp (issuedEq ▸ issued)
      obtain ⟨event,memEvent,signedZ⟩ := List.mem_filterMap.mp inLog
      exact ⟨event,memEvent,signedZ⟩

/-- At any clock after the interaction audit, every final issued signature
    satisfies the schedule premise needed for replay exclusion. -/
theorem sampled_game_issued_before_replay_clock
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {ok : Bool}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,ok)),tr,last))
    (past : Trace)
    (after : letI : HashSemantics := world last
      let key := keyFromTape l e
      let gen := Oracle.generateKey (query .keygen)
        key.skSeed key.skPrf key.publicKey.seed l
      let act := interact key b (b.stateful+b.stateless+b.hash+1) {}
        (A r key.publicKey.bytes)
      (gen.audit evalHash).2.length + (act.audit evalHash).2.length ≤ past.length)
    {z : Triple} (issued : z ∈ t.issued) :
    letI : HashSemantics := world last
    ∃ event ∈ bitcoinSchedule l b A e r,
      event.1 ≤ past.length ∧ signed event = some z := by
  letI : HashSemantics := world last
  obtain ⟨event,memEvent,signedZ⟩ := sampled_game_issued_in_schedule run issued
  have bound := bitcoin_schedule_clock_le_interaction l b A e r event memEvent
  exact ⟨event,memEvent,Nat.le_trans bound after,signedZ⟩

end Shrincs.Security.ROM.FirstHidden
