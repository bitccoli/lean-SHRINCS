import Proofs.ReleasedReplayStop
import Proofs.SampledScheduleIssued
import Proofs.KeygenSource
import Proofs.OriginAdaptiveSegments
import Proofs.JointStopped
import Proofs.HiddenExposure
import Statements.HiddenBudget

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

private theorem sample_bind_some
    {p : Query α} {f : α → Query β} {s last : Table}
    {out : β} {tr : Trace}
    (run : (p >>= f).sample s = some (out,tr,last)) :
    ∃ x front mid back,
      p.sample s = some (x,front,mid) ∧
      (f x).sample mid = some (out,back,last) ∧
      tr = front ++ back := by
  rw [sample_bind_trace] at run
  cases first : p.sample s with
  | none => simp [first] at run
  | some row =>
      obtain ⟨x,front,mid⟩ := row
      cases second : (f x).sample mid with
      | none => simp [first,second] at run
      | some row =>
          obtain ⟨result,back,finishTable⟩ := row
          simp [first,second] at run
          obtain ⟨rfl,rfl,rfl⟩ := run
          exact ⟨x,front,mid,back,rfl,second,rfl⟩

/-- The sampled Bitcoin game through candidate inspection, before replaying
    previously issued signatures. -/
def gameBeforeIssued (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n) : Query Output := do
  let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
  let k ← Oracle.generateKey (query .keygen)
    (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
  let out ← interact k b (b.stateful+b.stateless+b.hash+1) {}
    (A r k.publicKey.bytes)
  if let some (_,x,true) := out then
    inspect k.publicKey x
  return (k.publicKey,out)

/-- The final verifier replay, selected by the prefix's output. -/
def issuedReplayAfter (out : Output) : Query Output := do
  if let (pk,some (t,_,true)) := out then
    inspectAll pk t.issued
  return out

theorem game_eq_before_issued_bind (l : Layout) (b : Budget)
    (A : Adversary n) (e : Fin (2^384)) (r : Fin n) :
    game l b A e r =
      gameBeforeIssued l b A e r >>= issuedReplayAfter := by
  simp only [game,gameBeforeIssued]
  rw [bind_assoc]
  congr 1
  funext k
  rw [bind_assoc]
  congr 1
  funext out
  cases out with
  | none => rfl
  | some v =>
      obtain ⟨t,x,ok⟩ := v
      cases ok
      · rfl
      · simp [finish,issuedReplayAfter,inspectAll]

theorem issuedReplayAfter_read (out : Output) (H : Bytes → Digest) :
    (issuedReplayAfter out).read H = out := by
  obtain ⟨pk,rest⟩ := out
  cases rest with
  | none => rfl
  | some row =>
      obtain ⟨t,x,ok⟩ := row
      cases ok <;> simp [issuedReplayAfter,read_map,read_pure]

theorem sampled_game_before_issued_replay_split
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last)) :
    ∃ prefixTrace beforeReplay replayTrace,
      (gameBeforeIssued l b A e r).sample ⟨[],ds⟩ =
        some ((pk,some (t,x,true)),prefixTrace,beforeReplay) ∧
      (inspectAll pk t.issued).sample beforeReplay =
        some ((),replayTrace,last) ∧
      tr = prefixTrace ++ replayTrace := by
  rw [game_eq_before_issued_bind] at run
  obtain ⟨out,prefixTrace,beforeReplay,replayTrace,prefixRun,
    suffixRun,traceEq⟩ := sample_bind_some run
  have audited := sampled_audit suffixRun
  have outputEq : out = (pk,some (t,x,true)) := by
    have h := congrArg Prod.fst audited
    rw [audit_read,issuedReplayAfter_read] at h
    exact h
  subst out
  have suffixShape : issuedReplayAfter (pk,some (t,x,true)) =
      (inspectAll pk t.issued >>= fun _ =>
        pure (pk,some (t,x,true))) := by
    rfl
  rw [suffixShape] at suffixRun
  obtain ⟨_,replayTrace',afterReplay,pureTrace,replayRun,pureRun,
    suffixTraceEq⟩ := sample_bind_some suffixRun
  change some ((pk,some (t,x,true)),[],afterReplay) =
    some ((pk,some (t,x,true)),pureTrace,last) at pureRun
  simp only [Option.some.injEq,Prod.mk.injEq] at pureRun
  rcases pureRun with ⟨_,rfl,rfl⟩
  exact ⟨prefixTrace,beforeReplay,replayTrace',prefixRun,replayRun,
    by simpa [suffixTraceEq] using traceEq⟩

/-- A successful finish has a candidate-inspection prefix followed by the
    issued-signature replay, with the exact table at their boundary. -/
theorem finish_issued_replay_split
    (pk : StatefulPublicKey) (t : Transcript) (x : Triple)
    (start : Table) {out : Output} {tr : Trace} {last : Table}
    (run : (finish pk (some (t,x,true))).sample start =
      some (out,tr,last)) :
    ∃ candidateTrace mid issuedTrace,
      (inspect pk x).sample start = some ((),candidateTrace,mid) ∧
      (inspectAll pk t.issued).sample mid = some ((),issuedTrace,last) ∧
      tr = candidateTrace ++ issuedTrace ∧
      out = (pk,some (t,x,true)) := by
  have shape :
      finish pk (some (t,x,true)) =
        (inspect pk x >>= fun _ =>
          inspectAll pk t.issued >>= fun _ =>
            pure (pk,some (t,x,true))) := by
    simp [finish,inspectAll]
  rw [shape] at run
  obtain ⟨_,candidateTrace,mid,back,first,rest,traceEq⟩ :=
    sample_bind_some run
  obtain ⟨_,issuedTrace,afterIssued,tail,issued,pureRun,backEq⟩ :=
    sample_bind_some rest
  change some ((pk,some (t,x,true)),[],afterIssued) =
    some (out,tail,last) at pureRun
  simp only [Option.some.injEq,Prod.mk.injEq] at pureRun
  rcases pureRun with ⟨rfl,rfl,rfl⟩
  exact ⟨candidateTrace,mid,issuedTrace,first,issued,
    by simpa [backEq] using traceEq,rfl⟩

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

/-- The issued-signature suffix of a successful sampled Bitcoin game is
    reached after all issued response clocks and cannot cause a hidden hit. -/
theorem sampled_game_issued_replay_no_hidden_hit
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last)) :
    letI : HashSemantics := world last
    ∃ prefixTrace replayTrace beforeReplay,
      tr = prefixTrace ++ replayTrace ∧
      (gameBeforeIssued l b A e r).sample ⟨[],ds⟩ =
        some ((pk,some (t,x,true)),prefixTrace,beforeReplay) ∧
      (inspectAll pk t.issued).sample beforeReplay =
        some ((),replayTrace,last) ∧
      stopped true (released pk (bitcoinSchedule l b A e r))
        (inspectAll pk t.issued) beforeReplay prefixTrace.reverse =
          .done () (replayTrace.reverse ++ prefixTrace.reverse) ∧
      jointStopped (released pk (bitcoinSchedule l b A e r))
        (inspectAll pk t.issued) beforeReplay prefixTrace.reverse =
          .done () (replayTrace.reverse ++ prefixTrace.reverse) ∧
      jointPublicQueries (released pk (bitcoinSchedule l b A e r))
        (inspectAll pk t.issued) beforeReplay prefixTrace.reverse =
          replayTrace.map Entry.input := by
  letI : HashSemantics := world last
  obtain ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    genRun,interRun,finishRun,traceEq,_⟩ :=
    sampled_game_sign_segments run
  have finished := sampled_audit finishRun
  have finishedValue : (key.publicKey,result) = (pk,some (t,x,true)) := by
    have h := congrArg Prod.fst finished
    rw [audit_read] at h
    change (finish key.publicKey result).read evalHash =
      (pk,some (t,x,true)) at h
    simpa only [ROM.finish_read] using h
  obtain ⟨keyPk,resultEq⟩ := Prod.mk.inj finishedValue
  rw [keyPk,resultEq] at finishRun
  obtain ⟨candidateTrace,beforeReplay,replayTrace,candidateRun,replayRun,
    finishTraceEq,_⟩ :=
    finish_issued_replay_split pk t x afterInter finishRun
  let prefixTrace := keyTrace ++ interTrace ++ candidateTrace
  have fullTrace : tr = prefixTrace ++ replayTrace := by
    rw [traceEq,finishTraceEq]
    simp [prefixTrace,List.append_assoc]
  have prefixRun : (gameBeforeIssued l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),prefixTrace,beforeReplay) := by
    simp only [gameBeforeIssued,sample_bind_trace]
    rw [genRun]
    dsimp
    rw [interRun,resultEq,keyPk]
    dsimp
    rw [sample_bind_trace]
    rw [candidateRun]
    dsimp
    have hpure : (pure (pk,some (t,x,true)) : Query Output).sample beforeReplay =
        some ((pk,some (t,x,true)),[],beforeReplay) := rfl
    rw [hpure]
    simp [prefixTrace,List.append_assoc]
  let keyProgram := Oracle.generateKey (query .keygen)
    (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node)
    (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node)
    (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) l
  have agrees (entry : Entry) (member : entry ∈ tr) :
      evalHash entry.input = entry.output := by
    change (last.answers.lookup entry.input).getD _ = entry.output
    rw [(sample_lookup run).1 entry member]
    rfl
  have keyAudit : keyProgram.audit evalHash = (key,keyTrace) :=
    audit_of_sample genRun evalHash (fun entry member =>
      agrees entry (by rw [fullTrace]; simp [prefixTrace,member]))
  have actAudit : (interact key b (b.stateful+b.stateless+b.hash+1) {}
      (A r key.publicKey.bytes)).audit evalHash =
      (some (t,x,true),interTrace) := by
    rw [resultEq] at interRun
    exact audit_of_sample interRun evalHash (fun entry member =>
      agrees entry (by rw [fullTrace]; simp [prefixTrace,member]))
  have keyEq : key = keyFromTape l e := by
    have h := congrArg Prod.fst keyAudit
    rw [audit_read,Shared.read_generateKey,Oracle.generateKey_sha256] at h
    exact h.symm
  have afterClock : (let key := keyFromTape l e
      let gen := Oracle.generateKey (query .keygen)
        key.skSeed key.skPrf key.publicKey.seed l
      let act := interact key b (b.stateful+b.stateless+b.hash+1) {}
        (A r key.publicKey.bytes)
      (gen.audit evalHash).2.length + (act.audit evalHash).2.length ≤
        prefixTrace.reverse.length) := by
    simp only [List.length_reverse,prefixTrace,List.length_append]
    rw [← keyEq]
    have sameGen :
        Oracle.generateKey (query .keygen)
          key.skSeed key.skPrf key.publicKey.seed l = keyProgram := by
      subst key
      rfl
    rw [sameGen,keyAudit,actAudit]
    simp only
    omega
  have issuedBefore : ∀ z ∈ t.issued, ∃ event ∈ bitcoinSchedule l b A e r,
      event.1 ≤ prefixTrace.reverse.length ∧ signed event = some z := by
    intro z member
    exact sampled_game_issued_before_replay_clock run prefixTrace.reverse afterClock member
  have ord : OrdOnly (inspectAll pk t.issued) := by
    have h := ordOnly_finish pk (some (t,x,true))
    have shape : finish pk (some (t,x,true)) =
        (inspect pk x >>= fun _ =>
          inspectAll pk t.issued >>= fun _ =>
            pure (pk,some (t,x,true))) := by
      simp [finish,inspectAll]
    rw [shape] at h
    exact OrdOnly.bind_head (OrdOnly.bind_unit_tail h)
  refine ⟨prefixTrace,replayTrace,beforeReplay,fullTrace,prefixRun,replayRun,?_,?_⟩
  · exact issued_replay_stopped_done pk (bitcoinSchedule l b A e r)
      t.issued beforeReplay prefixTrace.reverse replayRun issuedBefore
  · exact issued_replay_joint_done pk (bitcoinSchedule l b A e r)
      t.issued beforeReplay prefixTrace.reverse replayRun ord issuedBefore

/-- On a successful sampled game, a joint stop cannot be introduced by the
    final replay of issued signatures. -/
theorem sampled_game_joint_stop_before_issued
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (fullStop : letI : HashSemantics := world last
      (jointStopped (released pk (bitcoinSchedule l b A e r))
        (game l b A e r) ⟨[],ds⟩ []).isStop = true) :
    letI : HashSemantics := world last
    ∃ prefixTrace beforeReplay,
      (gameBeforeIssued l b A e r).sample ⟨[],ds⟩ =
        some ((pk,some (t,x,true)),prefixTrace,beforeReplay) ∧
      (jointStopped (released pk (bitcoinSchedule l b A e r))
        (gameBeforeIssued l b A e r) ⟨[],ds⟩ []).isStop = true := by
  letI : HashSemantics := world last
  obtain ⟨prefixTrace,replayTrace,beforeReplay,_,prefixRun,replayRun,_,
    jointDone,_⟩ := sampled_game_issued_replay_no_hidden_hit run
  let release := released pk (bitcoinSchedule l b A e r)
  have suffixNoStop :
      (jointStopped release (issuedReplayAfter (pk,some (t,x,true)))
        beforeReplay prefixTrace.reverse).isStop = false := by
    change (jointStopped release
      (inspectAll pk t.issued >>= fun _ => pure (pk,some (t,x,true)))
      beforeReplay prefixTrace.reverse).isStop = false
    rw [joint_bind_done release (inspectAll pk t.issued)
      (fun _ => pure (pk,some (t,x,true))) beforeReplay last
      prefixTrace.reverse replayTrace () replayRun jointDone]
    rfl
  refine ⟨prefixTrace,beforeReplay,prefixRun,?_⟩
  rw [game_eq_before_issued_bind] at fullStop
  have suffixNoStop' :
      (jointStopped release (issuedReplayAfter (pk,some (t,x,true)))
        beforeReplay (prefixTrace.reverse ++ [])).isStop = false := by
    simpa using suffixNoStop
  exact joint_bind_stop_in_prefix release (gameBeforeIssued l b A e r)
    issuedReplayAfter ⟨[],ds⟩ beforeReplay [] prefixTrace
    (pk,some (t,x,true)) prefixRun suffixNoStop' fullStop

theorem actual_hit_joint_stop_before_issued
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (hit : actualHit l b A e r ds = true) :
    letI : HashSemantics := world last
    (jointStopped (released pk (bitcoinSchedule l b A e r))
      (gameBeforeIssued l b A e r) ⟨[],ds⟩ []).isStop = true := by
  letI : HashSemantics := world last
  have stoppedHit : isHit (stopped false
      (released pk (bitcoinSchedule l b A e r))
      (game l b A e r) ⟨[],ds⟩ []) = true := by
    simp only [actualHit,run,Option.any_some] at hit
    rw [← agreement]
    exact hit
  have fullStop := stopped_hit_implies_joint_stop
    (released pk (bitcoinSchedule l b A e r))
    (game l b A e r) ⟨[],ds⟩ [] stoppedHit
  obtain ⟨_,_,_,prefixStop⟩ :=
    sampled_game_joint_stop_before_issued run fullStop
  exact prefixStop

/-- The first-hit term used by the profile bounds counts winning runs. On
    those runs the candidate budget premise is already available. -/
theorem winning_hit_prefix_admitted
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (win : won l b A e r ds = true)
    (hit : actualHit l b A e r ds = true) :
    letI : HashSemantics := world last
    within b pk t x = true ∧
    (jointStopped (released pk (bitcoinSchedule l b A e r))
      (gameBeforeIssued l b A e r) ⟨[],ds⟩ []).isStop = true := by
  letI : HashSemantics := world last
  have admitted : within b pk t x = true := by
    simp only [won,onTape,run,Option.any_some,accepted,
      Bool.and_eq_true] at win
    exact win.1
  exact ⟨admitted,actual_hit_joint_stop_before_issued run hit⟩

end Shrincs.Security.ROM.FirstHidden
