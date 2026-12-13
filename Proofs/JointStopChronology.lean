import Proofs.WinningJointStopWitness

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Either joint stopping mode occurs at a concrete row of the successful
    sampled trace. The stopped `past` is exactly the reverse of that row's
    chronological prefix, appended to the caller's initial history. -/
theorem joint_stop_sample_row (release : Disclosure)
    {p : Query α} {s last : Table} {value : α} {tr initialPast : Trace}
    (run : p.sample s = some (value,tr,last))
    {stopPast : Trace} {role : Phase} {a : Bytes}
    (stop : jointStopped release p s initialPast =
        .hiddenHit stopPast role a ∨
      jointStopped release p s initialPast =
        .prequeryReuse stopPast role a) :
    ∃ before row after,
      tr = before ++ row :: after ∧
      stopPast = before.reverse ++ initialPast ∧
      row.phase = role ∧ row.input = a := by
  induction p generalizing s last value tr initialPast with
  | done x =>
      rcases stop with hit | reuse
      · simp [jointStopped] at hit
      · simp [jointStopped] at reuse
  | ask headRole headInput next ih =>
      simp only [Query.sample,Option.bind_eq_bind,
        Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,answer,⟨v,tail,finalTable⟩,sub,eq⟩ := run
      cases eq
      by_cases hiddenHit : hidden release initialPast s headRole headInput = true
      · have shape : stopPast = initialPast ∧ role = headRole ∧
            a = headInput := by
          rcases stop with hit | reuse
          · simp only [jointStopped,hiddenHit,ite_true,
              JointOutcome.hiddenHit.injEq] at hit
            exact ⟨hit.1.symm,hit.2.1.symm,hit.2.2.symm⟩
          · simp [jointStopped,hiddenHit] at reuse
        rcases shape with ⟨rfl,rfl,rfl⟩
        exact ⟨[],⟨role,a,d⟩,tail,rfl,rfl,rfl,rfl⟩
      by_cases reuse : prequeryReuse initialPast headRole headInput = true
      · have shape : stopPast = initialPast ∧ role = headRole ∧
            a = headInput := by
          rcases stop with hit | pre
          · simp [jointStopped,hiddenHit,reuse] at hit
          · simp only [jointStopped,hiddenHit,Bool.false_eq_true,ite_false,
              reuse,ite_true,JointOutcome.prequeryReuse.injEq] at pre
            exact ⟨pre.1.symm,pre.2.1.symm,pre.2.2.symm⟩
        rcases shape with ⟨rfl,rfl,rfl⟩
        exact ⟨[],⟨role,a,d⟩,tail,rfl,rfl,rfl,rfl⟩
      have tailStop :
          jointStopped release (next d) u
              (⟨headRole,headInput,d⟩::initialPast) =
              .hiddenHit stopPast role a ∨
          jointStopped release (next d) u
              (⟨headRole,headInput,d⟩::initialPast) =
              .prequeryReuse stopPast role a := by
        rcases stop with hit | pre
        · exact Or.inl (by simpa [jointStopped,hiddenHit,reuse,answer] using hit)
        · exact Or.inr (by simpa [jointStopped,hiddenHit,reuse,answer] using pre)
      obtain ⟨before,row,after,split,pastEq,rowRole,rowInput⟩ :=
        ih d sub tailStop
      refine ⟨⟨headRole,headInput,d⟩::before,row,after,?_,?_,rowRole,rowInput⟩
      · simpa only [List.cons_append] using congrArg
          (List.cons ⟨headRole,headInput,d⟩) split
      · simpa only [List.reverse_cons,List.append_assoc,
          List.singleton_append] using pastEq

/-- On the actual Bitcoin experiment, a winning joint stop is pinned to a
    row in the sampled prefix before issued replay. -/
theorem winning_joint_stop_actual_row
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    (event : winningJointStopWorld l b A (e,r,ds) = true) :
    ∃ pk t x tr last prefixTrace beforeReplay past role a before row after,
      (game l b A e r).sample ⟨[],ds⟩ =
        some ((pk,some (t,x,true)),tr,last) ∧
      (gameBeforeIssued l b A e r).sample ⟨[],ds⟩ =
        some ((pk,some (t,x,true)),prefixTrace,beforeReplay) ∧
      prefixTrace = before ++ row :: after ∧
      past = before.reverse ∧
      row.phase = role ∧ row.input = a ∧
      a ∈ sampledJointQueries l b A e r ds := by
  rcases Bool.and_eq_true_iff.mp event with ⟨win,stopWorld⟩
  obtain ⟨pk,t,x,tr,last,run⟩ := winning_sample_exists win
  letI : HashSemantics := world last
  have fullStop : (jointStopped
      (released pk (bitcoinSchedule l b A e r))
      (game l b A e r) ⟨[],ds⟩ []).isStop = true := by
    simpa only [jointStopWorld,run,Option.any_some] using stopWorld
  obtain ⟨prefixTrace,beforeReplay,prefixRun,prefixStop⟩ :=
    sampled_game_joint_stop_before_issued run fullStop
  obtain ⟨past,role,a,shape,member⟩ :=
    joint_stop_witness (released pk (bitcoinSchedule l b A e r))
      (gameBeforeIssued l b A e r) ⟨[],ds⟩ prefixStop
  obtain ⟨before,row,after,split,pastEq,rowRole,rowInput⟩ :=
    joint_stop_sample_row
      (released pk (bitcoinSchedule l b A e r)) prefixRun shape
  refine ⟨pk,t,x,tr,last,prefixTrace,beforeReplay,past,role,a,
    before,row,after,run,prefixRun,split,?_,rowRole,rowInput,?_⟩
  · simpa only [List.append_nil] using pastEq
  · rw [sampledJointQueries_of_winning_run run,
      sampled_winning_joint_stop_queries_before_issued run fullStop]
    exact member

/-- The stopped input is an actual row of the complete Bitcoin-game trace,
    not merely of the prefix program used to omit final issued replay. -/
theorem winning_joint_stop_full_row
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    (event : winningJointStopWorld l b A (e,r,ds) = true) :
    ∃ pk t x tr last before row after role a,
      (game l b A e r).sample ⟨[],ds⟩ =
        some ((pk,some (t,x,true)),tr,last) ∧
      tr = before ++ row :: after ∧
      row.phase = role ∧ row.input = a ∧
      a ∈ sampledJointQueries l b A e r ds := by
  obtain ⟨pk,t,x,tr,last,prefixTrace,beforeReplay,past,role,a,
    before,row,after,run,prefixRun,prefixSplit,_,rowRole,rowInput,member⟩ :=
    winning_joint_stop_actual_row event
  obtain ⟨prefixTrace',_,replayTrace,prefixRun',_,fullSplit⟩ :=
    sampled_game_before_issued_replay_split run
  rw [prefixRun] at prefixRun'
  cases prefixRun'
  refine ⟨pk,t,x,tr,last,before,row,after ++ replayTrace,role,a,
    run,?_,rowRole,rowInput,member⟩
  rw [fullSplit,prefixSplit]
  simp only [List.append_assoc,List.cons_append]

end Shrincs.Security.ROM.FirstHidden
