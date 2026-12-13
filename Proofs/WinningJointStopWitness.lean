import Proofs.WinningJointPublicCost

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512

/-- A joint stop in an empty-past program has one of the two concrete
    stopping shapes, and its input was counted among public queries. -/
theorem joint_stop_witness (release : Disclosure)
    (p : Query α) (s : Table)
    (stop : (jointStopped release p s []).isStop = true) :
    ∃ past role a,
      (jointStopped release p s [] = .hiddenHit past role a ∨
       jointStopped release p s [] = .prequeryReuse past role a) ∧
      a ∈ jointPublicQueries release p s [] := by
  cases outcome : jointStopped release p s [] with
  | done _ _ => simp [JointOutcome.isStop,outcome] at stop
  | exhausted _ => simp [JointOutcome.isStop,outcome] at stop
  | hiddenHit past role a =>
      refine ⟨past,role,a,Or.inl rfl,?_⟩
      exact joint_stop_mem_publicQueries release p s
        (by simp [outcome,JointOutcome.stopInput?])
  | prequeryReuse past role a =>
      refine ⟨past,role,a,Or.inr rfl,?_⟩
      exact joint_stop_mem_publicQueries release p s
        (by simp [outcome,JointOutcome.stopInput?])

/-- Every winning joint-stop world exposes a concrete stopped input before
    final issued-signature replay, and that input belongs to the exact
    budgeted public-query list. -/
theorem winning_joint_stop_actual_witness
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    (event : winningJointStopWorld l b A (e,r,ds) = true) :
    ∃ pk t x tr last,
      (game l b A e r).sample ⟨[],ds⟩ =
        some ((pk,some (t,x,true)),tr,last) ∧
      letI : HashSemantics := world last
      ∃ past role a,
        (jointStopped (released pk (bitcoinSchedule l b A e r))
          (gameBeforeIssued l b A e r) ⟨[],ds⟩ [] =
            .hiddenHit past role a ∨
         jointStopped (released pk (bitcoinSchedule l b A e r))
          (gameBeforeIssued l b A e r) ⟨[],ds⟩ [] =
            .prequeryReuse past role a) ∧
        a ∈ sampledJointQueries l b A e r ds := by
  rcases Bool.and_eq_true_iff.mp event with ⟨win,stopWorld⟩
  obtain ⟨pk,t,x,tr,last,run⟩ := winning_sample_exists win
  letI : HashSemantics := world last
  have fullStop : (jointStopped
      (released pk (bitcoinSchedule l b A e r))
      (game l b A e r) ⟨[],ds⟩ []).isStop = true := by
    simpa only [jointStopWorld,run,Option.any_some] using stopWorld
  obtain ⟨_,_,_,prefixStop⟩ :=
    sampled_game_joint_stop_before_issued run fullStop
  obtain ⟨past,role,a,shape,member⟩ :=
    joint_stop_witness (released pk (bitcoinSchedule l b A e r))
      (gameBeforeIssued l b A e r) ⟨[],ds⟩ prefixStop
  refine ⟨pk,t,x,tr,last,run,past,role,a,shape,?_⟩
  rw [sampledJointQueries_of_winning_run run,
    sampled_winning_joint_stop_queries_before_issued run fullStop]
  exact member

end Shrincs.Security.ROM.FirstHidden
