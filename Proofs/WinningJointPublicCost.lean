import Statements.ProfileJoint

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

/-- The joint-stop prefix excludes the final replay of issued signatures,
    regardless of whether the stop was a hidden public hit or private reuse
    of an earlier public input. -/
theorem sampled_winning_joint_stop_queries_before_issued
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (stop : letI : HashSemantics := world last
      (jointStopped (released pk (bitcoinSchedule l b A e r))
        (game l b A e r) ⟨[],ds⟩ []).isStop = true) :
    letI : HashSemantics := world last
    jointPublicQueries (released pk (bitcoinSchedule l b A e r))
      (game l b A e r) ⟨[],ds⟩ [] =
    jointPublicQueries (released pk (bitcoinSchedule l b A e r))
      (gameBeforeIssued l b A e r) ⟨[],ds⟩ [] := by
  letI : HashSemantics := world last
  let release := released pk (bitcoinSchedule l b A e r)
  obtain ⟨_,_,_,prefixStop⟩ :=
    sampled_game_joint_stop_before_issued run stop
  have notDone : ∀ value nextPast,
      jointStopped release (gameBeforeIssued l b A e r) ⟨[],ds⟩ [] ≠
        .done value nextPast := by
    intro value nextPast done
    rw [done] at prefixStop
    cases prefixStop
  rw [game_eq_before_issued_bind]
  exact jointPublicQueries_bind_not_done release
    (gameBeforeIssued l b A e r) issuedReplayAfter ⟨[],ds⟩ [] notDone

/-- Every winning joint-stop world obeys the candidate's admitted public
    query budget, including private-prequery reuse stops. -/
theorem sampledJointQueries_winning_joint_budget
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    (event : winningJointStopWorld l b A (e,r,ds) = true) :
    ((sampledJointQueries l b A e r ds).eraseDups).length ≤ b.hash ∧
      (alignedQueryChunks (sampledJointQueries l b A e r ds)).length ≤
        4 * b.hash := by
  rcases Bool.and_eq_true_iff.mp event with ⟨win,stopWorld⟩
  obtain ⟨pk,t,x,tr,last,run⟩ := winning_sample_exists win
  letI : HashSemantics := world last
  have stop : (jointStopped
      (released pk (bitcoinSchedule l b A e r))
      (game l b A e r) ⟨[],ds⟩ []).isStop = true := by
    simpa only [jointStopWorld,run,Option.any_some] using stopWorld
  rw [sampledJointQueries_of_winning_run run,
    sampled_winning_joint_stop_queries_before_issued run stop]
  exact ⟨sampled_winning_joint_distinct_queries_budget run win,
    sampled_winning_joint_chunks_budget run win⟩

end Shrincs.Security.ROM.FirstHidden
