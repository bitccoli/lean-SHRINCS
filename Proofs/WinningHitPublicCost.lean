import Proofs.SeedFiberCoupling
import Proofs.SampledPublicCost

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- On an actual first hidden hit, the final replay of issued signatures adds
    no public query to the joint stopped prefix. -/
theorem sampled_winning_hit_joint_queries_before_issued
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (hit : actualHit l b A e r ds = true) :
    letI : HashSemantics := world last
    jointPublicQueries (released pk (bitcoinSchedule l b A e r))
      (game l b A e r) ⟨[],ds⟩ [] =
    jointPublicQueries (released pk (bitcoinSchedule l b A e r))
      (gameBeforeIssued l b A e r) ⟨[],ds⟩ [] := by
  letI : HashSemantics := world last
  let release := released pk (bitcoinSchedule l b A e r)
  have stoppedPrefix := actual_hit_joint_stop_before_issued run hit
  have notDone : ∀ value nextPast,
      jointStopped release (gameBeforeIssued l b A e r) ⟨[],ds⟩ [] ≠
        .done value nextPast := by
    intro value nextPast done
    rw [done] at stoppedPrefix
    cases stoppedPrefix
  rw [game_eq_before_issued_bind]
  exact jointPublicQueries_bind_not_done release
    (gameBeforeIssued l b A e r) issuedReplayAfter ⟨[],ds⟩ [] notDone

/-- The actual first-hit event is charged to the candidate's admitted public
    budget, with issued-signature replay omitted from the counted prefix. -/
theorem sampled_winning_hit_joint_distinct_queries_budget
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (win : won l b A e r ds = true)
    (hit : actualHit l b A e r ds = true) :
    letI : HashSemantics := world last
    ((jointPublicQueries (released pk (bitcoinSchedule l b A e r))
      (game l b A e r) ⟨[],ds⟩ []).eraseDups).length ≤ b.hash := by
  letI : HashSemantics := world last
  rw [sampled_winning_hit_joint_queries_before_issued run hit]
  exact sampled_winning_joint_distinct_queries_budget run win

/-- The analogous aligned-chunk budget is used for predecessor-draw fibers. -/
theorem sampled_winning_hit_joint_chunks_budget
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (win : won l b A e r ds = true)
    (hit : actualHit l b A e r ds = true) :
    letI : HashSemantics := world last
    (alignedQueryChunks (jointPublicQueries
      (released pk (bitcoinSchedule l b A e r))
      (game l b A e r) ⟨[],ds⟩ [])).length ≤ 4 * b.hash := by
  letI : HashSemantics := world last
  rw [sampled_winning_hit_joint_queries_before_issued run hit]
  exact sampled_winning_joint_chunks_budget run win

end Shrincs.Security.ROM.FirstHidden
