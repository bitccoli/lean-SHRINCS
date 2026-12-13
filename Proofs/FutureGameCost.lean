import Proofs.FutureDrawCost
import Proofs.SampledPublicCost

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay DigestSpace

set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

private theorem prefix_blocks_le {xs ys : List Bytes}
    (pre : xs <+: ys) :
    (xs.map fun a => Cost.blocks a.length).sum ≤
      (ys.map fun a => Cost.blocks a.length).sum := by
  obtain ⟨rest,rfl⟩ := pre
  simp only [List.map_append,List.sum_append]
  omega

/-- The public trace before a specified future fresh draw is a prefix of the
    admitted interaction and candidate-verification trace. -/
theorem winning_beforeFreshDraw_public_cost
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table} {idx : Nat} {pref : DrawPrefix}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (win : won l b A e r ds = true)
    (stop : beforeFreshDraw (gameBeforeIssued l b A e r)
      ⟨[],ds⟩ idx = some pref) :
    (((ordinaryInputs pref.trace).eraseDups.map
      fun a => Cost.blocks a.length).sum) ≤ b.hash := by
  letI : HashSemantics := world last
  obtain ⟨prefixTrace,beforeReplay,replayTrace,prefixRun,_,traceEq⟩ :=
    sampled_game_before_issued_replay_split run
  obtain ⟨digest,suffix,prefixEq,_⟩ := beforeFreshDraw_sound stop prefixRun
  have inputsPre : ordinaryInputs pref.trace <+: ordinaryInputs prefixTrace := by
    rw [prefixEq,ordinaryInputs_append]
    exact List.prefix_append _ _
  have dedupPre := eraseDups_queries_prefix inputsPre
  have costPre :
      (((ordinaryInputs prefixTrace).eraseDups.map
        fun a => Cost.blocks a.length).sum) ≤ b.hash := by
    have agrees (entry : Entry) (member : entry ∈ prefixTrace) :
        evalHash entry.input = entry.output := by
      change (last.answers.lookup entry.input).getD _ = entry.output
      rw [(sample_lookup run).1 entry (by rw [traceEq]; simp [member])]
      rfl
    have prefixAudit : (gameBeforeIssued l b A e r).audit evalHash =
        ((pk,some (t,x,true)),prefixTrace) :=
      audit_of_sample prefixRun evalHash agrees
    simpa only [prefixAudit] using sampled_winning_before_issued_cost run win
  exact Nat.le_trans (prefix_blocks_le dedupPre) costPre

/-- Future private-draw anticipation on a winning Bitcoin trial has the
    promised cost-weighted 128-bit fiber bound, at each fixed draw slot. -/
theorem winning_future_draw_fiber_le_budget
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table} (idx : Nat)
    (within : idx < ds.length)
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (win : won l b A e r ds = true) :
    domain.countP (fun d =>
      (beforeFreshDraw (gameBeforeIssued l b A e r)
        ⟨[],ds.set idx d⟩ idx).any fun pref =>
          decide (truncate16 d ∈ alignedPayloadChunks pref.trace)) ≤
      4 * b.hash * 2^128 := by
  exact beforeFreshDraw_fiber_le_hash_budget
    (gameBeforeIssued l b A e r) ds idx b.hash within
    (fun pref stop => winning_beforeFreshDraw_public_cost run win stop)

theorem winning_profile_future_draw_fiber_le_262144
    (shape : TreeShape) (use : Profiles.Usage) (A : Adversary n)
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table} (idx : Nat)
    (within : idx < ds.length)
    (run : (game (Profiles.layout shape) (Profiles.budget use) A e r).sample
      ⟨[],ds⟩ = some ((pk,some (t,x,true)),tr,last))
    (win : won (Profiles.layout shape) (Profiles.budget use) A e r ds = true) :
    domain.countP (fun d =>
      (beforeFreshDraw
        (gameBeforeIssued (Profiles.layout shape) (Profiles.budget use) A e r)
        ⟨[],ds.set idx d⟩ idx).any fun pref =>
          decide (truncate16 d ∈ alignedPayloadChunks pref.trace)) ≤
      262144 * 2^128 := by
  have bound := winning_future_draw_fiber_le_budget idx within run win
  have budget : 4 * (Profiles.budget use).hash = 262144 := by
    cases use <;> decide
  simpa only [budget] using bound

end Shrincs.Security.ROM.FirstHidden
