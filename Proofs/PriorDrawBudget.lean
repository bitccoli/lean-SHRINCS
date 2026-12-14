import Proofs.PriorDrawPrefix
import Proofs.WinningJointPublicCost

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

theorem goodPriorTape_goodPubSeed {e : Fin (2^384)} {ds : List Digest}
    (good : goodPriorTape e ds) : goodPubSeed e := by
  rcases good.1 with ⟨h0, _, h92, _, h163⟩
  exact ⟨h0, h92, h163⟩

/-- The candidate chunks used by prior-draw resampling, in first-query order. -/
def alignedFullStopChunks (qs : List Bytes) : List Node :=
  qs.eraseDups.flatMap fullStopChunks

theorem alignedFullStopChunks_prefix {qs qs' : List Bytes}
    (h : qs <+: qs') :
    alignedFullStopChunks qs <+: alignedFullStopChunks qs' := by
  obtain ⟨rest, rfl⟩ := h
  simp only [alignedFullStopChunks, List.eraseDups_append, List.flatMap_append]
  exact List.prefix_append _ _

theorem alignedFullStopChunks_le_four_blocks (qs : List Bytes) :
    (alignedFullStopChunks qs).length ≤
      4 * (qs.eraseDups.map fun a => Cost.blocks a.length).sum := by
  unfold alignedFullStopChunks
  induction qs.eraseDups with
  | nil => simp
  | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      have one := fullStopChunks_length_le a
      omega

theorem joint_full_stop_chunks_le_four_sampled_blocks
    (release : Disclosure) {p : Query α} {s last : Table}
    {value : α} {tr past : Trace}
    (run : p.sample s = some (value, tr, last)) :
    (alignedFullStopChunks (jointPublicQueries release p s past)).length ≤
      4 * (((tr.filter fun e => ordinary e.phase).map Entry.input).eraseDups.map
        (fun a => Cost.blocks a.length)).sum := by
  have pre := alignedFullStopChunks_prefix
    (jointPublicQueries_prefix_sample release (past := past) run)
  exact Nat.le_trans pre.length_le (alignedFullStopChunks_le_four_blocks _)

/-- A winning joint stop, including a private prequery-reuse stop, exposes
    at most four prior-draw candidate chunks per charged SHA block. -/
theorem sampledJointQueries_winning_full_stop_chunks_budget
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    (event : winningJointStopWorld l b A (e, r, ds) = true) :
    (alignedFullStopChunks (sampledJointQueries l b A e r ds)).length ≤
      4 * b.hash := by
  rcases Bool.and_eq_true_iff.mp event with ⟨win, stopWorld⟩
  obtain ⟨pk, t, x, tr, last, run⟩ := winning_sample_exists win
  letI : HashSemantics := world last
  have stop : (jointStopped
      (released pk (bitcoinSchedule l b A e r))
      (game l b A e r) ⟨[], ds⟩ []).isStop = true := by
    simpa only [jointStopWorld, run, Option.any_some] using stopWorld
  rw [sampledJointQueries_of_winning_run run,
    sampled_winning_joint_stop_queries_before_issued run stop]
  obtain ⟨prefixTrace, beforeReplay, _, prefixRun, _, traceEq⟩ :=
    sampled_game_before_issued_replay_split run
  have agrees (entry : Entry) (member : entry ∈ prefixTrace) :
      evalHash entry.input = entry.output := by
    change (last.answers.lookup entry.input).getD _ = entry.output
    rw [(sample_lookup run).1 entry (by rw [traceEq]; simp [member])]
    rfl
  have prefixAudit : (gameBeforeIssued l b A e r).audit evalHash =
      ((pk, some (t, x, true)), prefixTrace) :=
    audit_of_sample prefixRun evalHash agrees
  have cost :
      (((ordinaryInputs prefixTrace).eraseDups.map
        fun a => Cost.blocks a.length).sum) ≤ b.hash := by
    simpa only [prefixAudit] using sampled_winning_before_issued_cost run win
  have chunks := joint_full_stop_chunks_le_four_sampled_blocks
    (past := []) (released pk (bitcoinSchedule l b A e r)) prefixRun
  change (alignedFullStopChunks (jointPublicQueries
    (released pk (bitcoinSchedule l b A e r))
    (gameBeforeIssued l b A e r) ⟨[], ds⟩ [])).length ≤
      4 * (((ordinaryInputs prefixTrace).eraseDups.map
        fun a => Cost.blocks a.length).sum) at chunks
  exact Nat.le_trans chunks (Nat.mul_le_mul_left 4 cost)

/-- The publish-stopped prior-draw prefix inherits the same query budget. -/
theorem qs_prior_full_stop_chunks_budget
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {idx : Nat} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ =
      some ((pk, some (t, x, true)), tr, last))
    (event : winningJointStopWorld l b A (e, r, ds) = true) :
    (alignedFullStopChunks (qs_prior l b A e r idx ds)).length ≤
      4 * b.hash := by
  have pre := alignedFullStopChunks_prefix
    (qs_prior_prefix_sampledJointQueries run (idx := idx))
  exact Nat.le_trans pre.length_le
    (sampledJointQueries_winning_full_stop_chunks_budget event)

end Shrincs.Security.ROM.FirstHidden
