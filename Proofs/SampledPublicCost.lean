import Proofs.AdmittedPublicCost

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

theorem eraseDups_queries_prefix {xs ys : List Bytes}
    (hpre : xs <+: ys) : xs.eraseDups <+: ys.eraseDups := by
  obtain ⟨rest,rfl⟩ := hpre
  simp only [List.eraseDups_append]
  exact List.prefix_append _ _

theorem distinct_queries_le_blocks (qs : List Bytes) :
    qs.length ≤ (qs.map fun a => Cost.blocks a.length).sum := by
  induction qs with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      have one : 1 ≤ Cost.blocks a.length := by
        unfold Cost.blocks
        omega
      omega

/-- A sampled winning game inherits the exact admitted ordinary cost bound
    for its prefix before issued-signature replay. -/
theorem sampled_winning_before_issued_cost
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (win : won l b A e r ds = true) :
    letI : HashSemantics := world last
    (((ordinaryInputs ((gameBeforeIssued l b A e r).audit evalHash).2).eraseDups.map
      fun a => Cost.blocks a.length).sum) ≤ b.hash := by
  letI : HashSemantics := world last
  have audited := sampled_audit run
  have readEq : (game l b A e r).read evalHash =
      (pk,some (t,x,true)) := by
    rw [← audit_read]
    exact congrArg Prod.fst audited
  rw [ROM.result l b A e r,Shared.experiment_result l b A e r] at readEq
  cases played : play l b A e r with
  | none => simp [played] at readEq
  | some row =>
      obtain ⟨u,z⟩ := row
      simp only [played,Option.map_some,Prod.mk.injEq,
        Option.some.injEq] at readEq
      rcases readEq with ⟨keyEq,tEq,xEq,valid⟩
      subst u
      subst z
      have admitted : within b (keyFromTape l e).publicKey t x = true := by
        have h : within b pk t x = true := by
          simp only [won,onTape,run,Option.any_some,accepted,
            Bool.and_eq_true] at win
          exact win.1
        simpa only [keyEq] using h
      exact bitcoin_gameBeforeIssued_ordinary_dedup_budget played admitted valid

/-- The actual joint stop has at most four aligned sixteen-byte candidates
    per charged SHA-256 compression in a winning sampled run. -/
theorem sampled_winning_joint_chunks_budget
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (win : won l b A e r ds = true) :
    letI : HashSemantics := world last
    (alignedQueryChunks (jointPublicQueries
      (released pk (bitcoinSchedule l b A e r))
      (gameBeforeIssued l b A e r) ⟨[],ds⟩ [])).length ≤
      4 * b.hash := by
  letI : HashSemantics := world last
  obtain ⟨prefixTrace,beforeReplay,replayTrace,prefixRun,_,traceEq⟩ :=
    sampled_game_before_issued_replay_split run
  have agrees (entry : Entry) (member : entry ∈ prefixTrace) :
      evalHash entry.input = entry.output := by
    change (last.answers.lookup entry.input).getD _ = entry.output
    rw [(sample_lookup run).1 entry (by rw [traceEq]; simp [member])]
    rfl
  have prefixAudit : (gameBeforeIssued l b A e r).audit evalHash =
      ((pk,some (t,x,true)),prefixTrace) :=
    audit_of_sample prefixRun evalHash agrees
  have cost :
      (((ordinaryInputs prefixTrace).eraseDups.map
        fun a => Cost.blocks a.length).sum) ≤ b.hash := by
    simpa only [prefixAudit] using sampled_winning_before_issued_cost run win
  have chunks := joint_chunks_le_four_sampled_blocks
    (past := []) (released pk (bitcoinSchedule l b A e r)) prefixRun
  change (alignedQueryChunks (jointPublicQueries
    (released pk (bitcoinSchedule l b A e r))
    (gameBeforeIssued l b A e r) ⟨[],ds⟩ [])).length ≤
      4 * (((ordinaryInputs prefixTrace).eraseDups.map
        fun a => Cost.blocks a.length).sum) at chunks
  exact Nat.le_trans chunks (Nat.mul_le_mul_left 4 cost)

/-- The seed-fiber search can use distinct raw public inputs directly. -/
theorem sampled_winning_joint_distinct_queries_budget
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (win : won l b A e r ds = true) :
    letI : HashSemantics := world last
    ((jointPublicQueries (released pk (bitcoinSchedule l b A e r))
      (gameBeforeIssued l b A e r) ⟨[],ds⟩ []).eraseDups).length ≤
      b.hash := by
  letI : HashSemantics := world last
  obtain ⟨prefixTrace,beforeReplay,replayTrace,prefixRun,_,traceEq⟩ :=
    sampled_game_before_issued_replay_split run
  have agrees (entry : Entry) (member : entry ∈ prefixTrace) :
      evalHash entry.input = entry.output := by
    change (last.answers.lookup entry.input).getD _ = entry.output
    rw [(sample_lookup run).1 entry (by rw [traceEq]; simp [member])]
    rfl
  have prefixAudit : (gameBeforeIssued l b A e r).audit evalHash =
      ((pk,some (t,x,true)),prefixTrace) :=
    audit_of_sample prefixRun evalHash agrees
  have cost :
      (((ordinaryInputs prefixTrace).eraseDups.map
        fun a => Cost.blocks a.length).sum) ≤ b.hash := by
    simpa only [prefixAudit] using sampled_winning_before_issued_cost run win
  have hpre := eraseDups_queries_prefix
    (jointPublicQueries_prefix_sample
      (released pk (bitcoinSchedule l b A e r)) (past := []) prefixRun)
  change ((jointPublicQueries (released pk (bitcoinSchedule l b A e r))
    (gameBeforeIssued l b A e r) ⟨[],ds⟩ []).eraseDups) <+:
    (ordinaryInputs prefixTrace).eraseDups at hpre
  exact Nat.le_trans hpre.length_le
    (Nat.le_trans (distinct_queries_le_blocks _) cost)

/-- Every Bitcoin usage profile has the same 65,536-compression budget, so
    a winning joint stopped prefix contains at most 262,144 aligned chunks. -/
theorem sampled_profile_joint_chunks_le_262144
    (shape : TreeShape) (use : Profiles.Usage) {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game (Profiles.layout shape) (Profiles.budget use) A e r).sample
      ⟨[],ds⟩ = some ((pk,some (t,x,true)),tr,last))
    (win : won (Profiles.layout shape) (Profiles.budget use) A e r ds = true) :
    letI : HashSemantics := world last
    (alignedQueryChunks (jointPublicQueries
      (released pk (bitcoinSchedule (Profiles.layout shape)
        (Profiles.budget use) A e r))
      (gameBeforeIssued (Profiles.layout shape) (Profiles.budget use) A e r)
      ⟨[],ds⟩ [])).length ≤ 262144 := by
  have bound := sampled_winning_joint_chunks_budget run win
  have budgetHash : 4 * (Profiles.budget use).hash = 262144 := by
    cases use <;> decide
  simpa only [budgetHash] using bound

theorem sampled_profile_joint_distinct_queries_le_65536
    (shape : TreeShape) (use : Profiles.Usage) {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game (Profiles.layout shape) (Profiles.budget use) A e r).sample
      ⟨[],ds⟩ = some ((pk,some (t,x,true)),tr,last))
    (win : won (Profiles.layout shape) (Profiles.budget use) A e r ds = true) :
    letI : HashSemantics := world last
    ((jointPublicQueries
      (released pk (bitcoinSchedule (Profiles.layout shape)
        (Profiles.budget use) A e r))
      (gameBeforeIssued (Profiles.layout shape) (Profiles.budget use) A e r)
      ⟨[],ds⟩ []).eraseDups).length ≤ 65536 := by
  have bound := sampled_winning_joint_distinct_queries_budget run win
  have budgetHash : (Profiles.budget use).hash = 65536 := by
    cases use <;> decide
  simpa only [budgetHash] using bound

end Shrincs.Security.ROM.FirstHidden
