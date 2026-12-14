import Proofs.GameChunkBacked
import Proofs.WinningJointPublicCost
import Proofs.JointStopFirstUse

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Total SHA-256 block cost of deduplicated ordinary inputs in a trace. -/
def dedupOrdBlockCost (tr : Trace) : Nat :=
  ((ordinaryInputs tr).eraseDups.map fun a => Cost.blocks a.length).sum

/-- A winning joint-stop world whose stopping public query is matched by
    `seedSkQueryMatch` on `skSeed`. -/
noncomputable def winningJointSeedSk (l : Layout) (b : Budget) (A : Adversary n)
    (w : Trial n) : Bool :=
  winningJointStopWorld l b A w &&
    ((sampledJointQueries l b A w.1 w.2.1 w.2.2).eraseDups.any
      (seedSkQueryMatch (splitSeed w.1).1))

/-- A winning joint-stop world whose stopping public query is matched by
    `seedPrfQueryMatch` on `skPrf`. -/
noncomputable def winningJointSeedPrf (l : Layout) (b : Budget) (A : Adversary n)
    (w : Trial n) : Bool :=
  winningJointStopWorld l b A w &&
    ((sampledJointQueries l b A w.1 w.2.1 w.2.2).eraseDups.any
      (seedPrfQueryMatch (splitSeed w.1).2.1))

/-- A winning joint-stop world whose stopping public query hits a future fresh
    draw `idx` (`beforeFreshDraw` already contains the chunk in `traceStopChunks`
    within the admitted block budget `b.hash`). -/
noncomputable def winningJointFutureDraw (l : Layout) (b : Budget) (A : Adversary n)
    (idx : Nat) (w : Trial n) : Bool :=
  winningJointStopWorld l b A w &&
    match w.2.2[idx]? with
    | none => false
    | some d =>
        (beforeFreshDraw (game l b A w.1 w.2.1) ⟨[], w.2.2⟩ idx).any
          (fun pref => decide (dedupOrdBlockCost pref.trace ≤ b.hash ∧
            truncate16 d ∈ traceStopChunks pref.trace))

/-- A winning joint-stop world whose stopping public query hits a prior private
    draw `idx` (first drawn at `firstIdx < pubBefore.length` before the first
    public occurrence of the stopping input). -/
def PriorPrivateDrawHit (l : Layout) (b : Budget) (A : Adversary n)
    (idx : Nat) (w : Trial n) : Prop :=
  winningJointStopWorld l b A w = true ∧
  ∃ (pk : StatefulPublicKey) (t : Transcript) (x : Triple)
    (tr : Trace) (last : Table)
    (pubBefore : Trace) (pubEntry : Entry) (pubAfter : Trace)
    (firstIdx : Nat) (within : idx < w.2.2.length) (pref : DrawPrefix)
    (firstRow : Entry) (beforeDraw afterDraw : Trace),
    (game l b A w.1 w.2.1).sample ⟨[], w.2.2⟩ =
      some ((pk, some (t, x, true)), tr, last) ∧
    tr = pubBefore ++ pubEntry :: pubAfter ∧
    ordinary pubEntry.phase = true ∧
    pubEntry.input ∈ sampledJointQueries l b A w.1 w.2.1 w.2.2 ∧
    firstIdx < pubBefore.length ∧
    tr = beforeDraw ++ firstRow :: afterDraw ∧
    beforeDraw.length = firstIdx ∧
    ordinary firstRow.phase = false ∧
    beforeFreshDraw (game l b A w.1 w.2.1) ⟨[], w.2.2⟩ idx = some pref ∧
    pref.trace = beforeDraw ∧
    ¬ IsControlOrRootInput (seedNode (splitSeed w.1).2.2) firstRow.input ∧
    truncate16 (w.2.2[idx]'within) ∈ stopChunks pubEntry.input ∧
    HonestEdge (seedNode (splitSeed w.1).2.2) firstRow.input (truncate16 (w.2.2[idx]'within)) pubEntry.input ∧
    pubEntry.input ∉ (pubBefore.filter (fun e => ordinary e.phase)).map Entry.input ∧
    (∃ stopPast role,
      letI : HashSemantics := world last
      jointStopped (released pk (bitcoinSchedule l b A w.1 w.2.1))
        (game l b A w.1 w.2.1) ⟨[], w.2.2⟩ [] = .hiddenHit stopPast role pubEntry.input ∨
      jointStopped (released pk (bitcoinSchedule l b A w.1 w.2.1))
        (game l b A w.1 w.2.1) ⟨[], w.2.2⟩ [] = .prequeryReuse stopPast role pubEntry.input)

/-- Generalize `winning_hit_seedSk_query_fiber` from `actualHit` to
    `winningJointStopWorld` using `sampledJointQueries_winning_joint_budget`. -/
theorem winningJoint_seedSk_query_fiber
    (l : Layout) (depth : l.depth = 8)
    (b : Budget) (A : Adversary n) (r : Fin n)
    (prf pubWord : Fin SeedRange) (ds : List Digest)
    (length : Work.bxKeygenDraws ≤ ds.length)
    (nonzero : (seedNode pubWord).val ≠ List.replicate 16 0) :
    (List.finRange SeedRange).countP (fun sk =>
      winningJointSeedSk l b A (joinSeed (sk, prf, pubWord), r, ds)) ≤ b.hash := by
  let good : Fin SeedRange → Bool := fun sk =>
    winningJointStopWorld l b A (joinSeed (sk, prf, pubWord), r, ds)
  let qs : Fin SeedRange → List Bytes := fun sk =>
    (sampledJointQueries l b A (joinSeed (sk, prf, pubWord)) r ds).eraseDups
  have lenBound : ∀ sk ∈ List.finRange SeedRange,
      good sk = true → (qs sk).length ≤ b.hash := by
    intro sk _ hg
    exact (sampledJointQueries_winning_joint_budget hg).1
  have comparable : ∀ skL ∈ List.finRange SeedRange,
      ∀ skR ∈ List.finRange SeedRange,
      good skL = true → good skR = true →
      qs skL <+: qs skR ∨ qs skR <+: qs skL := by
    intro skL _ skR _ hgL hgR
    obtain ⟨winL, _⟩ := Bool.and_eq_true_iff.mp hgL
    obtain ⟨winR, _⟩ := Bool.and_eq_true_iff.mp hgR
    obtain ⟨pkL, tL, xL, trL, lastL, runL⟩ := winning_sample_exists winL
    obtain ⟨pkR, tR, xR, trR, lastR, runR⟩ := winning_sample_exists winR
    rcases sampledJointQueries_seed_prefix skL skR prf prf pubWord
        l depth b A r ds length nonzero runL runR with lr | rl
    · exact Or.inl (eraseDups_queries_prefix lr)
    · exact Or.inr (eraseDups_queries_prefix rl)
  have witness : ∀ sk ∈ List.finRange SeedRange,
      good sk = true → (qs sk).any (seedSkQueryMatch sk) = true →
      ∃ a ∈ qs sk, seedSkQueryMatch sk a = true := by
    intro sk _ _ hit
    exact List.any_eq_true.mp hit
  have bound := canonical_fiber_bound (List.finRange SeedRange)
    good qs (fun sk => (qs sk).any (seedSkQueryMatch sk))
    seedSkQueryMatch b.hash 1 lenBound comparable witness
    seedSkQueryMatch_fiber
  have heq : (fun sk => winningJointSeedSk l b A (joinSeed (sk, prf, pubWord), r, ds)) =
      (fun sk => good sk && (qs sk).any (seedSkQueryMatch sk)) := by
    funext sk
    simp only [winningJointSeedSk, good, qs, split_join_seed]
  rw [heq]
  simpa only [Nat.mul_one] using bound

/-- Generalize `winning_hit_seedPrf_query_fiber` from `actualHit` to
    `winningJointStopWorld`. -/
theorem winningJoint_seedPrf_query_fiber
    (l : Layout) (depth : l.depth = 8)
    (b : Budget) (A : Adversary n) (r : Fin n)
    (sk pubWord : Fin SeedRange) (ds : List Digest)
    (length : Work.bxKeygenDraws ≤ ds.length)
    (nonzero : (seedNode pubWord).val ≠ List.replicate 16 0) :
    (List.finRange SeedRange).countP (fun prf =>
      winningJointSeedPrf l b A (joinSeed (sk, prf, pubWord), r, ds)) ≤ b.hash := by
  let good : Fin SeedRange → Bool := fun prf =>
    winningJointStopWorld l b A (joinSeed (sk, prf, pubWord), r, ds)
  let qs : Fin SeedRange → List Bytes := fun prf =>
    (sampledJointQueries l b A (joinSeed (sk, prf, pubWord)) r ds).eraseDups
  have lenBound : ∀ prf ∈ List.finRange SeedRange,
      good prf = true → (qs prf).length ≤ b.hash := by
    intro prf _ hg
    exact (sampledJointQueries_winning_joint_budget hg).1
  have comparable : ∀ prfL ∈ List.finRange SeedRange,
      ∀ prfR ∈ List.finRange SeedRange,
      good prfL = true → good prfR = true →
      qs prfL <+: qs prfR ∨ qs prfR <+: qs prfL := by
    intro prfL _ prfR _ hgL hgR
    obtain ⟨winL, _⟩ := Bool.and_eq_true_iff.mp hgL
    obtain ⟨winR, _⟩ := Bool.and_eq_true_iff.mp hgR
    obtain ⟨pkL, tL, xL, trL, lastL, runL⟩ := winning_sample_exists winL
    obtain ⟨pkR, tR, xR, trR, lastR, runR⟩ := winning_sample_exists winR
    rcases sampledJointQueries_seed_prefix sk sk prfL prfR pubWord
        l depth b A r ds length nonzero runL runR with lr | rl
    · exact Or.inl (eraseDups_queries_prefix lr)
    · exact Or.inr (eraseDups_queries_prefix rl)
  have witness : ∀ prf ∈ List.finRange SeedRange,
      good prf = true → (qs prf).any (seedPrfQueryMatch prf) = true →
      ∃ a ∈ qs prf, seedPrfQueryMatch prf a = true := by
    intro prf _ _ hit
    exact List.any_eq_true.mp hit
  have bound := canonical_fiber_bound (List.finRange SeedRange)
    good qs (fun prf => (qs prf).any (seedPrfQueryMatch prf))
    seedPrfQueryMatch b.hash 1 lenBound comparable witness
    seedPrfQueryMatch_fiber
  have heq : (fun prf => winningJointSeedPrf l b A (joinSeed (sk, prf, pubWord), r, ds)) =
      (fun prf => good prf && (qs prf).any (seedPrfQueryMatch prf)) := by
    funext prf
    simp only [winningJointSeedPrf, good, qs, split_join_seed]
  rw [heq]
  simpa only [Nat.mul_one] using bound

private theorem dedupOrdBlockCost_prefix_le (xs ys : Trace) :
    dedupOrdBlockCost xs ≤ dedupOrdBlockCost (xs ++ ys) := by
  unfold dedupOrdBlockCost
  have hsub : ∀ a ∈ (ordinaryInputs xs).eraseDups, a ∈ (ordinaryInputs (xs ++ ys)).eraseDups := by
    intro a ha
    rw [List.mem_eraseDups] at ha ⊢
    simp only [ordinaryInputs, List.filter_append, List.map_append, List.mem_append]
    exact Or.inl ha
  have hsum : ∀ (l₁ l₂ : List Bytes), l₁.Nodup → (∀ a ∈ l₁, a ∈ l₂) →
      (l₁.map fun a => Cost.blocks a.length).sum ≤
        (l₂.map fun a => Cost.blocks a.length).sum := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ _; simp
    | cons x rest ih =>
        intro l₂ hnd' hmem
        rcases List.nodup_cons.mp hnd' with ⟨hx, hrest⟩
        have hx2 : x ∈ l₂ := hmem x List.mem_cons_self
        obtain ⟨l₂a, l₂b, rfl⟩ := List.append_of_mem hx2
        have hrestSub : ∀ a ∈ rest, a ∈ l₂a ++ l₂b := by
          intro a ha
          have hne : a ≠ x := fun h => hx (h ▸ ha)
          have hin := hmem a (List.mem_cons_of_mem _ ha)
          simp only [List.mem_append, List.mem_cons] at hin ⊢
          rcases hin with h1 | rfl | h2
          · exact Or.inl h1
          · exact False.elim (hne rfl)
          · exact Or.inr h2
        have hih := ih (l₂a ++ l₂b) hrest hrestSub
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hih ⊢
        omega
  exact hsum _ _ (eraseDups_nodup_bytes _) hsub

private theorem jointStopped_bind_of_stop (release : Disclosure)
    (p : Query α) (f : α → Query β) (s : Table) (past : Trace) :
    (∀ v np, jointStopped release p s past ≠ .done v np) →
    (∀ stopPast role a, jointStopped release p s past = .hiddenHit stopPast role a →
      jointStopped release (p >>= f) s past = .hiddenHit stopPast role a) ∧
    (∀ stopPast role a, jointStopped release p s past = .prequeryReuse stopPast role a →
      jointStopped release (p >>= f) s past = .prequeryReuse stopPast role a) := by
  induction p generalizing s past with
  | done v =>
      intro hnot
      exact False.elim (hnot v past rfl)
  | ask role a next ih =>
      intro hnot
      have hbody : ∀ d mid,
          hidden release past s role a = false →
          prequeryReuse past role a = false →
          s.answer a = some (d, mid) →
          (∀ stopPast r' a', jointStopped release (next d) mid (⟨role, a, d⟩ :: past) = .hiddenHit stopPast r' a' →
            jointStopped release (next d >>= f) mid (⟨role, a, d⟩ :: past) = .hiddenHit stopPast r' a') ∧
          (∀ stopPast r' a', jointStopped release (next d) mid (⟨role, a, d⟩ :: past) = .prequeryReuse stopPast r' a' →
            jointStopped release (next d >>= f) mid (⟨role, a, d⟩ :: past) = .prequeryReuse stopPast r' a') := by
        intro d mid hvis hre hans
        apply ih d mid (⟨role, a, d⟩ :: past)
        intro v np hdone
        apply hnot v np
        simp [jointStopped, hvis, hre, hans, hdone]
      constructor
      · intro stopPast r' a' hhit
        by_cases hvis : hidden release past s role a = true
        · simp [Bind.bind, Query.bind, jointStopped, hvis] at hhit ⊢
          exact hhit
        · have hvisF : hidden release past s role a = false := Bool.eq_false_iff.mpr hvis
          by_cases hre : prequeryReuse past role a = true
          · simp [jointStopped, hvisF, hre] at hhit
          · have hreF : prequeryReuse past role a = false := Bool.eq_false_iff.mpr hre
            cases hans : s.answer a with
            | none => simp [jointStopped, hvisF, hreF, hans] at hhit
            | some pair =>
                rcases pair with ⟨d, mid⟩
                simp only [jointStopped, hvisF, hreF, hans] at hhit
                simp only [Bind.bind, Query.bind, jointStopped, hvisF, hreF, hans]
                exact (hbody d mid hvisF hreF hans).1 stopPast r' a' hhit
      · intro stopPast r' a' hpre
        by_cases hvis : hidden release past s role a = true
        · simp [jointStopped, hvis] at hpre
        · have hvisF : hidden release past s role a = false := Bool.eq_false_iff.mpr hvis
          by_cases hre : prequeryReuse past role a = true
          · simp [Bind.bind, Query.bind, jointStopped, hvisF, hre] at hpre ⊢
            exact hpre
          · have hreF : prequeryReuse past role a = false := Bool.eq_false_iff.mpr hre
            cases hans : s.answer a with
            | none => simp [jointStopped, hvisF, hreF, hans] at hpre
            | some pair =>
                rcases pair with ⟨d, mid⟩
                simp only [jointStopped, hvisF, hreF, hans] at hpre
                simp only [Bind.bind, Query.bind, jointStopped, hvisF, hreF, hans]
                exact (hbody d mid hvisF hreF hans).2 stopPast r' a' hpre

private theorem future_prefix_block_budget
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    (win : won l b A e r ds = true)
    {stopPast : Trace} {role : Phase} {a : Bytes}
    (stop : letI : HashSemantics := world last
      jointStopped (released pk (bitcoinSchedule l b A e r)) (game l b A e r) ⟨[], ds⟩ [] =
        .hiddenHit stopPast role a ∨
      jointStopped (released pk (bitcoinSchedule l b A e r)) (game l b A e r) ⟨[], ds⟩ [] =
        .prequeryReuse stopPast role a)
    {pref : DrawPrefix}
    (hprefPrefix : ∃ restTr, tr = pref.trace ++ restTr)
    (hlt : pref.trace.length < stopPast.length) :
    dedupOrdBlockCost pref.trace ≤ b.hash := by
  letI : HashSemantics := world last
  let release := released pk (bitcoinSchedule l b A e r)
  have isStop : (jointStopped release (game l b A e r) ⟨[], ds⟩ []).isStop = true := by
    rcases stop with h | h <;> simp [release, h, JointOutcome.isStop]
  obtain ⟨prefixTrace, beforeReplay, replayTrace, prefixRun, _, traceEq⟩ :=
    sampled_game_before_issued_replay_split run
  obtain ⟨_, _, _, prefixIsStop⟩ :=
    sampled_game_joint_stop_before_issued run isStop
  have hnotDone : ∀ v np,
      jointStopped release (gameBeforeIssued l b A e r) ⟨[], ds⟩ [] ≠ .done v np := by
    intro v np hd; rw [hd] at prefixIsStop; simp [JointOutcome.isStop] at prefixIsStop
  have hbind := jointStopped_bind_of_stop release (gameBeforeIssued l b A e r)
    issuedReplayAfter ⟨[], ds⟩ [] hnotDone
  have prefixStop : jointStopped release (gameBeforeIssued l b A e r) ⟨[], ds⟩ [] =
      .hiddenHit stopPast role a ∨
      jointStopped release (gameBeforeIssued l b A e r) ⟨[], ds⟩ [] =
      .prequeryReuse stopPast role a := by
    cases hpref : jointStopped release (gameBeforeIssued l b A e r) ⟨[], ds⟩ [] with
    | done v np => exact False.elim (hnotDone v np hpref)
    | exhausted np => simp [release, hpref, JointOutcome.isStop] at prefixIsStop
    | hiddenHit sp r' a' =>
        have hfull := hbind.1 sp r' a' hpref
        rw [← game_eq_before_issued_bind] at hfull
        rcases stop with h | h <;> rw [h] at hfull <;> cases hfull
        exact Or.inl rfl
    | prequeryReuse sp r' a' =>
        have hfull := hbind.2 sp r' a' hpref
        rw [← game_eq_before_issued_bind] at hfull
        rcases stop with h | h <;> rw [h] at hfull <;> cases hfull
        exact Or.inr rfl
  obtain ⟨pBefore, pRow, pAfter, pSplit, pPastEq, _, _⟩ :=
    joint_stop_sample_row release prefixRun prefixStop
  have hstopLtPref : stopPast.length < prefixTrace.length := by
    have hblen : pBefore.length = stopPast.length := by
      have := congrArg List.length pPastEq
      simpa using this.symm
    rw [pSplit]; simp; omega
  obtain ⟨restTr, htrPref⟩ := hprefPrefix
  have htake : pref.trace = prefixTrace.take pref.trace.length := by
    have h1 : tr.take pref.trace.length = pref.trace := by
      rw [htrPref, List.take_left]
    have h2 : tr.take pref.trace.length = prefixTrace.take pref.trace.length := by
      rw [traceEq, List.take_append_of_le_length (by omega)]
    exact h1.symm.trans h2
  have hcostLe : dedupOrdBlockCost pref.trace ≤ dedupOrdBlockCost prefixTrace := by
    have hsplitPref : prefixTrace = pref.trace ++ prefixTrace.drop pref.trace.length := by
      have h := (List.take_append_drop pref.trace.length prefixTrace).symm
      rwa [← htake] at h
    have hle := dedupOrdBlockCost_prefix_le pref.trace (prefixTrace.drop pref.trace.length)
    rwa [← hsplitPref] at hle
  have agrees (entry : Entry) (member : entry ∈ prefixTrace) :
      evalHash entry.input = entry.output := by
    change (last.answers.lookup entry.input).getD _ = entry.output
    rw [(sample_lookup run).1 entry (by rw [traceEq]; simp [member])]
    rfl
  have prefixAudit : (gameBeforeIssued l b A e r).audit evalHash =
      ((pk, some (t, x, true)), prefixTrace) :=
    audit_of_sample prefixRun evalHash agrees
  have hbudget : dedupOrdBlockCost prefixTrace ≤ b.hash := by
    simpa only [dedupOrdBlockCost, prefixAudit] using sampled_winning_before_issued_cost run win
  exact Nat.le_trans hcostLe hbudget

/-- Complete classification of every `winningJointStopWorld`: it is accounted
    for by `skSeed` guessing, `skPrf` guessing, a future fresh draw in
    `traceStopChunks`, or a prior private draw whose truncated output appears
    in `stopChunks` of the stopping public input. -/
theorem winningJointStopWorld_classified
    {l : Layout} (hdepth : l.depth < 255) {b : Budget} {A : Adversary n} {w : Trial n}
    (event : winningJointStopWorld l b A w = true) :
    winningJointSeedSk l b A w = true ∨
    winningJointSeedPrf l b A w = true ∨
    (∃ idx < w.2.2.length, winningJointFutureDraw l b A idx w = true) ∨
    (∃ idx < w.2.2.length, PriorPrivateDrawHit l b A idx w) := by
  rcases w with ⟨e, r, ds⟩
  rcases Bool.and_eq_true_iff.mp event with ⟨win, stopWorld⟩
  obtain ⟨pk, t, x, tr, last, run⟩ := winning_sample_exists win
  letI : HashSemantics := world last
  let release := released pk (bitcoinSchedule l b A e r)
  have isStop : (jointStopped release (game l b A e r) ⟨[], ds⟩ []).isStop = true := by
    simpa only [jointStopWorld, run, Option.any_some] using stopWorld
  cases hjs : jointStopped release (game l b A e r) ⟨[], ds⟩ [] with
  | done _ _ => simp [hjs, JointOutcome.isStop] at isStop
  | exhausted _ => simp [hjs, JointOutcome.isStop] at isStop
  | hiddenHit stopPast role a =>
      have stopDisj : jointStopped release (game l b A e r) ⟨[], ds⟩ [] = .hiddenHit stopPast role a ∨
          jointStopped release (game l b A e r) ⟨[], ds⟩ [] = .prequeryReuse stopPast role a := Or.inl hjs
      have aMem : a ∈ sampledJointQueries l b A e r ds := by
        rw [sampledJointQueries_of_winning_run run]
        exact joint_stop_mem_publicQueries release (game l b A e r) ⟨[], ds⟩
          (by simp [hjs, JointOutcome.stopInput?])
      obtain ⟨before, row, after, split, pastEq, _, _⟩ :=
        joint_stop_sample_row release run stopDisj
      obtain ⟨earlier, earlierMem, earlierInput, earlierPriv⟩ :=
        joint_hidden_prior_row release (cacheTraceExact_empty ds) hjs
      have earlierInBefore : earlier ∈ before := by
        rw [pastEq] at earlierMem
        simpa only [List.append_nil, List.mem_reverse] using earlierMem
      obtain ⟨prodIdx, hprodLt, hprodEq⟩ := List.getElem_of_mem earlierInBefore
      have hprodTr : prodIdx < tr.length := by rw [split]; simp; omega
      have htrProd : tr[prodIdx]'hprodTr = earlier := by
        simpa [split, List.getElem_append_left hprodLt] using hprodEq
      have hbacked := sampled_game_private_row_stopChunkBacked hdepth run hprodTr
        (by rw [htrProd]; exact earlierPriv)
      rw [htrProd, earlierInput] at hbacked
      rcases hbacked with hsk | hprf | ⟨parent, hparentTake, hparentPriv, hparentNc, hparentChunk, hparentEdge⟩
      · left
        simp only [winningJointSeedSk, event, Bool.true_and, List.any_eq_true]
        exact ⟨a, List.mem_eraseDups.mpr aMem, hsk⟩
      · right; left
        simp only [winningJointSeedPrf, event, Bool.true_and, List.any_eq_true]
        exact ⟨a, List.mem_eraseDups.mpr aMem, hprf⟩
      · have hparentLtProd : parent < prodIdx := by
          have : (tr.take prodIdx).length = prodIdx := List.length_take_of_le (by omega)
          omega
        have hparentLtStop : parent < stopPast.length := by
          have hblen : before.length = stopPast.length := by
            have := congrArg List.length pastEq
            simpa using this.symm
          omega
        have hparentTr : parent < tr.length := by omega
        have htakeGet : (tr.take prodIdx)[parent]'hparentTake = tr[parent]'hparentTr :=
          List.getElem_take
        rw [htakeGet] at hparentPriv hparentNc hparentChunk hparentEdge
        obtain ⟨pubBefore, pubEntry, pubAfter, pubSplit, pubOrd, pubInput, pubFresh⟩ :=
          joint_stop_first_public_use release run stopDisj
        have hchunkPub : truncate16 (tr[parent]'hparentTr).output ∈ stopChunks pubEntry.input := by
          rw [pubInput]; exact hparentChunk
        obtain ⟨firstIdx, firstRow, beforeDraw, afterDraw, hfirstLe, hsplit, hlen, hinpEq, houtEq, hpriv,
          ⟨idx, within, pref, hbfd, hprefTr, hdsEq⟩, htiming⟩ :=
          joint_stop_predecessor_timing release run stopDisj pubSplit pubOrd
            hparentLtStop (List.getElem?_eq_getElem hparentTr) hparentPriv
        have hfirstNc : ¬ IsControlOrRootInput (seedNode (splitSeed e).2.2) firstRow.input := by
          rw [hinpEq]; exact hparentNc
        have hfirstEdge : HonestEdge (seedNode (splitSeed e).2.2) firstRow.input (truncate16 (ds[idx]'within)) pubEntry.input := by
          rw [hinpEq, pubInput, ← hdsEq, houtEq]; exact hparentEdge
        have hchunkDs : truncate16 (ds[idx]'within) ∈ stopChunks pubEntry.input := by
          rw [← hdsEq, houtEq]; exact hchunkPub
        rcases htiming with hfuture | hprior
        · right; right; left
          refine ⟨idx, within, ?_⟩
          have hmemTake : pubEntry ∈ tr.take firstIdx :=
            first_public_row_before_draw tr pubBefore pubAfter pubEntry firstIdx pubSplit hfuture
          have htakeEq : tr.take firstIdx = beforeDraw := by
            rw [hsplit, ← hlen, List.take_append_length]
          rw [htakeEq, ← hprefTr] at hmemTake
          have hchunk := mem_traceStopChunks_of_ordinary hmemTake pubOrd hchunkDs
          have hfirstLtStop : pref.trace.length < stopPast.length := by
            rw [hprefTr, hlen]; omega
          have hcost := future_prefix_block_budget run win stopDisj
            ⟨firstRow :: afterDraw, by rw [hprefTr]; exact hsplit⟩ hfirstLtStop
          simp only [winningJointFutureDraw, event, Bool.true_and, List.getElem?_eq_getElem within,
            hbfd, Option.any_some, decide_eq_true_eq]
          exact ⟨hcost, hchunk⟩
        · right; right; right
          refine ⟨idx, within, event, pk, t, x, tr, last, pubBefore, pubEntry, pubAfter,
            firstIdx, within, pref, firstRow, beforeDraw, afterDraw,
            run, pubSplit, pubOrd, pubInput.symm ▸ aMem, hprior, hsplit, hlen, hpriv,
            hbfd, hprefTr, hfirstNc, hchunkDs, hfirstEdge, pubInput.symm ▸ pubFresh,
            stopPast, role, pubInput ▸ stopDisj⟩
  | prequeryReuse stopPast role a =>
      have stopDisj : jointStopped release (game l b A e r) ⟨[], ds⟩ [] = .hiddenHit stopPast role a ∨
          jointStopped release (game l b A e r) ⟨[], ds⟩ [] = .prequeryReuse stopPast role a := Or.inr hjs
      have aMem : a ∈ sampledJointQueries l b A e r ds := by
        rw [sampledJointQueries_of_winning_run run]
        exact joint_stop_mem_publicQueries release (game l b A e r) ⟨[], ds⟩
          (by simp [hjs, JointOutcome.stopInput?])
      obtain ⟨before, row, after, split, pastEq, rowRole, rowInput⟩ :=
        joint_stop_sample_row release run stopDisj
      have hprivRole : ordinary role = false := by
        have hsig := sampled_game_prequery_role_signing run release hjs
        simp [hsig, ordinary]
      have hblen : before.length = stopPast.length := by
        have := congrArg List.length pastEq
        simpa using this.symm
      have hrowTr : stopPast.length < tr.length := by rw [split]; simp; omega
      have htrRow : tr[stopPast.length]'hrowTr = row := by
        simp [split, ← hblen]
      have hbacked := sampled_game_private_row_stopChunkBacked hdepth run hrowTr
        (by rw [htrRow, rowRole]; exact hprivRole)
      rw [htrRow, rowInput] at hbacked
      rcases hbacked with hsk | hprf | ⟨parent, hparentTake, hparentPriv, hparentNc, hparentChunk, hparentEdge⟩
      · left
        simp only [winningJointSeedSk, event, Bool.true_and, List.any_eq_true]
        exact ⟨a, List.mem_eraseDups.mpr aMem, hsk⟩
      · right; left
        simp only [winningJointSeedPrf, event, Bool.true_and, List.any_eq_true]
        exact ⟨a, List.mem_eraseDups.mpr aMem, hprf⟩
      · have hparentLtStop : parent < stopPast.length := by
          have : (tr.take stopPast.length).length = stopPast.length :=
            List.length_take_of_le (by omega)
          omega
        have hparentTr : parent < tr.length := by omega
        have htakeGet : (tr.take stopPast.length)[parent]'hparentTake = tr[parent]'hparentTr :=
          List.getElem_take
        rw [htakeGet] at hparentPriv hparentNc hparentChunk hparentEdge
        obtain ⟨pubBefore, pubEntry, pubAfter, pubSplit, pubOrd, pubInput, pubFresh⟩ :=
          joint_stop_first_public_use release run stopDisj
        have hchunkPub : truncate16 (tr[parent]'hparentTr).output ∈ stopChunks pubEntry.input := by
          rw [pubInput]; exact hparentChunk
        obtain ⟨firstIdx, firstRow, beforeDraw, afterDraw, hfirstLe, hsplit, hlen, hinpEq, houtEq, hpriv,
          ⟨idx, within, pref, hbfd, hprefTr, hdsEq⟩, htiming⟩ :=
          joint_stop_predecessor_timing release run stopDisj pubSplit pubOrd
            hparentLtStop (List.getElem?_eq_getElem hparentTr) hparentPriv
        have hfirstNc : ¬ IsControlOrRootInput (seedNode (splitSeed e).2.2) firstRow.input := by
          rw [hinpEq]; exact hparentNc
        have hfirstEdge : HonestEdge (seedNode (splitSeed e).2.2) firstRow.input (truncate16 (ds[idx]'within)) pubEntry.input := by
          rw [hinpEq, pubInput, ← hdsEq, houtEq]; exact hparentEdge
        have hchunkDs : truncate16 (ds[idx]'within) ∈ stopChunks pubEntry.input := by
          rw [← hdsEq, houtEq]; exact hchunkPub
        rcases htiming with hfuture | hprior
        · right; right; left
          refine ⟨idx, within, ?_⟩
          have hmemTake : pubEntry ∈ tr.take firstIdx :=
            first_public_row_before_draw tr pubBefore pubAfter pubEntry firstIdx pubSplit hfuture
          have htakeEq : tr.take firstIdx = beforeDraw := by
            rw [hsplit, ← hlen, List.take_append_length]
          rw [htakeEq, ← hprefTr] at hmemTake
          have hchunk := mem_traceStopChunks_of_ordinary hmemTake pubOrd hchunkDs
          have hfirstLtStop : pref.trace.length < stopPast.length := by
            rw [hprefTr, hlen]; omega
          have hcost := future_prefix_block_budget run win stopDisj
            ⟨firstRow :: afterDraw, by rw [hprefTr]; exact hsplit⟩ hfirstLtStop
          simp only [winningJointFutureDraw, event, Bool.true_and, List.getElem?_eq_getElem within,
            hbfd, Option.any_some, decide_eq_true_eq]
          exact ⟨hcost, hchunk⟩
        · right; right; right
          refine ⟨idx, within, event, pk, t, x, tr, last, pubBefore, pubEntry, pubAfter,
            firstIdx, within, pref, firstRow, beforeDraw, afterDraw,
            run, pubSplit, pubOrd, pubInput.symm ▸ aMem, hprior, hsplit, hlen, hpriv,
            hbfd, hprefTr, hfirstNc, hchunkDs, hfirstEdge, pubInput.symm ▸ pubFresh,
            stopPast, role, pubInput ▸ stopDisj⟩

end Shrincs.Security.ROM.FirstHidden
