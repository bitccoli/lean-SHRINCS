import Proofs.PriorDrawChunk
import Proofs.BadSeedMass
import Proofs.PriorHitNotReleasedAll

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay DigestSpace

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- A contained prior hit on a nonexceptional draw is one of the events
    counted by the proved good-draw joint fiber bound. -/
theorem priorGoodChunkHit_of_hit
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {idx : Nat} {ds : List Digest}
    (hit : PriorPrivateDrawHit l b A idx (e, r, ds))
    (good : badDrawAt e idx ds = false)
    (contained : ∃ (hi : idx < ds.length),
      truncate16 (ds[idx]'hi) ∈
        alignedFullStopChunks (qs_prior l b A e r idx ds)) :
    priorGoodChunkHit l b A e r idx ds = true := by
  classical
  obtain ⟨hi, hmem⟩ := contained
  simp only [priorGoodChunkHit, priorGoodHit, good, Bool.not_false,
    Bool.and_true, List.getElem?_eq_getElem hi, Option.some.injEq]
  simp [hit, hmem]

/-- Exact remaining structural obligation: a prior private draw used in a
    winning joint stop appears in the publish-stopped public query prefix,
    provided the key and tape avoid the separately counted bad events. -/
def PriorHitContained (l : Layout) (b : Budget) (A : Adversary n) (q : Nat) : Prop :=
  ∀ (e : Fin (2^384)) (r : Fin n) (ds : List Digest),
    ds.length = q → goodPriorTape e ds →
    ∀ idx < q, PriorPrivateDrawHit l b A idx (e, r, ds) →
      ∃ (hi : idx < ds.length),
        truncate16 (ds[idx]'hi) ∈
          alignedFullStopChunks (qs_prior l b A e r idx ds)

private theorem jointWorlds_tape_length {w : Trial n}
    (hmem : w ∈ jointWorlds n q) : w.2.2.length = q := by
  rcases w with ⟨e, r, ds⟩
  unfold jointWorlds at hmem
  obtain ⟨⟨er, ds'⟩, hm, hw⟩ := List.mem_map.mp hmem
  have hdsEq : ds' = ds := by
    have h := congrArg (fun z : Trial n => z.2.2) hw
    simpa using h
  unfold experiments at hm
  obtain ⟨er', _, htail⟩ := List.mem_flatMap.mp hm
  obtain ⟨ds'', hdraw, hpair⟩ := List.mem_map.mp htail
  have hdsEq' : ds'' = ds' := by
    have h := congrArg Prod.snd hpair
    simpa using h
  rw [← hdsEq, ← hdsEq']
  exact prior_draws_member_length hdraw

/-- The remaining structural containment lemma would place every prior hit
    in one of three already bounded events: an exceptional public seed, a
    bad tape draw, or a good publish-stopped chunk hit. -/
theorem prior_private_hit_covered
    {l : Layout} {b : Budget} {A : Adversary n} {q : Nat}
    (contained : PriorHitContained l b A q)
    (w : Trial n) (hmem : w ∈ jointWorlds n q)
    (hit : (nonzeroPubSeed w.1 &&
      (List.range q).any (fun idx => priorPrivateDrawBool l b A idx w)) = true) :
    badPubSeed w.1 = true ∨
    (List.range q).any (fun idx => badDrawAt w.1 idx w.2.2) = true ∨
    priorGoodChunkWorld l b A q w = true := by
  classical
  obtain ⟨_, hany⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨idx, hi, hprior⟩ := List.any_eq_true.mp hany
  have hhit : PriorPrivateDrawHit l b A idx w := by
    simpa only [priorPrivateDrawBool, decide_eq_true_eq] using hprior
  by_cases hseed : goodSeedConst (seedNode (splitSeed w.1).2.2)
  · right
    by_cases hbad : (List.range q).any
        (fun i => badDrawAt w.1 i w.2.2) = true
    · exact Or.inl hbad
    · right
      have hbadFalse : (List.range q).any
          (fun i => badDrawAt w.1 i w.2.2) = false :=
        Bool.eq_false_iff.mpr hbad
      have hlen : w.2.2.length = q := jointWorlds_tape_length hmem
      have goodTape := goodPriorTape_of_badDrawEvent_false
        w.1 q w.2.2 hlen hseed hbadFalse
      have goodPub : goodPubSeed w.1 := goodPriorTape_goodPubSeed goodTape
      have hnoBad : badDrawAt w.1 idx w.2.2 = false :=
        Bool.eq_false_iff.mpr ((List.any_eq_false.mp hbadFalse) idx hi)
      have hcontained := contained w.1 w.2.1 w.2.2 hlen goodTape
        idx (List.mem_range.mp hi) hhit
      have hchunk := priorGoodChunkHit_of_hit hhit hnoBad hcontained
      have hanyChunk : (List.range q).any
          (fun i => priorGoodChunkHit l b A w.1 w.2.1 i w.2.2) = true :=
        List.any_eq_true.mpr ⟨idx, hi, hchunk⟩
      unfold priorGoodChunkWorld
      simp [goodPub, hanyChunk]
  · left
    simp [badPubSeed, hseed]

private theorem countP_or_le (xs : List α) (f g : α → Bool) :
    xs.countP (fun x => f x || g x) ≤ xs.countP f + xs.countP g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases hf : f x <;> cases hg : g x <;> simp [hf, hg] <;> omega

/-- Conditional numerical prior-hit bound with a single structural
    containment premise. The three event allowances are all proved. -/
theorem prior_private_hit_bound_of_contained
    {l : Layout} (hpos : 0 < l.depth) {b : Budget} {A : Adversary n} (q : Nat)
    (contained : PriorHitContained l b A q) :
    (jointWorlds n q).countP (fun w =>
      nonzeroPubSeed w.1 &&
        (List.range q).any (fun idx => priorPrivateDrawBool l b A idx w)) *
      domain.length ≤
    total n q * ((5 + q * (q - 1 + 10) + q * (4 * b.hash)) * 2^128) := by
  let badSeed : Trial n → Bool := fun w => badPubSeed w.1
  let badDraw : Trial n → Bool := fun w =>
    (List.range q).any (fun idx => badDrawAt w.1 idx w.2.2)
  let goodChunk : Trial n → Bool := priorGoodChunkWorld l b A q
  have cover : (jointWorlds n q).countP (fun w =>
      nonzeroPubSeed w.1 &&
        (List.range q).any (fun idx => priorPrivateDrawBool l b A idx w)) ≤
      (jointWorlds n q).countP (fun w => badSeed w || badDraw w || goodChunk w) := by
    apply List.countP_mono_left
    intro w hw hh
    rcases prior_private_hit_covered contained w hw hh with hs | hd | hc
    · simp [badSeed, hs]
    · simp [badDraw, hd]
    · simp [goodChunk, hc]
  have union : (jointWorlds n q).countP
      (fun w => badSeed w || badDraw w || goodChunk w) ≤
      (jointWorlds n q).countP badSeed +
        (jointWorlds n q).countP badDraw +
        (jointWorlds n q).countP goodChunk := by
    have h1 := countP_or_le (jointWorlds n q)
      (fun w => badSeed w || badDraw w) goodChunk
    have h2 := countP_or_le (jointWorlds n q) badSeed badDraw
    omega
  have hs := bad_public_seed_joint n q
  have hd := badDrawJoint_bound n q
  have hc := prior_good_chunk_joint_bound (l := l) (b := b) (A := A)
    hpos q
  have scaled := Nat.mul_le_mul_right domain.length (Nat.le_trans cover union)
  have hsum :
      (jointWorlds n q).countP badSeed * domain.length +
      (jointWorlds n q).countP badDraw * domain.length +
      (jointWorlds n q).countP goodChunk * domain.length ≤
      total n q * (5 * 2^128) +
      total n q * (q * ((q - 1 + 10) * 2^128)) +
      total n q * (q * (4 * b.hash * 2^128)) := by
    exact Nat.add_le_add (Nat.add_le_add hs hd) hc
  calc
    _ ≤ ((jointWorlds n q).countP badSeed +
        (jointWorlds n q).countP badDraw +
        (jointWorlds n q).countP goodChunk) * domain.length := scaled
    _ = (jointWorlds n q).countP badSeed * domain.length +
        (jointWorlds n q).countP badDraw * domain.length +
        (jointWorlds n q).countP goodChunk * domain.length := by
      rw [Nat.add_mul, Nat.add_mul]
    _ ≤ total n q * (5 * 2^128) +
        total n q * (q * ((q - 1 + 10) * 2^128)) +
        total n q * (q * (4 * b.hash * 2^128)) := hsum
    _ = total n q * ((5 + q * (q - 1 + 10) + q * (4 * b.hash)) * 2^128) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]

/-- The complete classical joint-stop numerator follows from the one
    remaining structural prior-hit containment premise. -/
theorem winningJointStopWorld_bound_of_contained
    (l : Layout) (depth : l.depth = 8) (b : Budget) (A : Adversary n)
    (q : Nat) (hq : Work.bxKeygenDraws ≤ q)
    (contained : PriorHitContained l b A q) :
    (jointWorlds n q).countP (winningJointStopWorld l b A) * domain.length ≤
      total n q *
        ((1 + 5 + 2 * b.hash + q * (q - 1 + 10) +
          2 * q * (4 * b.hash)) * 2^128) := by
  have hpos : 0 < l.depth := by omega
  have prior := prior_private_hit_bound_of_contained hpos q contained
  have bound := winningJointStopWorld_bound_of_prior l depth b A q
    ((5 + q * (q - 1 + 10) + q * (4 * b.hash)) * 2^128) hq prior
  have arith :
      (1 + 2 * b.hash + q * (4 * b.hash)) * 2^128 +
        (5 + q * (q - 1 + 10) + q * (4 * b.hash)) * 2^128 =
      (1 + 5 + 2 * b.hash + q * (q - 1 + 10) +
        2 * q * (4 * b.hash)) * 2^128 := by
    have hdup : 2 * q * (4 * b.hash) =
        q * (4 * b.hash) + q * (4 * b.hash) := by
      simp only [Nat.two_mul, Nat.add_mul]
    rw [← Nat.add_mul]
    congr 1
    rw [hdup]
    omega
  calc
    _ ≤ total n q *
        ((1 + 2 * b.hash + q * (4 * b.hash)) * 2^128 +
          (5 + q * (q - 1 + 10) + q * (4 * b.hash)) * 2^128) := bound
    _ = total n q *
        ((1 + 5 + 2 * b.hash + q * (q - 1 + 10) +
          2 * q * (4 * b.hash)) * 2^128) := congrArg (total n q * ·) arith

/-- Every prior private draw hit on a good key and good tape lies in the
    publish-stopped public query prefix `qs_prior`. -/
theorem priorHitContained
    {l : Layout} (hdepth : l.depth = 8) {b : Budget} {A : Adversary n} {q : Nat} :
    PriorHitContained l b A q := by
  intro e r ds _ hgood idx _ hhit
  rcases hhit with ⟨_, pk, t, x, tr, last, pubBefore, pubEntry, pubAfter, _firstIdx,
    within, pref, firstRow, beforeDraw, afterDraw, run, hpubSplit, hpubOrd, hpubMem,
    _, hdrawSplit, _, _, hbfd, hprefTrace, hfirstNc, hchunk, hedge, hpubFresh, stopPast, role, stopDisj⟩
  dsimp only at *
  refine ⟨within, ?_⟩
  obtain ⟨suffix, hrowSplit⟩ := beforeFreshDraw_sample_row within hbfd run
  rw [hprefTrace] at hrowSplit
  have hfirstEq := (List.cons.inj (List.append_cancel_left (hdrawSplit.symm.trans hrowSplit))).1
  have hfirstIn : firstRow.input = pref.input := by rw [hfirstEq]
  have hfirstOut : firstRow.output = ds[idx]'within := by rw [hfirstEq]
  have hfirstMem : firstRow ∈ tr := by rw [hdrawSplit]; simp
  have hpkSeed : pk.seed = seedNode (splitSeed e).2.2 := by
    letI : HashSemantics := world last
    have hpk0 := sampled_game_public_key run
    have hseedEq := joined_public_seed (splitSeed e) l
    rw [join_split_seed] at hseedEq
    rw [hpk0, hseedEq]
  have hstop : letI : HashSemantics := world last
      (jointStopped (released pk (bitcoinSchedule l b A e r))
        (game l b A e r) ⟨[], ds⟩ []).isStop = true := by
    rcases stopDisj with h | h <;> simp [h, JointOutcome.isStop]
  have hnc : ¬ IsControlOrRootInput pk.seed pref.input := by
    rw [← hfirstIn, hpkSeed]; exact hfirstNc
  have hexclude : letI : HashSemantics := world last
      ∀ ev ∈ bitcoinSchedule l b A e r, ev.1 ≤ pubBefore.length →
        ∀ z, signed ev = some z →
          truncate16 (ds[idx]'within) ∉ sigNodes z.signature ∧
          pref.input ∉ inputs evalHash (inspect pk z) := by
    intro ev hevMem hevClk z hsigned
    have hex := prior_hit_not_released_earlier hdepth run hgood stopDisj
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpubSplit) hpubOrd rfl
      (fun row hrow hord heq => hpubFresh (List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨hrow, hord⟩, heq⟩))
      hfirstMem (hpkSeed ▸ hfirstNc) (hpkSeed ▸ hfirstOut ▸ hedge)
      ev hevMem hevClk z hsigned
    simpa only [hfirstOut, hfirstIn] using hex
  exact qs_prior_contains_chunk_of_no_publication run
    (List.getElem?_eq_getElem within) hbfd hpubSplit hpubOrd hpubMem hpubFresh hchunk
    hstop hnc hexclude

end Shrincs.Security.ROM.FirstHidden
