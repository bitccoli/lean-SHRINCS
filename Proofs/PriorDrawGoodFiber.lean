import Proofs.PriorDrawFiber
import Proofs.PriorBadDrawMass
import Proofs.JointStopClassified

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay DigestSpace

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- The input named by a stopped fresh-draw prefix is the input of the next
    sampled trace row. -/
theorem beforeFreshDraw_input_of_split
    {p : Query α} {ds : List Digest} {out : α} {tr : Trace} {last : Table}
    {idx : Nat} {pref : DrawPrefix} {before after : Trace} {row : Entry}
    (run : p.sample ⟨[], ds⟩ = some (out, tr, last))
    (stop : beforeFreshDraw p ⟨[], ds⟩ idx = some pref)
    (split : tr = before ++ row :: after)
    (traceEq : pref.trace = before) : row.input = pref.input := by
  obtain ⟨d, suffix, split', _⟩ := beforeFreshDraw_sound stop run
  rw [traceEq] at split'
  have h : row :: after = ⟨pref.role, pref.input, d⟩ :: suffix := by
    apply List.append_cancel_left (as := before)
    exact split.symm.trans split'
  exact congrArg Entry.input (List.cons.inj h).1

/-- Two winning prior-draw hits on good resampled digests have comparable
    publish-stopped public-query prefixes. -/
theorem qs_prior_comparable_of_good_hits
    {l : Layout} (hpos : 0 < l.depth) {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {idx : Nat} {rest : List Digest}
    (hidx : idx ≤ rest.length) (hseed : goodPubSeed e)
    {d₁ d₂ : Digest}
    (good₁ : badDrawBool e rest d₁ = false)
    (good₂ : badDrawBool e rest d₂ = false)
    (hit₁ : PriorPrivateDrawHit l b A idx (e, r, insertAt idx d₁ rest))
    (_hit₂ : PriorPrivateDrawHit l b A idx (e, r, insertAt idx d₂ rest)) :
    qs_prior l b A e r idx (insertAt idx d₁ rest) <+:
      qs_prior l b A e r idx (insertAt idx d₂ rest) ∨
    qs_prior l b A e r idx (insertAt idx d₂ rest) <+:
      qs_prior l b A e r idx (insertAt idx d₁ rest) := by
  rcases hit₁ with ⟨_, pk, t, x, tr, last, pubBefore, pubEntry, pubAfter,
    firstIdx, within, pref, firstRow, beforeDraw, afterDraw,
    run, _, _, _, _, split, _, priv, stop, traceEq, nonControl, _, _, _, _⟩
  have inputEq : firstRow.input = pref.input :=
    beforeFreshDraw_input_of_split run stop split traceEq
  have split' : tr = pref.trace ++ firstRow :: afterDraw := by
    simpa only [traceEq] using split
  exact qs_prior_comparable hpos hidx hseed good₁ good₂ run stop split'
    priv nonControl inputEq

noncomputable def priorGoodHit (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n) (idx : Nat) (ds : List Digest) : Bool := by
  classical
  exact decide (PriorPrivateDrawHit l b A idx (e, r, ds)) && !badDrawAt e idx ds

/-- A fixed-coordinate prior hit has the desired 128-bit fiber bound once its
    consumed node is found in the publish-stopped public query list. The
    excluded bad digests are accounted for separately by `badDrawTape_bound`. -/
theorem prior_good_hit_fiber_bound
    {l : Layout} (hpos : 0 < l.depth) {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {idx : Nat} {rest : List Digest}
    (hidx : idx ≤ rest.length) (hseed : goodPubSeed e) :
    domain.countP (fun d =>
      priorGoodHit l b A e r idx (insertAt idx d rest) &&
      decide (truncate16 d ∈
        alignedFullStopChunks (qs_prior l b A e r idx (insertAt idx d rest)))) ≤
      4 * b.hash * 2^128 := by
  classical
  let W : Digest → Bool := fun d =>
    priorGoodHit l b A e r idx (insertAt idx d rest)
  have comparable : ∀ d₁ d₂, W d₁ = true → W d₂ = true →
      qs_prior l b A e r idx (insertAt idx d₁ rest) <+:
        qs_prior l b A e r idx (insertAt idx d₂ rest) ∨
      qs_prior l b A e r idx (insertAt idx d₂ rest) <+:
        qs_prior l b A e r idx (insertAt idx d₁ rest) := by
    intro d₁ d₂ h₁ h₂
    simp only [W, priorGoodHit, badDrawAt_insertAt e idx d₁ rest hidx] at h₁
    simp only [W, priorGoodHit, badDrawAt_insertAt e idx d₂ rest hidx] at h₂
    obtain ⟨hit₁, good₁⟩ := Bool.and_eq_true_iff.mp h₁
    obtain ⟨hit₂, good₂⟩ := Bool.and_eq_true_iff.mp h₂
    have good₁' : badDrawBool e rest d₁ = false := by
      cases h : badDrawBool e rest d₁ <;> simp [h] at good₁ ⊢
    have good₂' : badDrawBool e rest d₂ = false := by
      cases h : badDrawBool e rest d₂ <;> simp [h] at good₂ ⊢
    exact qs_prior_comparable_of_good_hits hpos hidx hseed
      good₁' good₂'
      (of_decide_eq_true hit₁) (of_decide_eq_true hit₂)
  have cap : ∀ d ∈ domain, W d = true →
      (alignedFullStopChunks (qs_prior l b A e r idx
        (insertAt idx d rest))).length ≤ 4 * b.hash := by
    intro d _ hw
    simp only [W, priorGoodHit, badDrawAt_insertAt e idx d rest hidx] at hw
    have hit : PriorPrivateDrawHit l b A idx (e, r, insertAt idx d rest) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hw).1
    rcases hit with ⟨event, pk, t, x, tr, last, _, _, _, _, _, _, _, _, _,
      run, _⟩
    exact qs_prior_full_stop_chunks_budget run event
  exact canonical_fullStopChunk_fiber_bound
    (fun d => qs_prior l b A e r idx (insertAt idx d rest)) W b.hash
    comparable cap

noncomputable def priorGoodChunkHit (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n) (idx : Nat) (ds : List Digest) : Bool :=
  priorGoodHit l b A e r idx ds &&
    match ds[idx]? with
    | none => false
    | some d => decide (truncate16 d ∈ alignedFullStopChunks (qs_prior l b A e r idx ds))

theorem prior_draws_member_length {q : Nat} {ds : List Digest}
    (h : ds ∈ Grinding.draws domain q) : ds.length = q := by
  induction q generalizing ds with
  | zero => simp [Grinding.draws] at h; subst h; rfl
  | succ n ih =>
      change ds ∈ domain.flatMap (fun d => (Grinding.draws domain n).map (d :: ·)) at h
      obtain ⟨d, _, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨rest, hr, rfl⟩ := List.mem_map.mp hm
      simp [ih hr]

private theorem insertAt_get (idx : Nat) (d : Digest) (rest : List Digest)
    (hidx : idx ≤ rest.length) : (insertAt idx d rest)[idx]? = some d := by
  induction idx generalizing rest with
  | zero => cases rest <;> rfl
  | succ j ih =>
      cases rest with
      | nil => simp at hidx
      | cons x xs =>
          simp only [insertAt, List.getElem?_cons_succ]
          exact ih xs (by simp at hidx; omega)

/-- Count all good prior-draw chunk hits on one fixed tape coordinate. -/
theorem prior_good_chunk_coordinate_bound
    {l : Layout} (hpos : 0 < l.depth) {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {q idx : Nat}
    (hi : idx < q) (hseed : goodPubSeed e) :
    (Grinding.draws domain q).countP (priorGoodChunkHit l b A e r idx) *
        domain.length ≤
      domain.length ^ q * (4 * b.hash * 2^128) := by
  have fiber := draws_countP_of_fiber_bound domain q idx
    (4 * b.hash * 2^128) hi (priorGoodChunkHit l b A e r idx) (by
      intro rest hrest
      have len : rest.length = q - 1 := prior_draws_member_length hrest
      have le : idx ≤ rest.length := by omega
      have heq : domain.countP (fun d =>
          priorGoodChunkHit l b A e r idx (insertAt idx d rest)) =
          domain.countP (fun d =>
            priorGoodHit l b A e r idx (insertAt idx d rest) &&
            decide (truncate16 d ∈
              alignedFullStopChunks (qs_prior l b A e r idx
                (insertAt idx d rest)))) := by
        apply List.countP_congr
        intro d _
        simp only [priorGoodChunkHit, insertAt_get idx d rest le]
      rw [heq]
      exact prior_good_hit_fiber_bound hpos le hseed)
  have hpow : domain.length ^ (q - 1) * domain.length = domain.length ^ q := by
    cases q with
    | zero => omega
    | succ n => exact (Nat.pow_succ domain.length n).symm
  calc
    _ ≤ (domain.length ^ (q - 1) * (4 * b.hash * 2^128)) * domain.length :=
      Nat.mul_le_mul_right domain.length fiber
    _ = (domain.length ^ (q - 1) * domain.length) * (4 * b.hash * 2^128) := by
      rw [Nat.mul_right_comm]
    _ = domain.length ^ q * (4 * b.hash * 2^128) := by rw [hpow]

/-- Union bound for all good prior-draw chunk hits on a fixed key and coin
    tape. -/
theorem prior_good_chunk_tape_bound
    {l : Layout} (hpos : 0 < l.depth) {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} (q : Nat) (hseed : goodPubSeed e) :
    (Grinding.draws domain q).countP (fun ds =>
      (List.range q).any (fun idx => priorGoodChunkHit l b A e r idx ds)) *
        domain.length ≤
      domain.length ^ q * (q * (4 * b.hash * 2^128)) := by
  have hsum := countP_any_indexed (Grinding.draws domain q) (List.range q)
    (priorGoodChunkHit l b A e r)
  have hcoord : ∀ idx ∈ List.range q,
      (Grinding.draws domain q).countP (priorGoodChunkHit l b A e r idx) *
        domain.length ≤ domain.length ^ q * (4 * b.hash * 2^128) := by
    intro idx hmem
    exact prior_good_chunk_coordinate_bound hpos (List.mem_range.mp hmem) hseed
  have hmul : ∀ (xs : List Nat) (M : Nat),
      (∀ idx ∈ xs,
        (Grinding.draws domain q).countP (priorGoodChunkHit l b A e r idx) *
          domain.length ≤ M) →
      (xs.map fun idx => (Grinding.draws domain q).countP
        (priorGoodChunkHit l b A e r idx)).sum * domain.length ≤
        xs.length * M := by
    intro xs M hM
    induction xs with
    | nil => simp
    | cons idx rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons,
          Nat.add_mul, Nat.succ_mul]
        have h1 := hM idx List.mem_cons_self
        have h2 := ih (fun j hj => hM j (List.mem_cons_of_mem _ hj))
        omega
  have htotal := hmul (List.range q)
    (domain.length ^ q * (4 * b.hash * 2^128)) hcoord
  rw [List.length_range] at htotal
  calc
    _ ≤ ((List.range q).map fun idx => (Grinding.draws domain q).countP
        (priorGoodChunkHit l b A e r idx)).sum * domain.length :=
      Nat.mul_le_mul_right domain.length hsum
    _ ≤ q * (domain.length ^ q * (4 * b.hash * 2^128)) := htotal
    _ = domain.length ^ q * (q * (4 * b.hash * 2^128)) := by
      rw [Nat.mul_left_comm]

noncomputable def priorGoodChunkWorld (l : Layout) (b : Budget)
    (A : Adversary n) (q : Nat) (w : Trial n) : Bool := by
  classical
  exact decide (goodPubSeed w.1) &&
    (List.range q).any (fun idx => priorGoodChunkHit l b A w.1 w.2.1 idx w.2.2)

/-- The good-draw prior-hit event is bounded over the full joint ideal-oracle
    ensemble. This theorem does not assume a publication classification. -/
theorem prior_good_chunk_joint_bound
    {l : Layout} (hpos : 0 < l.depth) {b : Budget}
    {A : Adversary n} (q : Nat) :
    (jointWorlds n q).countP (priorGoodChunkWorld l b A q) * domain.length ≤
      total n q * (q * (4 * b.hash * 2^128)) := by
  apply countP_jointWorlds_of_draws_bound
  intro e r
  classical
  by_cases hseed : goodPubSeed e
  · have heq : (fun ds => priorGoodChunkWorld l b A q (e, r, ds)) =
        (fun ds => (List.range q).any (fun idx =>
          priorGoodChunkHit l b A e r idx ds)) := by
      funext ds
      simp [priorGoodChunkWorld, hseed]
    rw [heq]
    exact prior_good_chunk_tape_bound hpos q hseed
  · have heq : (fun ds => priorGoodChunkWorld l b A q (e, r, ds)) =
        (fun _ => false) := by
      funext ds
      simp [priorGoodChunkWorld, hseed]
    rw [heq]
    simp

end Shrincs.Security.ROM.FirstHidden
