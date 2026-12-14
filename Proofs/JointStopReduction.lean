import Proofs.JointStopClassified
import Proofs.PatchedDrawCoupling
import Statements.ZeroSeedProfile

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay DigestSpace Grinding

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

attribute [local irreducible] domain game

private theorem draws_mem_len {α : Type} {D : List α} :
    ∀ {n : Nat} {xs : List α}, xs ∈ draws D n → xs.length = n
  | 0, xs, hx => by simp [draws] at hx; subst hx; rfl
  | k + 1, xs, hx => by
      change xs ∈ D.flatMap (fun d => (draws D k).map (d :: ·)) at hx
      obtain ⟨d, _, hmem⟩ := List.mem_flatMap.mp hx
      obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp hmem
      simp [draws_mem_len hys]

private theorem nodup_map_on {α β : Type} {xs : List α} {f : α → β}
    (hinj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂) (hxs : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      rcases List.nodup_cons.mp hxs with ⟨hx, hrest⟩
      refine List.nodup_cons.mpr ⟨?_, ih (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hrest⟩
      intro hmem
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
      exact hx (hinj x List.mem_cons_self y (List.mem_cons_of_mem _ hy) heq.symm ▸ hy)

private theorem nodup_product {α β : Type} {xs : List α} {ys : List β}
    (hxs : xs.Nodup) (hys : ys.Nodup) :
    (xs.flatMap fun x => ys.map (x, ·)).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      rcases List.nodup_cons.mp hxs with ⟨hx, hrest⟩
      simp only [List.flatMap_cons]
      apply List.nodup_append.mpr
      refine ⟨nodup_map_on (fun _ _ _ _ h => (Prod.mk.inj h).2) hys, ih hrest, ?_⟩
      intro p1 hp1 p2 hp2 heq
      subst heq
      obtain ⟨y1, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨x2, hx2, hp2'⟩ := List.mem_flatMap.mp hp2
      obtain ⟨y2, _, heq2⟩ := List.mem_map.mp hp2'
      exact hx ((Prod.mk.inj heq2).1 ▸ hx2)

private theorem draws_nodup_list {α : Type} {D : List α} (hD : D.Nodup) :
    ∀ n : Nat, (draws D n).Nodup
  | 0 => by simp [draws]
  | k + 1 => by
      have ih := draws_nodup_list hD k
      have hprod := nodup_product hD ih
      have hmap : draws D (k + 1) = (D.flatMap fun d => (draws D k).map (d, ·)).map
          (fun p => p.1 :: p.2) := by
        simp [draws, List.map_flatMap, List.map_map, Function.comp_def]
      rw [hmap]
      exact nodup_map_on (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by
        simp only [List.cons.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl) hprod

private theorem insertAt_getElem? {α : Type} :
    ∀ (i : Nat) (d : α) (rest : List α), i ≤ rest.length → (insertAt i d rest)[i]? = some d
  | 0, _, rest, _ => by cases rest <;> simp [insertAt]
  | k + 1, d, [], h => by simp at h
  | k + 1, d, _ :: xs, h => by
      simp only [insertAt, List.getElem?_cons_succ]
      exact insertAt_getElem? k d xs (by simp at h; omega)

private theorem countP_bijection {α β : Type} (xs : List α) (ys : List β)
    (f : α → β) (g : β → α)
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (hmem : ∀ x ∈ xs, f x ∈ ys)
    (hmem' : ∀ y ∈ ys, g y ∈ xs)
    (hfg : ∀ x ∈ xs, g (f x) = x)
    (hgf : ∀ y ∈ ys, f (g y) = y)
    (P : α → Bool) (Q : β → Bool)
    (hPQ : ∀ x ∈ xs, P x = Q (f x)) :
    xs.countP P = ys.countP Q := by
  have hnodupMap : (xs.map f).Nodup :=
    nodup_map_on (fun x₁ hx₁ x₂ hx₂ heq => by
      have := congrArg g heq
      rwa [hfg x₁ hx₁, hfg x₂ hx₂] at this) hxs
  have hperm : (xs.map f).Perm ys := by
    apply (List.perm_ext_iff_of_nodup hnodupMap hys).mpr
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hmem x hx
    · intro hy
      exact List.mem_map.mpr ⟨g y, hmem' y hy, hgf y hy⟩
  calc
    xs.countP P = xs.countP (fun x => Q (f x)) :=
      List.countP_congr (fun x hx => by rw [hPQ x hx])
    _ = (xs.map f).countP Q := (List.countP_map ..).symm
    _ = ys.countP Q := hperm.countP_eq Q

private theorem countP_flatMap_bound {α β : Type} (xs : List α) (f : α → List β)
    (P : β → Bool) (K : Nat)
    (hbound : ∀ x ∈ xs, (f x).countP P ≤ K) :
    (xs.flatMap f).countP P ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.countP_append, List.length_cons, Nat.succ_mul]
      have h1 := hbound x List.mem_cons_self
      have h2 := ih (fun y hy => hbound y (List.mem_cons_of_mem _ hy))
      omega

private theorem countP_fin384_of_sk_fiber (P : Fin (2^384) → Bool) (K : Nat)
    (hfiber : ∀ prf pubWord : Fin SeedRange,
      (List.finRange SeedRange).countP (fun sk => P (joinSeed (sk, prf, pubWord))) ≤ K) :
    (List.finRange (2^384)).countP P ≤ K * 2^256 := by
  let pairs : List (Fin SeedRange × Fin SeedRange) :=
    (List.finRange SeedRange).flatMap fun prf => (List.finRange SeedRange).map (prf, ·)
  let triples : List SeedWords :=
    pairs.flatMap fun pp => (List.finRange SeedRange).map (fun sk => (sk, pp.1, pp.2))
  have hnodupPairs : pairs.Nodup :=
    nodup_product (List.nodup_finRange _) (List.nodup_finRange _)
  have hnodupTriples : triples.Nodup := by
    have hnodupProd := nodup_product hnodupPairs (List.nodup_finRange SeedRange)
    have hmap : triples = (pairs.flatMap fun pp => (List.finRange SeedRange).map (pp, ·)).map
        (fun x => (x.2, x.1.1, x.1.2)) := by
      simp [triples, List.map_flatMap, List.map_map, Function.comp_def]
    rw [hmap]
    apply nodup_map_on _ hnodupProd
    intro a _ b _ heq
    rcases a with ⟨⟨p1, u1⟩, s1⟩
    rcases b with ⟨⟨p2, u2⟩, s2⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    rfl
  have hbij := countP_bijection (List.finRange (2^384)) triples
    splitSeed joinSeed (List.nodup_finRange _) hnodupTriples
    (fun e _ => by
      simp only [triples, pairs, List.mem_flatMap, List.mem_map]
      exact ⟨((splitSeed e).2.1, (splitSeed e).2.2),
        ⟨(splitSeed e).2.1, List.mem_finRange _, (splitSeed e).2.2, List.mem_finRange _, rfl⟩,
        (splitSeed e).1, List.mem_finRange _, rfl⟩)
    (fun _ _ => List.mem_finRange _)
    (fun e _ => join_split_seed e)
    (fun w _ => split_join_seed w)
    P (fun w => P (joinSeed w))
    (fun e _ => by rw [join_split_seed])
  rw [hbij]
  have hbound : triples.countP (fun w => P (joinSeed w)) ≤ pairs.length * K := by
    apply countP_flatMap_bound pairs _ _ K
    intro pp _
    rw [List.countP_map]
    exact hfiber pp.1 pp.2
  have hpairsLen : pairs.length = 2^256 := by
    have hlen : ∀ (xs : List (Fin SeedRange)),
        (xs.flatMap fun prf => (List.finRange SeedRange).map (prf, ·)).length =
          xs.length * SeedRange := by
      intro xs
      induction xs with
      | nil => simp
      | cons _ rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map,
            List.length_finRange, List.length_cons, ih]
          rw [Nat.succ_mul, Nat.add_comm]
    rw [hlen, List.length_finRange]
    decide
  rw [hpairsLen, Nat.mul_comm] at hbound
  exact hbound

private theorem countP_fin384_of_prf_fiber (P : Fin (2^384) → Bool) (K : Nat)
    (hfiber : ∀ sk pubWord : Fin SeedRange,
      (List.finRange SeedRange).countP (fun prf => P (joinSeed (sk, prf, pubWord))) ≤ K) :
    (List.finRange (2^384)).countP P ≤ K * 2^256 := by
  let pairs : List (Fin SeedRange × Fin SeedRange) :=
    (List.finRange SeedRange).flatMap fun sk => (List.finRange SeedRange).map (sk, ·)
  let triples : List SeedWords :=
    pairs.flatMap fun su => (List.finRange SeedRange).map (fun prf => (su.1, prf, su.2))
  have hnodupPairs : pairs.Nodup :=
    nodup_product (List.nodup_finRange _) (List.nodup_finRange _)
  have hnodupTriples : triples.Nodup := by
    have hnodupProd := nodup_product hnodupPairs (List.nodup_finRange SeedRange)
    have hmap : triples = (pairs.flatMap fun su => (List.finRange SeedRange).map (su, ·)).map
        (fun x => (x.1.1, x.2, x.1.2)) := by
      simp [triples, List.map_flatMap, List.map_map, Function.comp_def]
    rw [hmap]
    apply nodup_map_on _ hnodupProd
    intro a _ b _ heq
    rcases a with ⟨⟨s1, u1⟩, p1⟩
    rcases b with ⟨⟨s2, u2⟩, p2⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    rfl
  have hbij := countP_bijection (List.finRange (2^384)) triples
    splitSeed joinSeed (List.nodup_finRange _) hnodupTriples
    (fun e _ => by
      simp only [triples, pairs, List.mem_flatMap, List.mem_map]
      exact ⟨((splitSeed e).1, (splitSeed e).2.2),
        ⟨(splitSeed e).1, List.mem_finRange _, (splitSeed e).2.2, List.mem_finRange _, rfl⟩,
        (splitSeed e).2.1, List.mem_finRange _, rfl⟩)
    (fun _ _ => List.mem_finRange _)
    (fun e _ => join_split_seed e)
    (fun w _ => split_join_seed w)
    P (fun w => P (joinSeed w))
    (fun e _ => by rw [join_split_seed])
  rw [hbij]
  have hbound : triples.countP (fun w => P (joinSeed w)) ≤ pairs.length * K := by
    apply countP_flatMap_bound pairs _ _ K
    intro su _
    rw [List.countP_map]
    exact hfiber su.1 su.2
  have hpairsLen : pairs.length = 2^256 := by
    have hlen : ∀ (xs : List (Fin SeedRange)),
        (xs.flatMap fun sk => (List.finRange SeedRange).map (sk, ·)).length =
          xs.length * SeedRange := by
      intro xs
      induction xs with
      | nil => simp
      | cons _ rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map,
            List.length_finRange, List.length_cons, ih]
          rw [Nat.succ_mul, Nat.add_comm]
    rw [hlen, List.length_finRange]
    decide
  rw [hpairsLen, Nat.mul_comm] at hbound
  exact hbound

theorem countP_jointWorlds_of_entropy_bound
    (coins q K : Nat) (P : Trial coins → Bool)
    (hbound : ∀ (r : Fin coins) (ds : List Digest), ds ∈ draws domain q →
      (List.finRange (2^384)).countP (fun e => P (e, r, ds)) ≤ K * 2^256) :
    (jointWorlds coins q).countP P * domain.length ≤
      total coins q * (K * 2^128) := by
  let swapped : List (Trial coins) :=
    (draws domain q).flatMap fun ds =>
      (List.finRange coins).flatMap fun r =>
        (List.finRange (2^384)).map fun e => (e, r, ds)
  have hnodupJW : (jointWorlds coins q).Nodup := by
    unfold jointWorlds experiments tapes
    have h1 := nodup_product (List.nodup_finRange (2^384)) (List.nodup_finRange coins)
    have h2 := nodup_product h1 (draws_nodup_list domain_nodup q)
    apply nodup_map_on _ h2
    intro a _ b _ h
    rcases a with ⟨⟨e1, r1⟩, d1⟩
    rcases b with ⟨⟨e2, r2⟩, d2⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  have hnodupSw : swapped.Nodup := by
    let prodList := (draws domain q).flatMap fun ds =>
      ((List.finRange coins).flatMap fun r => (List.finRange (2^384)).map (r, ·)).map (ds, ·)
    have h1 := nodup_product (List.nodup_finRange coins) (List.nodup_finRange (2^384))
    have h2 : prodList.Nodup := nodup_product (draws_nodup_list domain_nodup q) h1
    have hmap : swapped = prodList.map (fun x => (x.2.2, x.2.1, x.1)) := by
      simp [swapped, prodList, List.map_flatMap, List.map_map, Function.comp_def]
    rw [hmap]
    apply nodup_map_on _ h2
    intro a _ b _ h
    rcases a with ⟨d1, r1, e1⟩
    rcases b with ⟨d2, r2, e2⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  have hperm : (jointWorlds coins q).Perm swapped := by
    apply (List.perm_ext_iff_of_nodup hnodupJW hnodupSw).mpr
    intro ⟨e, r, ds⟩
    simp only [jointWorlds, experiments, tapes, swapped, List.mem_map, List.mem_flatMap,
      List.mem_finRange, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨e', r'⟩, ds'⟩, ⟨⟨e'', r''⟩, ⟨e''', r''', h1⟩, ds'', hds, h2⟩, h3⟩
      rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
      rcases h3 with ⟨rfl, rfl, rfl⟩
      exact ⟨ds', hds, r', e', rfl, rfl, rfl⟩
    · rintro ⟨ds', hds, r', e', rfl, rfl, rfl⟩
      exact ⟨((e', r'), ds'), ⟨(e', r'), ⟨e', r', rfl⟩, ds', hds, rfl⟩, rfl, rfl, rfl⟩
  rw [hperm.countP_eq]
  have hsum : swapped.countP P ≤ (draws domain q).length * (coins * (K * 2^256)) := by
    apply countP_flatMap_bound (draws domain q) _ P (coins * (K * 2^256))
    intro ds hds
    have hr := countP_flatMap_bound (List.finRange coins)
      (fun r => (List.finRange (2^384)).map fun e => (e, r, ds)) P (K * 2^256)
      (fun r _ => by rw [List.countP_map]; exact hbound r ds hds)
    simpa [List.length_finRange] using hr
  rw [draws_length] at hsum
  have hscale := Nat.mul_le_mul_right domain.length hsum
  have hdom : domain.length = 2^256 := domain_length
  have hpow : (2 : Nat)^256 * 2^256 = 2^384 * 2^128 := by decide
  calc
    swapped.countP P * domain.length
      ≤ domain.length^q * (coins * (K * 2^256)) * domain.length := hscale
    _ = (2^384 * coins * domain.length^q) * (K * 2^128) := by
        rw [hdom]
        have h1 : (2^256)^q * (coins * (K * 2^256)) * 2^256 =
            coins * (2^256)^q * K * (2^256 * 2^256) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        rw [h1, hpow]
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = total coins q * (K * 2^128) := by
        simp [total, samples]

theorem countP_jointWorlds_of_draws_bound
    (coins q K : Nat) (P : Trial coins → Bool)
    (hbound : ∀ (e : Fin (2^384)) (r : Fin coins),
      (draws domain q).countP (fun ds => P (e, r, ds)) * domain.length ≤
        domain.length^q * K) :
    (jointWorlds coins q).countP P * domain.length ≤
      total coins q * K := by
  have hflat : (jointWorlds coins q).countP P =
      ((tapes coins).map fun er => (draws domain q).countP (fun ds => P (er.1, er.2, ds))).sum := by
    simp only [jointWorlds, experiments, List.countP_map, Function.comp_def]
    have haux : ∀ (xs : List (Fin (2^384) × Fin coins)),
        (xs.flatMap fun er => (draws domain q).map (er, ·)).countP
          (fun x => P (x.1.1, x.1.2, x.2)) =
          (xs.map fun er => (draws domain q).countP (fun ds => P (er.1, er.2, ds))).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons er rest ih =>
          simp only [List.flatMap_cons, List.countP_append, List.countP_map,
            List.map_cons, List.sum_cons, Function.comp_def, ih]
    exact haux (tapes coins)
  rw [hflat]
  have hle : ∀ (xs : List (Fin (2^384) × Fin coins)),
      (xs.map fun er => (draws domain q).countP (fun ds => P (er.1, er.2, ds))).sum *
        domain.length ≤ xs.length * (domain.length^q * K) := by
    intro xs
    induction xs with
    | nil => simp
    | cons er rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul]
        have h1 := hbound er.1 er.2
        omega
  have h1 := hle (tapes coins)
  have htlen : (tapes coins).length = samples coins := by
    simp only [tapes, samples]
    have hl : ∀ (xs : List (Fin (2^384))),
        (xs.flatMap fun e => (List.finRange coins).map (e, ·)).length = xs.length * coins := by
      intro xs
      induction xs with
      | nil => simp
      | cons _ rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map,
            List.length_finRange, List.length_cons, ih]
          rw [Nat.succ_mul, Nat.add_comm]
    rw [hl, List.length_finRange]
  rw [htlen] at h1
  simpa only [total, Nat.mul_assoc] using h1

/-- Nonzero public-seed predicate on key entropy. -/
def nonzeroPubSeed (e : Fin (2^384)) : Bool :=
  decide ((seedNode (splitSeed e).2.2).val ≠ List.replicate 16 0)

/-- Bound for the `skSeed`-guessing branch of `winningJointStopWorld`. -/
theorem winningJointSeedSk_bound
    (l : Layout) (depth : l.depth = 8) (b : Budget) (A : Adversary n) (q : Nat)
    (hq : Work.bxKeygenDraws ≤ q) :
    (jointWorlds n q).countP (fun w => nonzeroPubSeed w.1 && winningJointSeedSk l b A w) *
      domain.length ≤ total n q * (b.hash * 2^128) := by
  apply countP_jointWorlds_of_entropy_bound n q b.hash
  intro r ds hds
  have hlen : Work.bxKeygenDraws ≤ ds.length := by
    rw [draws_mem_len hds]; exact hq
  apply countP_fin384_of_sk_fiber
  intro prf pubWord
  by_cases hnz : (seedNode pubWord).val = List.replicate 16 0
  · have hzero : ∀ sk ∈ List.finRange SeedRange,
        (nonzeroPubSeed (joinSeed (sk, prf, pubWord)) &&
          winningJointSeedSk l b A (joinSeed (sk, prf, pubWord), r, ds)) = false := by
      intro sk _
      simp [nonzeroPubSeed, split_join_seed, hnz]
    rw [List.countP_eq_zero.mpr (fun sk hmem => by rw [hzero sk hmem]; decide)]
    exact Nat.zero_le _
  · have hsub : (List.finRange SeedRange).countP (fun sk =>
        nonzeroPubSeed (joinSeed (sk, prf, pubWord)) &&
          winningJointSeedSk l b A (joinSeed (sk, prf, pubWord), r, ds)) ≤
        (List.finRange SeedRange).countP (fun sk =>
          winningJointSeedSk l b A (joinSeed (sk, prf, pubWord), r, ds)) :=
      List.countP_mono_left (fun _ _ h => (Bool.and_eq_true_iff.mp h).2)
    exact Nat.le_trans hsub
      (winningJoint_seedSk_query_fiber l depth b A r prf pubWord ds hlen hnz)

/-- Bound for the `skPrf`-guessing branch of `winningJointStopWorld`. -/
theorem winningJointSeedPrf_bound
    (l : Layout) (depth : l.depth = 8) (b : Budget) (A : Adversary n) (q : Nat)
    (hq : Work.bxKeygenDraws ≤ q) :
    (jointWorlds n q).countP (fun w => nonzeroPubSeed w.1 && winningJointSeedPrf l b A w) *
      domain.length ≤ total n q * (b.hash * 2^128) := by
  apply countP_jointWorlds_of_entropy_bound n q b.hash
  intro r ds hds
  have hlen : Work.bxKeygenDraws ≤ ds.length := by
    rw [draws_mem_len hds]; exact hq
  apply countP_fin384_of_prf_fiber
  intro sk pubWord
  by_cases hnz : (seedNode pubWord).val = List.replicate 16 0
  · have hzero : ∀ prf ∈ List.finRange SeedRange,
        (nonzeroPubSeed (joinSeed (sk, prf, pubWord)) &&
          winningJointSeedPrf l b A (joinSeed (sk, prf, pubWord), r, ds)) = false := by
      intro prf _
      simp [nonzeroPubSeed, split_join_seed, hnz]
    rw [List.countP_eq_zero.mpr (fun prf hmem => by rw [hzero prf hmem]; decide)]
    exact Nat.zero_le _
  · have hsub : (List.finRange SeedRange).countP (fun prf =>
        nonzeroPubSeed (joinSeed (sk, prf, pubWord)) &&
          winningJointSeedPrf l b A (joinSeed (sk, prf, pubWord), r, ds)) ≤
        (List.finRange SeedRange).countP (fun prf =>
          winningJointSeedPrf l b A (joinSeed (sk, prf, pubWord), r, ds)) :=
      List.countP_mono_left (fun _ _ h => (Bool.and_eq_true_iff.mp h).2)
    exact Nat.le_trans hsub
      (winningJoint_seedPrf_query_fiber l depth b A r sk pubWord ds hlen hnz)

/-- Bound for the future-fresh-draw branch of `winningJointStopWorld`:
    summed over all `q` tape coordinates, at most `q * (4 * b.hash * 2^128)`. -/
theorem winningJointFutureDraw_bound
    (l : Layout) (b : Budget) (A : Adversary n) (q : Nat) :
    (jointWorlds n q).countP (fun w =>
      (List.range q).any (fun idx => winningJointFutureDraw l b A idx w)) *
      domain.length ≤ total n q * (q * (4 * b.hash * 2^128)) := by
  apply countP_jointWorlds_of_draws_bound n q (q * (4 * b.hash * 2^128))
  intro e r
  have hsplit := countP_any_indexed (draws domain q) (List.range q)
    (fun idx ds => winningJointFutureDraw l b A idx (e, r, ds))
  have hper : ∀ idx ∈ List.range q,
      (draws domain q).countP (fun ds => winningJointFutureDraw l b A idx (e, r, ds)) *
        domain.length ≤ domain.length^q * (4 * b.hash * 2^128) := by
    intro idx hidx
    have hiq : idx < q := List.mem_range.mp hidx
    cases q with
    | zero => omega
    | succ k =>
        have hik : idx < k + 1 := hiq
        have hfiber : ∀ rest ∈ draws domain k,
            domain.countP (fun d =>
              winningJointFutureDraw l b A idx (e, r, insertAt idx d rest)) ≤
              4 * b.hash * 2^128 := by
          intro rest hrest
          have hrestLen : rest.length = k := draws_mem_len hrest
          let zeroDig : Digest := ⟨List.replicate 32 0, by simp⟩
          let base := insertAt idx zeroDig rest
          have hbaseLen : base.length = k + 1 := by
            rw [insertAt_length, hrestLen]
          have hwithin : idx < base.length := by omega
          by_cases hcostBase : ∀ pref : DrawPrefix,
              beforeFreshDraw (game l b A e r) ⟨[], base⟩ idx = some pref →
              ((ordinaryInputs pref.trace).eraseDups.map fun a => Cost.blocks a.length).sum ≤ b.hash
          · have hsub : domain.countP (fun d =>
                winningJointFutureDraw l b A idx (e, r, insertAt idx d rest)) ≤
                domain.countP (fun d =>
                  (beforeFreshDraw (game l b A e r) ⟨[], base.set idx d⟩ idx).any
                    (fun pref => decide (truncate16 d ∈ traceStopChunks pref.trace))) := by
              apply List.countP_mono_left
              intro d _ hfut
              rcases Bool.and_eq_true_iff.mp hfut with ⟨_, hmatch⟩
              have hinsEq : base.set idx d = insertAt idx d rest :=
                insertAt_set idx zeroDig d rest (by omega)
              have hget : (insertAt idx d rest)[idx]? = some d :=
                insertAt_getElem? idx d rest (by omega)
              rw [hget] at hmatch
              rw [hinsEq]
              cases hbfd : beforeFreshDraw (game l b A e r) ⟨[], insertAt idx d rest⟩ idx with
              | none => simp [hbfd] at hmatch
              | some pref =>
                  simp only [hbfd, Option.any_some, decide_eq_true_eq] at hmatch ⊢
                  exact hmatch.2
            exact Nat.le_trans hsub
              (beforeFreshDraw_stopChunks_fiber_le_blocks (game l b A e r) base idx b.hash hwithin hcostBase)
          · have hzero : domain.countP (fun d =>
                winningJointFutureDraw l b A idx (e, r, insertAt idx d rest)) = 0 := by
              apply List.countP_eq_zero.mpr
              intro d _ hfut
              rcases Bool.and_eq_true_iff.mp hfut with ⟨_, hmatch⟩
              have hinsEq : base.set idx d = insertAt idx d rest :=
                insertAt_set idx zeroDig d rest (by omega)
              have hget : (insertAt idx d rest)[idx]? = some d :=
                insertAt_getElem? idx d rest (by omega)
              rw [hget] at hmatch
              rw [← hinsEq, ← beforeFreshDraw_set (game l b A e r) [] base idx d hwithin] at hmatch
              apply hcostBase
              intro pref hbfd
              rw [hbfd] at hmatch
              simp only [Option.any_some, decide_eq_true_eq] at hmatch
              exact hmatch.1
            rw [hzero]
            exact Nat.zero_le _
        have hdraws := draws_countP_of_fiber_bound domain (k + 1) idx (4 * b.hash * 2^128) hik
          (fun ds => winningJointFutureDraw l b A idx (e, r, ds)) hfiber
        have hpow : domain.length^(k + 1) = domain.length^k * domain.length :=
          Nat.pow_succ domain.length k
        calc
          (draws domain (k + 1)).countP (fun ds => winningJointFutureDraw l b A idx (e, r, ds)) *
              domain.length
            ≤ (domain.length^k * (4 * b.hash * 2^128)) * domain.length :=
              Nat.mul_le_mul_right domain.length hdraws
          _ = (domain.length^k * domain.length) * (4 * b.hash * 2^128) := by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ = domain.length^(k + 1) * (4 * b.hash * 2^128) := by rw [← hpow]
  have hsum : ∀ (idxs : List Nat) (M : Nat), (∀ idx ∈ idxs,
      (draws domain q).countP (fun ds => winningJointFutureDraw l b A idx (e, r, ds)) *
        domain.length ≤ M) →
      (idxs.map fun idx => (draws domain q).countP (fun ds =>
        winningJointFutureDraw l b A idx (e, r, ds))).sum * domain.length ≤
        idxs.length * M := by
    intro idxs M hM
    induction idxs with
    | nil => simp
    | cons i rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul]
        have h1 := hM i List.mem_cons_self
        have h2 := ih (fun j hj => hM j (List.mem_cons_of_mem _ hj))
        omega
  have hbound := hsum (List.range q) (domain.length^q * (4 * b.hash * 2^128)) hper
  rw [List.length_range] at hbound
  have hfinal := Nat.le_trans (Nat.mul_le_mul_right domain.length hsplit) hbound
  simpa only [Nat.mul_assoc, Nat.mul_left_comm] using hfinal

/-- Decidable wrapper for the prior-private-draw branch on coordinate `idx`. -/
noncomputable def priorPrivateDrawBool (l : Layout) (b : Budget) (A : Adversary n)
    (idx : Nat) (w : Trial n) : Bool :=
  @decide (PriorPrivateDrawHit l b A idx w) (Classical.propDecidable _)

/-- Combining all four already-discharged branches (zero public seed, `skSeed`
    guessing, `skPrf` guessing, and future fresh draws), `winningJointStopWorld`
    is bounded by `(1 + 2*b.hash + q*(4*b.hash)) * 2^128 + P` whenever the
    prior-private-draw branch has allowance `P`. -/
theorem winningJointStopWorld_bound_of_prior
    (l : Layout) (depth : l.depth = 8) (b : Budget) (A : Adversary n) (q P : Nat)
    (hq : Work.bxKeygenDraws ≤ q)
    (priorBound :
      (jointWorlds n q).countP (fun w =>
        nonzeroPubSeed w.1 &&
          (List.range q).any (fun idx => priorPrivateDrawBool l b A idx w)) *
        domain.length ≤ total n q * P) :
    (jointWorlds n q).countP (winningJointStopWorld l b A) * domain.length ≤
      total n q * ((1 + 2 * b.hash + q * (4 * b.hash)) * 2^128 + P) := by
  let pZero : Trial n → Bool := fun w => !(nonzeroPubSeed w.1)
  let pSk : Trial n → Bool := fun w => nonzeroPubSeed w.1 && winningJointSeedSk l b A w
  let pPrf : Trial n → Bool := fun w => nonzeroPubSeed w.1 && winningJointSeedPrf l b A w
  let pFut : Trial n → Bool := fun w =>
    (List.range q).any (fun idx => winningJointFutureDraw l b A idx w)
  let pPri : Trial n → Bool := fun w =>
    nonzeroPubSeed w.1 && (List.range q).any (fun idx => priorPrivateDrawBool l b A idx w)
  have hcover : (jointWorlds n q).countP (winningJointStopWorld l b A) ≤
      (jointWorlds n q).countP pZero + (jointWorlds n q).countP pSk +
      (jointWorlds n q).countP pPrf + (jointWorlds n q).countP pFut +
      (jointWorlds n q).countP pPri := by
    have hstep : ∀ (xs : List (Trial n)),
        (∀ w ∈ xs, w.2.2.length = q) →
        xs.countP (winningJointStopWorld l b A) ≤
          xs.countP pZero + xs.countP pSk + xs.countP pPrf +
          xs.countP pFut + xs.countP pPri := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons w rest ih =>
          intro hlen
          have hih := ih (fun u hu => hlen u (List.mem_cons_of_mem _ hu))
          have hwlen : w.2.2.length = q := hlen w List.mem_cons_self
          simp only [List.countP_cons]
          cases hev : winningJointStopWorld l b A w with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
          | true =>
              simp only [↓reduceIte]
              cases hnz : nonzeroPubSeed w.1 with
              | false =>
                  have hpz : pZero w = true := by simp [pZero, hnz]
                  simp only [hpz, ↓reduceIte]; omega
              | true =>
                  rcases winningJointStopWorld_classified (by omega : l.depth < 255) hev with hsk | hprf | ⟨idx, hlt, hfut⟩ | ⟨idx, hlt, hpri⟩
                  · have h1 : pSk w = true := by simp [pSk, hnz, hsk]
                    simp only [h1, ↓reduceIte]; omega
                  · have h2 : pPrf w = true := by simp [pPrf, hnz, hprf]
                    simp only [h2, ↓reduceIte]; omega
                  · have h3 : pFut w = true := by
                      simp only [pFut, List.any_eq_true, List.mem_range]
                      exact ⟨idx, hwlen ▸ hlt, hfut⟩
                    simp only [h3, ↓reduceIte]; omega
                  · have h4 : pPri w = true := by
                      simp only [pPri, hnz, Bool.true_and, List.any_eq_true, List.mem_range]
                      exact ⟨idx, hwlen ▸ hlt, by
                        simp only [priorPrivateDrawBool, decide_eq_true_eq]; exact hpri⟩
                    simp only [h4, ↓reduceIte]; omega
    apply hstep (jointWorlds n q)
    intro w hw
    simp only [jointWorlds, experiments, List.mem_map, List.mem_flatMap] at hw
    rcases hw with ⟨⟨⟨_, _⟩, ds⟩, ⟨_, _, ds', hds, hpair⟩, rfl⟩
    cases hpair
    exact draws_mem_len hds
  have hZero : (jointWorlds n q).countP pZero * domain.length ≤ total n q * 2^128 := by
    apply event_residual_of_zero_seed l n q pZero
    intro w _ hpz
    have hfalse : nonzeroPubSeed w.1 = false := by simpa [pZero] using hpz
    have hseed : (seedNode (splitSeed w.1).2.2).val = List.replicate 16 0 := by
      simp only [nonzeroPubSeed, decide_eq_false_iff_not, Classical.not_not] at hfalse
      exact hfalse
    have hpk := joined_public_seed (splitSeed w.1) l
    rw [join_split_seed] at hpk
    rw [hpk]
    exact hseed
  have hSk := winningJointSeedSk_bound l depth b A q hq
  have hPrf := winningJointSeedPrf_bound l depth b A q hq
  have hFut := winningJointFutureDraw_bound l b A q
  have hmul := Nat.mul_le_mul_right domain.length hcover
  simp only [Nat.add_mul] at hmul
  have hsum := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hZero hSk) hPrf) hFut) priorBound
  have hcomb := Nat.le_trans hmul hsum
  have harith : total n q * 2^128 + total n q * (b.hash * 2^128) +
      total n q * (b.hash * 2^128) + total n q * (q * (4 * b.hash * 2^128)) +
      total n q * P =
      total n q * ((1 + 2 * b.hash + q * (4 * b.hash)) * 2^128 + P) := by
    simp only [← Nat.mul_add]
    congr 1
    have h1 : 2^128 + b.hash * 2^128 + b.hash * 2^128 + q * (4 * b.hash * 2^128) =
        (1 + 2 * b.hash + q * (4 * b.hash)) * 2^128 := by
      have hq4 : q * (4 * b.hash * 2^128) = (q * (4 * b.hash)) * 2^128 := (Nat.mul_assoc ..).symm
      rw [hq4]
      simp only [Nat.add_mul, Nat.one_mul]
      have h2 : 2 * b.hash * 2^128 = b.hash * 2^128 + b.hash * 2^128 := by
        rw [Nat.two_mul, Nat.add_mul]
      rw [h2]
      omega
    omega
  rwa [harith] at hcomb

/-- Reduction of `winningJointStopWorld` to per-coordinate prefix comparability
    on `PriorPrivateDrawHit`: once `sampledJointQueries` is prefix-comparable
    on pairs `(d₁, d₂)` both hitting `PriorPrivateDrawHit` at coordinate `idx`,
    `winningJointStopWorld` has explicit bound `(1 + 2*b.hash + 2*q*(4*b.hash)) * 2^128`. -/
theorem winningJointStopWorld_bound_of_prior_prefix
    (l : Layout) (depth : l.depth = 8) (b : Budget) (A : Adversary n) (q : Nat)
    (hq : Work.bxKeygenDraws ≤ q)
    (priorPrefix : ∀ (e : Fin (2^384)) (r : Fin n) (idx : Nat),
      idx < q → nonzeroPubSeed e = true →
      ∀ rest : List Digest, rest.length = q - 1 →
        ∀ d₁ d₂ : Digest,
          PriorPrivateDrawHit l b A idx (e, r, insertAt idx d₁ rest) →
          PriorPrivateDrawHit l b A idx (e, r, insertAt idx d₂ rest) →
          sampledJointQueries l b A e r (insertAt idx d₁ rest) <+:
            sampledJointQueries l b A e r (insertAt idx d₂ rest) ∨
          sampledJointQueries l b A e r (insertAt idx d₂ rest) <+:
            sampledJointQueries l b A e r (insertAt idx d₁ rest)) :
    (jointWorlds n q).countP (winningJointStopWorld l b A) * domain.length ≤
      total n q * ((1 + 2 * b.hash + 2 * q * (4 * b.hash)) * 2^128) := by
  have hprior : (jointWorlds n q).countP (fun w =>
      nonzeroPubSeed w.1 &&
        (List.range q).any (fun idx => priorPrivateDrawBool l b A idx w)) *
      domain.length ≤ total n q * (q * (4 * b.hash * 2^128)) := by
    apply countP_jointWorlds_of_draws_bound n q (q * (4 * b.hash * 2^128))
    intro e r
    by_cases hnz : nonzeroPubSeed e = true
    · simp only [hnz, Bool.true_and]
      let W : List Digest → Bool := fun ds => winningJointStopWorld l b A (e, r, ds)
      let qs : Nat → List Digest → List Bytes := fun idx ds =>
        if priorPrivateDrawBool l b A idx (e, r, ds) then
          sampledJointQueries l b A e r ds
        else []
      have hmono : (draws domain q).countP (fun ds =>
            (List.range q).any (fun idx => priorPrivateDrawBool l b A idx (e, r, ds))) ≤
          (draws domain q).countP (fun ds =>
            (List.range q).any (fun idx =>
              match ds[idx]? with
              | some d => W ds && decide (truncate16 d ∈ alignedStopChunks (qs idx ds))
              | none => false)) := by
        apply List.countP_mono_left
        intro ds hds hany
        rw [List.any_eq_true] at hany ⊢
        obtain ⟨idx, hidx, hpriB⟩ := hany
        have hpri : PriorPrivateDrawHit l b A idx (e, r, ds) := by
          simpa only [priorPrivateDrawBool, decide_eq_true_eq] using hpriB
        obtain ⟨hwin, _, _, _, _, _, _, pubEntry, _, _, within, _, _, _, _,
          _, _, _, hmemQ, _, _, _, _, _, _, _, hchunk⟩ := hpri
        refine ⟨idx, hidx, ?_⟩
        rw [List.getElem?_eq_getElem within]
        simp only [W, qs, hwin, hpriB, ↓reduceIte, Bool.true_and, decide_eq_true_eq]
        exact List.mem_flatMap.mpr ⟨pubEntry.input, List.mem_eraseDups.mpr hmemQ, hchunk.1⟩
      have hslot := draws_stopChunk_slot_bound q b.hash W qs
        (fun idx hidx rest hlen d₁ d₂ => by
          by_cases h1 : priorPrivateDrawBool l b A idx (e, r, insertAt idx d₁ rest) = true
          · by_cases h2 : priorPrivateDrawBool l b A idx (e, r, insertAt idx d₂ rest) = true
            · simp only [qs, h1, h2, ↓reduceIte]
              exact priorPrefix e r idx hidx hnz rest hlen d₁ d₂
                (by simpa only [priorPrivateDrawBool, decide_eq_true_eq] using h1)
                (by simpa only [priorPrivateDrawBool, decide_eq_true_eq] using h2)
            · simp only [qs, h2, Bool.false_eq_true, ↓reduceIte]
              exact Or.inr (List.nil_prefix)
          · simp only [qs, h1, Bool.false_eq_true, ↓reduceIte]
            exact Or.inl (List.nil_prefix))
        (fun idx _ ds _ hwin => by
          by_cases h1 : priorPrivateDrawBool l b A idx (e, r, ds) = true
          · simp only [qs, h1, ↓reduceIte]
            exact sampledJointQueries_winning_joint_stop_chunks_budget hwin
          · simp [qs, h1, alignedStopChunks])
      exact Nat.le_trans (Nat.mul_le_mul_right domain.length hmono) hslot
    · have hfalse : nonzeroPubSeed e = false := Bool.eq_false_iff.mpr hnz
      simp only [hfalse, Bool.false_and]
      simp
  have hmain := winningJointStopWorld_bound_of_prior l depth b A q (q * (4 * b.hash * 2^128)) hq hprior
  have harith : (1 + 2 * b.hash + q * (4 * b.hash)) * 2^128 + q * (4 * b.hash * 2^128) =
      (1 + 2 * b.hash + 2 * q * (4 * b.hash)) * 2^128 := by
    have hq4 : q * (4 * b.hash * 2^128) = (q * (4 * b.hash)) * 2^128 := (Nat.mul_assoc ..).symm
    rw [hq4, ← Nat.add_mul]
    congr 1
    have h2 : 2 * q * (4 * b.hash) = q * (4 * b.hash) + q * (4 * b.hash) := by
      rw [Nat.two_mul, Nat.add_mul]
    omega
  rwa [harith] at hmain

end Shrincs.Security.ROM.FirstHidden
