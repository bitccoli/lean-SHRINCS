import Proofs.StoppedCoupling
import Proofs.KeyEntropy

namespace Shrincs.Security.ROM.FirstHidden
open Shared Grinding DigestSpace
set_option exponentiation.threshold 512

/-- Insert `x` at index `i` in `xs` (clamped at the end if `i ≥ xs.length`). -/
def insertAt (i : Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => match i with
    | 0 => x :: y :: ys
    | k + 1 => y :: insertAt k x ys

theorem insertAt_length (i : Nat) (x : α) (xs : List α) :
    (insertAt i x xs).length = xs.length + 1 := by
  induction xs generalizing i with
  | nil => simp [insertAt]
  | cons y ys ih =>
      cases i with
      | zero => simp [insertAt]
      | succ k => simp [insertAt,ih]

theorem insertAt_set (i : Nat) (x y : α) (xs : List α) (hi : i ≤ xs.length) :
    (insertAt i x xs).set i y = insertAt i y xs := by
  induction xs generalizing i with
  | nil =>
      have : i = 0 := by simp at hi; omega
      subst this; rfl
  | cons z zs ih =>
      cases i with
      | zero => rfl
      | succ k =>
          simp only [List.length_cons] at hi
          simp [insertAt,ih k (by omega)]

private theorem sum_flatMap {α : Type u} (xs : List α) (f : α → List Nat) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.sum_append,ih]

private theorem swap_countP {α : Type u} {β : Type v} (xs : List α) (ys : List β) (f : α → β → Bool) :
    (xs.map fun x => ys.countP fun y => f x y).sum =
    (ys.map fun y => xs.countP fun x => f x y).sum := by
  induction xs with
  | nil =>
      have hzero : (ys.map fun _ => (0 : Nat)).sum = 0 := by
        induction ys with | nil => rfl | cons _ _ ihy => simpa using ihy
      simpa using hzero.symm
  | cons x xs ihx =>
      simp only [List.map_cons,List.sum_cons,ihx]
      clear ihx
      induction ys with
      | nil => simp
      | cons y ys ihy =>
          simp only [List.countP_cons,List.map_cons,List.sum_cons] at ihy ⊢
          cases h : f x y <;> simp at ihy ⊢ <;> omega

/-- Counting a predicate over `draws D (q + 1)` splits cleanly along any
    coordinate `i ≤ q` into a sum over the remaining `q` coordinates of
    the fiber count over `D`. -/
theorem draws_countP_split (D : List α) (q i : Nat) (hi : i ≤ q)
    (P : List α → Bool) :
    (draws D (q + 1)).countP P =
      ((draws D q).map fun rest => D.countP fun d => P (insertAt i d rest)).sum := by
  induction q generalizing i P with
  | zero =>
      have : i = 0 := by omega
      subst this
      simp only [draws,insertAt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Nat.add_zero,List.countP_flatMap]
      induction D with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
          cases h : P [x] <;> simp [h] <;> omega
  | succ q ih =>
      cases i with
      | zero =>
          have hnil (x : α) (ys : List α) : insertAt 0 x ys = x :: ys := by
            cases ys <;> rfl
          have step : (draws D (q + 2)).countP P =
              (D.map fun d => (draws D (q + 1)).countP fun rest => P (d :: rest)).sum := by
            change (D.flatMap fun d => (draws D (q + 1)).map (d :: ·)).countP P = _
            simp only [List.countP_flatMap,List.countP_map,Function.comp_def]
          rw [step,swap_countP]
          congr 1
          apply List.map_congr_left
          intro rest _
          simp only [hnil]
      | succ k =>
          have stepL : (draws D (q + 2)).countP P =
              (D.map fun x => (draws D (q + 1)).countP fun rest => P (x :: rest)).sum := by
            change (D.flatMap fun x => (draws D (q + 1)).map (x :: ·)).countP P = _
            simp only [List.countP_flatMap,List.countP_map,Function.comp_def]
          have stepR : ((draws D (q + 1)).map fun rest => D.countP fun d => P (insertAt (k + 1) d rest)).sum =
              (D.map fun x => ((draws D q).map fun xs => D.countP fun d => P (insertAt (k + 1) d (x :: xs))).sum).sum := by
            change ((D.flatMap fun x => (draws D q).map (x :: ·)).map _).sum = _
            rw [List.map_flatMap,sum_flatMap]
            congr 1
            apply List.map_congr_left
            intro x _
            simp only [List.map_map,Function.comp_def]
          rw [stepL,stepR]
          congr 1
          apply List.map_congr_left
          intro x _
          simpa [insertAt] using ih k (by omega) (fun rest => P (x :: rest))

/-- Applying a per-fiber upper bound `B` across coordinate `i < q` yields an
    upper bound `D.length^(q - 1) * B` over all `draws D q`. -/
theorem draws_countP_of_fiber_bound (D : List α) (q i B : Nat) (hi : i < q)
    (P : List α → Bool)
    (fiberBound : ∀ rest ∈ draws D (q - 1),
      D.countP (fun d => P (insertAt i d rest)) ≤ B) :
    (draws D q).countP P ≤ D.length ^ (q - 1) * B := by
  cases q with
  | zero => omega
  | succ q =>
      simp only [Nat.add_sub_cancel] at fiberBound ⊢
      rw [draws_countP_split D q i (by omega) P]
      have hsum : ∀ xs : List (List α),
          (∀ rest ∈ xs, D.countP (fun d => P (insertAt i d rest)) ≤ B) →
          (xs.map fun rest => D.countP fun d => P (insertAt i d rest)).sum ≤ xs.length * B := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons r rs ih =>
            simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
            have h1 := hxs r List.mem_cons_self
            have h2 := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
            omega
      have hlen : (draws D q).length = D.length ^ q := draws_length D q
      rw [← hlen]
      exact hsum (draws D q) fiberBound

/-- Union bound over a finite list of indexed events on any finite sample space. -/
theorem countP_any_indexed {α : Type} (xs : List α) (idxs : List Nat)
    (P : Nat → α → Bool) :
    xs.countP (fun x => idxs.any (fun i => P i x)) ≤
      (idxs.map fun i => xs.countP (P i)).sum := by
  induction idxs with
  | nil => simp
  | cons i is ih =>
      have union (zs : List α) (f g : α → Bool) :
          zs.countP (fun z => f z || g z) ≤ zs.countP f + zs.countP g := by
        induction zs with
        | nil => simp
        | cons z zs ihz =>
            cases hf : f z <;> cases hg : g z <;> simp [hf,hg] <;> omega
      simp only [List.any_cons,List.map_cons,List.sum_cons]
      exact Nat.le_trans (union xs _ _) (Nat.add_le_add_left ih _)

/-- Combining `canonical_fiber_bound` with `draws_countP_of_fiber_bound` over
    `DigestSpace.domain`: if for every fixed `rest ∈ draws domain (q - 1)` the
    fiber at coordinate `i < q` satisfies the canonical-run hypotheses with
    query cap `L` and per-query fiber size `2^128`, then the hit count over all
    `draws domain q` is at most `domain.length ^ q * L / 2^128` (stated in
    integer form without division). -/
theorem draws_canonical_slot_bound (q i L : Nat) (hi : i < q)
    (good : List Digest → Bool)
    (qs : List Digest → List Bytes)
    (hit : List Digest → Bool)
    (matchKey : List Digest → Bytes → Bool)
    (lenBound : ∀ rest ∈ draws domain (q - 1), ∀ d ∈ domain,
      good (insertAt i d rest) = true → (qs (insertAt i d rest)).length ≤ L)
    (comparable : ∀ rest ∈ draws domain (q - 1), ∀ d₁ ∈ domain, ∀ d₂ ∈ domain,
      good (insertAt i d₁ rest) = true → good (insertAt i d₂ rest) = true →
      qs (insertAt i d₁ rest) <+: qs (insertAt i d₂ rest) ∨
      qs (insertAt i d₂ rest) <+: qs (insertAt i d₁ rest))
    (hitWitness : ∀ rest ∈ draws domain (q - 1), ∀ d ∈ domain,
      good (insertAt i d rest) = true → hit (insertAt i d rest) = true →
      ∃ q' ∈ qs (insertAt i d rest), matchKey (insertAt i d rest) q' = true)
    (perQuery : ∀ rest ∈ draws domain (q - 1), ∀ q' : Bytes,
      domain.countP (fun d => matchKey (insertAt i d rest) q') ≤ 2^128) :
    (draws domain q).countP (fun ds => good ds && hit ds) * 2^128 ≤
      domain.length ^ q * L := by
  have hfiber : ∀ rest ∈ draws domain (q - 1),
      domain.countP (fun d => good (insertAt i d rest) && hit (insertAt i d rest)) ≤ L * 2^128 := by
    intro rest hrest
    exact canonical_fiber_bound domain
      (fun d => good (insertAt i d rest))
      (fun d => qs (insertAt i d rest))
      (fun d => hit (insertAt i d rest))
      (fun d q' => matchKey (insertAt i d rest) q')
      L (2^128)
      (lenBound rest hrest)
      (comparable rest hrest)
      (hitWitness rest hrest)
      (perQuery rest hrest)
  have h1 := draws_countP_of_fiber_bound domain q i (L * 2^128) hi
    (fun ds => good ds && hit ds) hfiber
  have h2 := Nat.mul_le_mul_right (2^128) h1
  have hpow : domain.length ^ (q - 1) * (2^128 * 2^128) = domain.length ^ q := by
    have hd : (2:Nat)^128 * 2^128 = domain.length := by rw [domain_length]
    rw [hd,← Nat.pow_succ]
    cases q with
    | zero => omega
    | succ q => simp
  calc
    (draws domain q).countP (fun ds => good ds && hit ds) * 2^128
        ≤ domain.length ^ (q - 1) * (L * 2^128) * 2^128 := h2
    _ = domain.length ^ (q - 1) * (2^128 * 2^128) * L := by ac_rfl
    _ = domain.length ^ q * L := by rw [hpow]

end Shrincs.Security.ROM.FirstHidden
