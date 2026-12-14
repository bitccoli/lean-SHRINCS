import Proofs.PriorDrawBudget

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay DigestSpace

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

private theorem prefix_le_eq' {xs ys : List α}
    (hpre : xs <+: ys ∨ ys <+: xs) (hlen : xs.length ≤ ys.length) :
    xs <+: ys := by
  rcases hpre with h | h
  · exact h
  · obtain ⟨t,ht⟩ := h
    have htlen : t.length = 0 := by
      have := congrArg List.length ht
      simp only [List.length_append] at this
      omega
    have htnil : t = [] := List.eq_nil_of_length_eq_zero htlen
    rw [htnil,List.append_nil] at ht
    rw [ht]
    exact List.prefix_refl xs

private theorem exists_max_len' {α : Type} (qs : α → List Bytes)
    (xs : List α) (ne : xs ≠ []) :
    ∃ m ∈ xs, ∀ x ∈ xs, (qs x).length ≤ (qs m).length := by
  induction xs with
  | nil => exact False.elim (ne rfl)
  | cons a xs ih =>
      cases xs with
      | nil => exact ⟨a,List.mem_cons_self,fun x hx => by simp at hx; subst hx; exact Nat.le_refl _⟩
      | cons b rest =>
          obtain ⟨m,hm,hmax⟩ := ih (by simp)
          by_cases hle : (qs m).length ≤ (qs a).length
          · refine ⟨a,List.mem_cons_self,fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Nat.le_refl _
            · exact Nat.le_trans (hmax x hx') hle
          · refine ⟨m,List.mem_cons_of_mem _ hm,fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · exact hmax x hx'

/-- **Canonical stop-chunk fiber bound:**
    If `qs : Digest → List Bytes` is pairwise prefix-comparable among winners,
    and every winning `d ∈ domain` has `(alignedFullStopChunks (qs d)).length ≤ 4 * B`,
    then at most `4 * B * 2^128` digests in `domain` are winning and have
    `truncate16 d ∈ alignedFullStopChunks (qs d)`. -/
theorem canonical_fullStopChunk_fiber_bound
    (qs : Digest → List Bytes) (W : Digest → Bool) (B : Nat)
    (comparable : ∀ d₁ d₂, W d₁ = true → W d₂ = true →
      qs d₁ <+: qs d₂ ∨ qs d₂ <+: qs d₁)
    (cap : ∀ d ∈ domain, W d = true → (alignedFullStopChunks (qs d)).length ≤ 4 * B) :
    domain.countP (fun d => W d && decide (truncate16 d ∈ alignedFullStopChunks (qs d))) ≤
      4 * B * 2^128 := by
  let winners := domain.filter W
  by_cases hnil : winners = []
  · have hzero : domain.countP (fun d =>
        W d && decide (truncate16 d ∈ alignedFullStopChunks (qs d))) = 0 := by
      apply List.countP_eq_zero.mpr
      intro d hd htrue
      have hmem : d ∈ winners := List.mem_filter.mpr ⟨hd,(Bool.and_eq_true_iff.mp htrue).1⟩
      rw [hnil] at hmem
      cases hmem
    rw [hzero]
    exact Nat.zero_le _
  · obtain ⟨m,hm,hmax⟩ := exists_max_len' qs winners hnil
    have hmDom : m ∈ domain := (List.mem_filter.mp hm).1
    have hmWin : W m = true := (List.mem_filter.mp hm).2
    have hmono :
        domain.countP (fun d => W d && decide (truncate16 d ∈ alignedFullStopChunks (qs d))) ≤
        domain.countP (fun d => decide (truncate16 d ∈ alignedFullStopChunks (qs m))) := by
      apply List.countP_mono_left
      intro d hd htrue
      rcases Bool.and_eq_true_iff.mp htrue with ⟨hwd,hmem⟩
      have hdWin : d ∈ winners := List.mem_filter.mpr ⟨hd,hwd⟩
      have hpre : qs d <+: qs m :=
        prefix_le_eq' (comparable d m hwd hmWin) (hmax d hdWin)
      have hchunkPre : alignedFullStopChunks (qs d) <+: alignedFullStopChunks (qs m) :=
        alignedFullStopChunks_prefix hpre
      exact decide_eq_true (hchunkPre.subset (of_decide_eq_true hmem))
    have htarget := Probability.target_count domain truncate16
      (alignedFullStopChunks (qs m)) (2^128) prefix_fiber
    have htarget' :
        domain.countP (fun d => decide (truncate16 d ∈ alignedFullStopChunks (qs m))) ≤
        (alignedFullStopChunks (qs m)).length * 2^128 := by
      calc
        _ = _ := by
          apply List.countP_congr
          intro d _
          by_cases h : truncate16 d ∈ alignedFullStopChunks (qs m) <;> simp [h]
        _ ≤ _ := htarget
    exact Nat.le_trans hmono
      (Nat.le_trans htarget' (Nat.mul_le_mul_right _ (cap m hmDom hmWin)))

/-- **Full-tape stop-chunk slot bound:**
    Summing `canonical_fullStopChunk_fiber_bound` across all `q` tape coordinates
    via `draws_countP_of_fiber_bound` gives `q * (4 * B * 2^128)`. -/
theorem draws_fullStopChunk_slot_bound
    (q B : Nat) (W : List Digest → Bool) (qs : Nat → List Digest → List Bytes)
    (comparable : ∀ idx < q, ∀ rest : List Digest, rest.length = q - 1 → ∀ d₁ d₂,
      W (insertAt idx d₁ rest) = true → W (insertAt idx d₂ rest) = true →
      qs idx (insertAt idx d₁ rest) <+: qs idx (insertAt idx d₂ rest) ∨
      qs idx (insertAt idx d₂ rest) <+: qs idx (insertAt idx d₁ rest))
    (cap : ∀ idx < q, ∀ ds : List Digest, ds.length = q → W ds = true →
      (alignedFullStopChunks (qs idx ds)).length ≤ 4 * B) :
    (Grinding.draws domain q).countP (fun ds =>
      (List.range q).any (fun idx =>
        match ds[idx]? with
        | some d => W ds && decide (truncate16 d ∈ alignedFullStopChunks (qs idx ds))
        | none => false)) * domain.length ≤
    domain.length ^ q * (q * (4 * B * 2^128)) := by
  let P : Nat → List Digest → Bool := fun idx ds =>
    match ds[idx]? with
    | some d => W ds && decide (truncate16 d ∈ alignedFullStopChunks (qs idx ds))
    | none => false
  have hsum := countP_any_indexed (Grinding.draws domain q) (List.range q) P
  have insertAt_len : ∀ (i : Nat) (d : Digest) (rest : List Digest),
      i ≤ rest.length → (insertAt i d rest).length = rest.length + 1 := by
    intro i d rest
    induction i generalizing rest with
    | zero => intro _; cases rest <;> simp [insertAt]
    | succ k ih =>
        intro hk
        cases rest with
        | nil => simp at hk
        | cons x xs =>
            simp only [insertAt,List.length_cons] at hk ⊢
            rw [ih xs (by omega)]
  have insertAt_get : ∀ (i : Nat) (d : Digest) (rest : List Digest),
      i ≤ rest.length → (insertAt i d rest)[i]? = some d := by
    intro i d rest
    induction i generalizing rest with
    | zero => intro _; cases rest <;> simp [insertAt]
    | succ k ih =>
        intro hk
        cases rest with
        | nil => simp at hk
        | cons x xs =>
            simp only [insertAt,List.getElem?_cons_succ]
            exact ih xs (by simp at hk; omega)
  have draws_mem_len : ∀ (n : Nat) (xs : List Digest),
      xs ∈ Grinding.draws domain n → xs.length = n := by
    intro n
    induction n with
    | zero => intro xs hx; simp [Grinding.draws] at hx; subst hx; rfl
    | succ k ih =>
        intro xs hx
        change xs ∈ domain.flatMap (fun d => (Grinding.draws domain k).map (d :: ·)) at hx
        obtain ⟨d,_,hmem⟩ := List.mem_flatMap.mp hx
        obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hmem
        simp [ih ys hys]
  have hcoord : ∀ idx ∈ List.range q,
      (Grinding.draws domain q).countP (P idx) * domain.length ≤
        domain.length ^ q * (4 * B * 2^128) := by
    intro idx hidx
    have hlt : idx < q := List.mem_range.mp hidx
    have hfb := draws_countP_of_fiber_bound domain q idx (4 * B * 2^128) hlt (P idx) (by
      intro rest hrest
      have hlen : rest.length = q - 1 := draws_mem_len (q - 1) rest hrest
      have heq :
          domain.countP (fun d => P idx (insertAt idx d rest)) =
          domain.countP (fun d =>
            W (insertAt idx d rest) &&
              decide (truncate16 d ∈ alignedFullStopChunks (qs idx (insertAt idx d rest)))) := by
        apply List.countP_congr
        intro d _
        have hget : (insertAt idx d rest)[idx]? = some d := insertAt_get idx d rest (by omega)
        simp [P,hget]
      rw [heq]
      exact canonical_fullStopChunk_fiber_bound
        (fun d => qs idx (insertAt idx d rest))
        (fun d => W (insertAt idx d rest))
        B
        (comparable idx hlt rest hlen)
        (fun d _ hwin => cap idx hlt (insertAt idx d rest)
          (by rw [insertAt_len idx d rest (by omega),hlen]; omega) hwin))
    have hpow : domain.length ^ (q - 1) * domain.length = domain.length ^ q := by
      cases q with
      | zero => omega
      | succ k => exact (Nat.pow_succ domain.length k).symm
    calc
      (Grinding.draws domain q).countP (P idx) * domain.length ≤
          (domain.length ^ (q - 1) * (4 * B * 2^128)) * domain.length :=
        Nat.mul_le_mul_right domain.length hfb
      _ = (domain.length ^ (q - 1) * domain.length) * (4 * B * 2^128) := by
        rw [Nat.mul_right_comm]
      _ = domain.length ^ q * (4 * B * 2^128) := by rw [hpow]
  have htot :
      ((List.range q).map fun idx => (Grinding.draws domain q).countP (P idx)).sum *
        domain.length ≤ domain.length ^ q * (q * (4 * B * 2^128)) := by
    have hmul : ∀ (xs : List Nat) (M : Nat),
        (∀ i ∈ xs, (Grinding.draws domain q).countP (P i) * domain.length ≤ M) →
        (xs.map fun i => (Grinding.draws domain q).countP (P i)).sum * domain.length ≤
          xs.length * M := by
      intro xs M hM
      induction xs with
      | nil => simp
      | cons x rest ih =>
          simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.succ_mul]
          have h1 := hM x List.mem_cons_self
          have h2 := ih (fun i hi => hM i (List.mem_cons_of_mem _ hi))
          omega
    have h := hmul (List.range q) (domain.length ^ q * (4 * B * 2^128)) hcoord
    rw [List.length_range] at h
    calc
      _ ≤ q * (domain.length ^ q * (4 * B * 2^128)) := h
      _ = domain.length ^ q * (q * (4 * B * 2^128)) := by
          rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right domain.length hsum) htot

end Shrincs.Security.ROM.FirstHidden
