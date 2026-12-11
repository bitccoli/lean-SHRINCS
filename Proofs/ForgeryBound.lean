import Proofs.GameBudget

namespace Shrincs.Security

private theorem count_union (xs : List α) (win : α → Bool) (bad : Risk → α → Bool)
    (covers : ∀ x, win x → ∃ i, bad i x = true) :
    xs.countP win ≤ xs.countP (bad .target) + xs.countP (bad .collision) +
      xs.countP (bad .chains) + xs.countP (bad .statefulDigest) + xs.countP (bad .forestCoverage) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hw : win x with
    | false => simp; omega
    | true =>
      obtain ⟨i,hi⟩ := covers x hw
      cases i <;> simp [hi] <;> omega

noncomputable def hashCount (l : Layout) (b : Budget) (A : Adversary coins) (i : Risk) :=
  countRuns l b A (hashEvent b i)

/-- Unconditional finite reduction. All five games use the very same signing transcript. -/
theorem mixed_reduction (l : Layout) (b : Budget) (A : Adversary coins) :
    winsCount l b A ≤ hashCount l b A .target + hashCount l b A .collision +
      hashCount l b A .chains + hashCount l b A .statefulDigest + hashCount l b A .forestCoverage := by
  unfold winsCount hashCount countRuns
  refine count_union (tapes coins) (fun (e,r) => trial l b A (fun k => wins b k.publicKey) e r)
    (fun i (e,r) => trial l b A (hashEvent b i) e r) ?_
  intro ⟨e,r⟩ won
  unfold trial at won ⊢
  cases runEq : play l b A e r with
  | none => simp [runEq] at won
  | some pair =>
    obtain ⟨t,x⟩ := pair
    simp only [runEq] at won ⊢
    obtain ⟨o,opened,i,bad⟩ := extract_witness won
    have budget := (wins_iff.mp won).1
    exact ⟨i,by simp [hashEvent,budget,opened,bad]⟩

/-- For positive private tape count, dividing by samples*scale gives the SUF-CMA probability bound. -/
theorem mixed_forgery_bound (l : Layout) (b : Budget) (A : Adversary coins)
    (H : HashBounds) (assumeHash : HashAssumptions l b A H) :
    winsCount l b A * H.scale ≤ samples coins * totalLoss H b := by
  have h := Nat.mul_le_mul_right H.scale (mixed_reduction l b A)
  simp only [Nat.add_mul,hashCount] at h
  unfold totalLoss
  simp only [Nat.mul_add]
  exact Nat.le_trans h (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (assumeHash .target) (assumeHash .collision)) (assumeHash .chains))
    (assumeHash .statefulDigest)) (assumeHash .forestCoverage))

/-- Signing quotas constrain the signing oracle. The final candidate may use either code path. -/
theorem stateful_only_bound (l : Layout) (qSF qH : Nat) (A : Adversary coins)
    (H : HashBounds) (h : HashAssumptions l ⟨qSF,0,qH⟩ A H) :
    winsCount l ⟨qSF,0,qH⟩ A * H.scale ≤ samples coins * totalLoss H ⟨qSF,0,qH⟩ :=
  mixed_forgery_bound _ _ _ _ h

theorem stateless_only_bound (l : Layout) (qSL qH : Nat) (A : Adversary coins)
    (H : HashBounds) (h : HashAssumptions l ⟨0,qSL,qH⟩ A H) :
    winsCount l ⟨0,qSL,qH⟩ A * H.scale ≤ samples coins * totalLoss H ⟨0,qSL,qH⟩ :=
  mixed_forgery_bound _ _ _ _ h

end Shrincs.Security
