import Proofs.LeafSelection

namespace Shrincs.Fxmss

variable [HashSemantics]

omit [HashSemantics] in
private theorem child_index (i n : Nat) :
    (i / 2^(n+1)) * 2 + (i.testBit n).toNat = i / 2^n := by
  have h : i / 2^(n+1) = (i / 2^n) / 2 := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  rw [h, Nat.testBit_eq_decide_div_mod_eq]
  by_cases bit : i / 2^n % 2 = 1 <;> simp [bit] <;> omega

/-- Along the route to the target, the current index is the prefix of the
    target index remaining after removing the lower bits. -/
private theorem opening_exists (l : Layout) (leaf : Location → Node) (seed : Node) (t : Location)
    (td : t.depth ≤ l.depth)
    (ux : l.shape = .ux → t.index ≤ 1)
    (early : t.depth < l.depth → l.shape = .ux ∧ t.index = 1)
    (p : Location) (fuel : Nat) (hp : p.depth ≤ t.depth) (hf : p.depth + fuel = l.depth)
    (prefixEq : p.index = t.index / 2^(t.depth - p.depth)) :
    ∃ path, opening l.shape leaf seed t p fuel = some path := by
  induction fuel generalizing p with
  | zero =>
    have he : p.depth = t.depth := by omega
    have eq : p = t := by cases p; cases t; simp_all
    exact ⟨[], by simp [opening, eq]⟩
  | succ fuel ih =>
    by_cases he : p.depth = t.depth
    · have eq : p = t := by cases p; cases t; simp_all
      obtain ⟨hs, hi⟩ := early (by omega)
      exact ⟨[], by simp [opening, eq, hs, hi]⟩
    · let n := t.depth - (p.depth + 1)
      have gap : t.depth - p.depth = n + 1 := by dsimp [n]; omega
      have internal : ¬(l.shape = .ux ∧ p.index = 1) := by
        intro ⟨hs, hi⟩
        have ti := ux hs
        have lt : t.index < 2^(n+1) := by have := Nat.one_lt_two_pow (Nat.succ_ne_zero n); omega
        rw [gap, Nat.div_eq_of_lt lt] at prefixEq
        omega
      let right := t.index.testBit n
      let next := child p right.toNat
      have hc : next.index = t.index / 2^(t.depth-next.depth) := by
        change p.index * 2 + (t.index.testBit n).toNat = t.index / 2^n
        rw [prefixEq, gap, child_index]
      obtain ⟨below, route⟩ := ih next (by dsimp [next, child]; omega)
        (by dsimp [next, child]; omega) hc
      unfold opening
      simp only [internal, ↓reduceIte]
      change ∃ _, (opening l.shape leaf seed t next fuel).map _ = _
      rw [route]
      exact ⟨_, rfl⟩

theorem selected_opening_exists (l : Layout) (leaf : Location → Node) (seed : Node)
    {q : Nat} {t : Location} (sel : l.select q = some t) :
    ∃ path, opening l.shape leaf seed t root l.depth = some path := by
  have bounds := l.select_bounds sel
  have shapeFacts : t.depth ≤ l.depth ∧ (l.shape = .ux → t.index ≤ 1) ∧
      (t.depth < l.depth → l.shape = .ux ∧ t.index = 1) := by
    unfold Layout.select at sel
    split at sel <;> try contradiction
    rename_i usable
    cases hs : l.shape <;> simp [Layout.capacity, hs] at usable <;> simp only [hs] at sel
    · split at sel <;> cases sel <;> simp <;> omega
    · cases sel; simp
  apply opening_exists _ _ _ _ shapeFacts.1 shapeFacts.2.1 shapeFacts.2.2
  · exact Nat.zero_le _
  · simp [root]
  · simpa [root] using (Nat.div_eq_of_lt bounds.2.2.1).symm

end Shrincs.Fxmss
