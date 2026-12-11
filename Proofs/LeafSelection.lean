import Scheme.Fxmss

namespace Shrincs

theorem Layout.depth_le (l : Layout) : l.depth ≤ 255 := by
  have := l.bounded
  split at this <;> omega

theorem Layout.select_bounds {l : Layout} {q : Nat} {p : Location} (h : l.select q = some p) :
    0 < p.depth ∧ p.depth ≤ 255 ∧ p.index < 2^p.depth ∧ p.index < 2^64 := by
  unfold Layout.select at h
  split at h <;> try contradiction
  rename_i usable
  have bound := l.depth_le
  cases hs : l.shape <;> simp [Layout.capacity, hs] at usable <;> simp only [hs] at h
  · split at h <;> cases h <;> dsimp only
    · exact ⟨l.positive, bound, Nat.two_pow_pos _, by decide⟩
    · exact ⟨by omega, by omega, by simp [Nat.pow_succ]; have := Nat.two_pow_pos q; omega, by decide⟩
  · cases h
    have bd := l.bounded
    simp [hs] at bd
    exact ⟨l.positive, bound, usable, Nat.lt_of_lt_of_le usable (Nat.pow_le_pow_right (by decide) bd)⟩

theorem Layout.selected_location {l : Layout} {q : Nat} {p : Location} (h : l.select q = some p) :
    p.position.location = p := by
  obtain ⟨_, hd, _, hi⟩ := l.select_bounds h
  cases p
  simp_all [Location.position, Position.location, Nat.mod_eq_of_lt]
  omega

theorem Layout.select_injective {l : Layout} {q r : Nat} {p : Location}
    (a : l.select q = some p) (b : l.select r = some p) : q = r := by
  unfold Layout.select at a b
  split at a <;> try contradiction
  split at b <;> try contradiction
  cases hs : l.shape <;> simp only [hs] at a b
  · split at a <;> split at b <;> simp only [Option.some.injEq] at a b <;> subst p <;> simp_all
  · simp only [Option.some.injEq] at a b; subst p; simp_all

theorem Layout.selected_position_unique {l : Layout} {q r : Nat} {p t : Location}
    (a : l.select q = some p) (b : l.select r = some t) (same : p.position = t.position) : q = r := by
  have eq := congrArg Position.location same
  rw [l.selected_location a, l.selected_location b] at eq
  exact l.select_injective (eq ▸ a) b

end Shrincs
