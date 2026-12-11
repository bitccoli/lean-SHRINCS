import Scheme.WotsC

namespace Shrincs.WotsC

theorem walk_add [Monad m] [LawfulMonad m] (step : Nat → α → m α) (start a b : Nat) (value : α) :
    walk step start value (a + b) =
      (walk step start value a >>= fun mid => walk step (start + a) mid b) := by
  induction a generalizing start value with
  | zero => simp [walk]
  | succ a ih => simp [Nat.succ_add, walk, bind_assoc, ih, Nat.add_assoc]

private theorem complement_sum (ds : List Nat) (h : ∀ d ∈ ds, d ≤ 15) :
    (ds.map remaining).sum + ds.sum = 15 * ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun n hn => h n (by simp [hn]))
    simp [remaining, Nat.mul_add] at *
    omega

private theorem digit_facts {word : Node} {ds : List Nat} (h : wotsDigits word = some ds) :
    ds.length = 32 ∧ ds.sum = 240 ∧ ∀ d ∈ ds, d ≤ 15 := by
  unfold wotsDigits at h
  dsimp only at h
  split at h <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst ds
  refine ⟨?_, by rfl, ?_⟩
  · simp [List.length_flatMap, List.map_const', word.property]
  · intro d hd
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hd
    have hbyte : b.toNat < 256 := b.toNat_lt
    simp at hb
    omega

/-- Total remaining chain steps after a successful nibble/constant-sum check. -/
theorem verification_chain_steps {word : Node} {ds : List Nat} (h : wotsDigits word = some ds) :
    (ds.map remaining).sum = 240 := by
  obtain ⟨hl, hs, hb⟩ := digit_facts h
  have hc := complement_sum ds hb
  omega

private theorem ordered_sums {xs ys : List Nat} (hl : xs.length = ys.length)
    (hle : ∀ pair ∈ xs.zip ys, pair.1 ≤ pair.2) :
    xs.sum ≤ ys.sum ∧ (xs.sum = ys.sum → xs = ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hxy := hle (x, y) (by simp)
      obtain ⟨ht, he⟩ := ih (by simpa using hl) (fun pair hm => hle pair (by simp [hm]))
      simp only [List.sum_cons, List.cons.injEq]
      exact ⟨Nat.add_le_add hxy ht, fun h => ⟨by omega, he (by omega)⟩⟩

/-- Two accepted words ordered at every chain index have the same digit vector. -/
theorem encoding_antichain {u v : Node} {xs ys : List Nat}
    (hx : wotsDigits u = some xs) (hy : wotsDigits v = some ys)
    (hle : ∀ pair ∈ xs.zip ys, pair.1 ≤ pair.2) : xs = ys := by
  obtain ⟨lx, sx, _⟩ := digit_facts hx
  obtain ⟨ly, sy, _⟩ := digit_facts hy
  exact (ordered_sums (lx.trans ly.symm) hle).2 (sx.trans sy.symm)

/-- Charge exactly one unit each time the supplied chain function is invoked. -/
def countStep (step : Nat → Nat → Node → Node) (c s : Nat) (v : Node) : StateM Nat Node :=
  fun n => (step c s v, n + 1)

private theorem walk_count (step : Nat → Nat → Node → Node) (c start k n : Nat) (v : Node) :
    ((walk (countStep step c) start v k).run n).2 = n + k := by
  induction k generalizing start n v with
  | zero => rfl
  | succ k ih =>
    change ((walk (countStep step c) (start + 1) (step c start v) k).run (n + 1)).2 = _
    rw [ih]
    omega

private theorem endpoints_count (step : Nat → Nat → Node → Node) (ds : List Nat) (vs : List Node)
    (hl : vs.length = ds.length) (c n : Nat) :
    ((endpoints (countStep step) c ds vs).run n).2 = n + (ds.map remaining).sum := by
  induction ds generalizing c n vs with
  | nil => cases vs <;> simp_all [endpoints, StateT.run, pure, StateT.pure]
  | cons d ds ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      let w := (walk (countStep step c) d v (remaining d)).run n
      change ((endpoints (countStep step) (c + 1) ds vs).run w.2).2 = _
      rw [ih _ (by simpa using hl)]
      have hw : w.2 = n + remaining d := walk_count ..
      simp [hw, Nat.add_assoc]

/-- Count the actual F calls in the endpoint traversal used by WOTS+C public-key recovery.
    The result holds for any step outputs and all decoder-accepted words. -/
theorem endpoint_calls_eq_240 (step : Nat → Nat → Node → Node) {word : Node} {ds : List Nat}
    (h : wotsDigits word = some ds) (vs : List Node) (hv : vs.length = ds.length) :
    ((endpoints (countStep step) 0 ds vs).run 0).2 = 240 := by
  rw [endpoints_count _ _ _ hv, verification_chain_steps h, Nat.zero_add]

end Shrincs.WotsC
