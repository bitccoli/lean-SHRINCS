import Model.QuantumOracle

namespace Shrincs.Quantum

/-- Unnormalised probability of a successful continuation. The quadratic bound
    follows from the parallelogram identity for a measured branch. -/
structure Effect (n : Nat) where
  score : Wave n → Int
  nonneg : ∀ v, 0 ≤ score v
  add_le : ∀ x y, score (add n x y) ≤ 2*(score x + score y)

def Effect.prize (n : Nat) (win : Bool) : Effect n :=
  if win then ⟨mass n,mass_nonneg n,add_mass_le n⟩ else ⟨fun _ => 0,by simp,by simp⟩

def Effect.pull (f : Wave m → Wave n)
    (linear : ∀ x y, f (add m x y) = add n (f x) (f y)) (e : Effect n) : Effect m where
  score v := e.score (f v)
  nonneg _ := e.nonneg _
  add_le x y := by rw [linear]; exact e.add_le _ _

def Effect.plus (e f : Effect n) : Effect n where
  score v := e.score v + f.score v
  nonneg _ := Int.add_nonneg (e.nonneg _) (f.nonneg _)
  add_le x y := by have := e.add_le x y; have := f.add_le x y; omega

def Effect.twice (e : Effect n) := e.plus e

def embed (n) (right : Bool) (v : Wave n) : Wave (n+1) :=
  if right then (zeroWave n,v) else (v,zeroWave n)

theorem embed_linear (n r) (x y : Wave n) :
    embed n r (add n x y) = add _ (embed n r x) (embed n r y) := by
  cases r <;> simp [embed,add,(add_zero n (zeroWave n)).1]

/-- Measure the entire address, retaining the result in the address register.
    The sum is classical across distinct measurement outcomes. -/
def observed (base : Nat) : (a : Nat) → Effect (base+a) → Effect (base+a)
  | 0,e => e
  | a+1,e =>
    let branch (r : Bool) := observed base a (e.pull (embed _ r) (embed_linear _ r))
    ((branch false).pull Prod.fst (fun _ _ => rfl)).plus
      ((branch true).pull Prod.snd (fun _ _ => rfl))

theorem pinch (base a) (e : Effect (base+a)) (v : Wave (base+a)) :
    e.score v ≤ (2:Int)^a * (observed base a e).score v := by
  induction a with
  | zero => simp [observed]
  | succ a ih =>
    have split := e.add_le (mask _ false v) (mask _ true v)
    rw [show add (base+(a+1)) (mask _ false v) (mask _ true v) = v from mask_split (base+a) v] at split
    have h₀ := ih (e.pull (embed _ false) (embed_linear _ false)) v.1
    have h₁ := ih (e.pull (embed _ true) (embed_linear _ true)) v.2
    change e.score (mask _ false v) ≤ _ at h₀
    change e.score (mask _ true v) ≤ _ at h₁
    simp only [observed,Effect.plus,Effect.pull,Int.pow_succ,Int.mul_add,Int.mul_assoc,Int.mul_left_comm (2^a) 2] at *
    omega

/-- Measurement commutes with adding disjoint rewards, and with upper bounds
    on all continuations. Both facts hold for any finite address register. -/
theorem observed_sum (base a) (e f g : Effect (base+a)) (eq : ∀ v, e.score v = f.score v + g.score v)
    (v : Wave (base+a)) : (observed base a e).score v =
      (observed base a f).score v + (observed base a g).score v := by
  induction a with
  | zero => exact eq v
  | succ a ih =>
    have branch (r : Bool) (u : Wave (base+a)) := ih
      (e.pull (embed _ r) (embed_linear _ r)) (f.pull (embed _ r) (embed_linear _ r))
      (g.pull (embed _ r) (embed_linear _ r)) (fun x => eq _) u
    simp only [observed,Effect.plus,Effect.pull]
    have combine {a b c d e f : Int} (h : a=b+c) (j : d=e+f) : a+d=(b+e)+(c+f) := by omega
    exact combine (branch false v.1) (branch true v.2)

theorem observed_bound (base a) (e f : Effect (base+a)) (c : Int)
    (le : ∀ v, e.score v ≤ c*f.score v) (v : Wave (base+a)) :
    (observed base a e).score v ≤ c*(observed base a f).score v := by
  induction a with
  | zero => exact le v
  | succ a ih =>
    have branch (r : Bool) (u : Wave (base+a)) := ih
      (e.pull (embed _ r) (embed_linear _ r)) (f.pull (embed _ r) (embed_linear _ r)) (fun x => le _) u
    simp only [observed,Effect.plus,Effect.pull,Int.mul_add]
    exact Int.add_le_add (branch false v.1) (branch true v.2)

theorem observed_cap (base a) (e : Effect (base+a)) (c : Int)
    (le : ∀ v, e.score v ≤ c*mass _ v) (v : Wave (base+a)) :
    (observed base a e).score v ≤ c*mass _ v := by
  induction a with
  | zero => exact le v
  | succ a ih =>
    have bound (r) (u : Wave (base+a)) :
        (e.pull (embed _ r) (embed_linear _ r)).score u ≤ c*mass _ u := by
      have h := le (embed _ r u)
      cases r <;> simpa [Effect.pull,embed,mass] using h
    have sum := Int.add_le_add (ih _ (bound false) v.1) (ih _ (bound true) v.2)
    exact (Int.mul_add c _ _ ▸ sum : _ ≤ c * (mass _ v.1 + mass _ v.2))

end Shrincs.Quantum
