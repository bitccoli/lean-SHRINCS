import Proofs.QuantumHybrid

namespace Shrincs.Quantum

private theorem sub_then_add (n) (x y : Wave n) : x = add n (sub n x y) y := by
  induction n with
  | zero =>
    have fact (a b : Int) : a = a-b+b := by omega
    exact fact x y
  | succ n ih => exact Prod.ext (ih x.1 y.1) (ih x.2 y.2)

private theorem add_then_sub (n) (x y : Wave n) : sub n (add n x y) y = x := by
  induction n with
  | zero =>
    have fact (a b : Int) : (a+b)-b = a := by omega
    exact fact x y
  | succ n ih => exact Prod.ext (ih x.1 y.1) (ih x.2 y.2)

/-- A measurement operation may branch into two linear continuations. The
    squared distance between two states is preserved in total across the
    branches when the measurement preserves total mass. -/
theorem measured_distance (op : Bool → Wave n → Wave n)
    (linear : ∀ r x y, op r (add n x y) = add n (op r x) (op r y))
    (norm : ∀ v, mass n (op false v) + mass n (op true v) = mass n v)
    (x y : Wave n) :
    mass n (sub n (op false x) (op false y)) +
      mass n (sub n (op true x) (op true y)) = mass n (sub n x y) := by
  have subLinear (r : Bool) :
      sub n (op r x) (op r y) = op r (sub n x y) := by
    have e := congrArg (op r) (sub_then_add n x y)
    rw [linear] at e
    rw [e,add_then_sub]
  rw [subLinear false,subLinear true]
  exact norm _

/-- Query addresses may be selected separately after each measurement
    outcome. A per-branch incidence cap bounds the total one-query loss by
    the total branch mass. -/
theorem adaptive_lookup_distance (branches : List β) (worlds : List α)
    (H : α → Bytes → Digest) (G : Bytes → Digest)
    (encode : β → Nat → Bytes) (state : β → Wave (w+b+a)) (K : Nat)
    (cap : ∀ r i, worlds.countP (fun u => H u (encode r i) != G (encode r i)) ≤ K) :
    (branches.map fun r =>
      (worlds.map fun u => mass _ (sub _
        (lookup (H u) (encode r) w b a 0 (state r))
        (lookup G (encode r) w b a 0 (state r)))).sum).sum ≤
      (4*K : Int) * (branches.map fun r => mass _ (state r)).sum := by
  induction branches with
  | nil => simp
  | cons r rest ih =>
    simp only [List.map_cons,List.sum_cons,Int.mul_add]
    exact Int.add_le_add
      (average_lookup_distance worlds H G (encode r) K (cap r) w b a 0 (state r)) ih

/-- The first query after an arbitrary two-outcome measurement may use a
    different encoding on each outcome. Both branches together pay one
    incidence bound against the mass before measurement. -/
theorem measured_lookup_distance (worlds : List α)
    (H : α → Bytes → Digest) (G : Bytes → Digest)
    (encode : Bool → Nat → Bytes) (op : Bool → Wave (w+b+a) → Wave (w+b+a))
    (norm : ∀ v, mass _ (op false v) + mass _ (op true v) = mass _ v)
    (K : Nat)
    (cap : ∀ r i, worlds.countP (fun u => H u (encode r i) != G (encode r i)) ≤ K)
    (v : Wave (w+b+a)) :
    (worlds.map fun u => mass _ (sub _
      (lookup (H u) (encode false) w b a 0 (op false v))
      (lookup G (encode false) w b a 0 (op false v)))).sum +
    (worlds.map fun u => mass _ (sub _
      (lookup (H u) (encode true) w b a 0 (op true v))
      (lookup G (encode true) w b a 0 (op true v)))).sum ≤
      (4*K : Int) * mass _ v := by
  have h := adaptive_lookup_distance [false,true] worlds H G encode (fun r => op r v) K cap
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at h
  rwa [norm] at h

end Shrincs.Quantum
