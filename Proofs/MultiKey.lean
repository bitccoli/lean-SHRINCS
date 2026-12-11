import Model.MultiKey

namespace Shrincs.Security.MultiKey
open Quantum

private def scale (k : Nat) (e : Effect n) : Effect n where
  score v := (k:Int)*e.score v
  nonneg v := Int.mul_nonneg (by omega) (e.nonneg v)
  add_le x y := by
    have h := Int.mul_le_mul_of_nonneg_left (e.add_le x y) (Int.natCast_nonneg k)
    simpa only [Int.mul_left_comm (k:Int) 2,Int.mul_add] using h

private def afterGate (g : Gate n) (e : Effect n) :=
  scale (if g.hadamardScale then 1 else 2) (e.pull g.act g.linear)

def value (measured : Bool) (targets : List (Fin users)) :
    Experiment users base a → Effect (base+a)
  | .prize i n => scale (2^n * (i.map targets.count).getD 0) (.prize _ true)
  | .gate g next => afterGate g (value measured targets next)
  | .classical next => (value measured targets next).twice
  | .split op lin _ next =>
    (((value measured targets (next false)).pull (op false) (lin false)).plus
      ((value measured targets (next true)).pull (op true) (lin true))).twice
  | .query g next =>
    let e := afterGate g (value measured targets next)
    if measured then observed base a e else e

def Allowed : Experiment users base a → Nat → Prop
  | .prize .., _ => True
  | .gate _ t,q | .classical t,q => Allowed t q
  | .split _ _ _ t,q => ∀ r, Allowed (t r) q
  | .query ..,0 => False
  | .query _ t,q+1 => Allowed t q

theorem compiled_budget [HashSemantics] w a (keys : Fin users → _) b n q ts program :
    Allowed (compile w a keys b n q ts program) q := by
  induction n generalizing q ts program with
  | zero => trivial
  | succ n ih =>
    cases program with
    | finish => trivial
    | gate => exact ih ..
    | measure => exact fun r => ih ..
    | query => cases q with | zero => trivial | succ => exact ih ..
    | sign => simp only [compile]; split <;> first | trivial | exact ih ..

private theorem gate_le (g : Gate n) (e f : Effect n) (c : Int) (h : ∀ v, e.score v ≤ c*f.score v) (v) :
    (afterGate g e).score v ≤ c*(afterGate g f).score v := by
  cases hg : g.hadamardScale <;> simp [afterGate,scale,Effect.pull,hg,Int.mul_left_comm c 2] <;>
    have := h (g.act v) <;> omega

private theorem dbl {x y c : Int} (h : x ≤ c*y) : x+x ≤ c*(y+y) := by rw [Int.mul_add]; omega

/-- Coherent success is bounded by the address-measured experiment with a
    factor equal to the address dimension per admitted coherent query. This
    generic bound can be vacuous for wide registers. -/
theorem coherent_bound (t : Experiment users base a) (targets) (q) (budget : Allowed t q) (v) :
    (value false targets t).score v ≤ ((2:Int)^a)^q * (value true targets t).score v := by
  induction t generalizing q v with
  | prize i n =>
    have hn := (value false targets (.prize i n : Experiment users base a)).nonneg v
    have one : 1 ≤ ((2:Int)^a)^q := by exact Int.pow_pos (Int.pow_pos (by decide))
    have h := Int.mul_le_mul_of_nonneg_right one hn
    simpa only [value,Int.one_mul] using h
  | gate g t ih => exact gate_le g _ _ _ (ih q budget) v
  | classical t ih => exact dbl (ih q budget v)
  | split op lin norm next ih =>
    apply dbl
    simp only [Effect.plus,Effect.pull,Int.mul_add]
    exact Int.add_le_add (ih false q (budget false) _) (ih true q (budget true) _)
  | query g t ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      let e := afterGate g (value false targets t)
      let f := afterGate g (value true targets t)
      have pin := pinch base a e v
      have next := observed_bound base a e f _ (gate_le g _ _ _ (ih q budget)) v
      have lifted := Int.mul_le_mul_of_nonneg_left next (Int.le_of_lt (Int.pow_pos (show (0:Int)<2 by decide) (m := a)))
      exact Int.le_trans pin (by simpa only [value,f,ite_true,← Int.mul_assoc,Int.pow_succ,Int.mul_comm ((2:Int)^a) (((2:Int)^a)^q)] using lifted)

/-- Additivity of disjoint marked payouts on the *same joint experiment*.
    All other public keys, signers and coherent queries stay available. -/
theorem targets_append (t : Experiment users base a) (m xs ys v) :
    (value m (xs++ys) t).score v = (value m xs t).score v + (value m ys t).score v := by
  induction t generalizing v with
  | prize i n =>
    cases i <;> simp [value,scale,List.count_append,Nat.mul_add,Int.add_mul]
  | classical t ih => change _ + _ = (_ + _) + (_ + _); rw [ih]; omega
  | gate g t ih => simp only [value,afterGate,scale,Effect.pull,ih,Int.mul_add]
  | split op lin norm next ih =>
    simp only [value,Effect.twice,Effect.plus,Effect.pull,ih]; omega
  | query g t ih =>
    have step (v) : (afterGate g (value m (xs++ys) t)).score v =
        (afterGate g (value m xs t)).score v + (afterGate g (value m ys t)).score v := by
      simp only [afterGate,scale,Effect.pull,ih,Int.mul_add]
    cases m <;> first | exact step v | exact observed_sum base a _ _ _ step v

def AtDepth : Experiment users base a → Nat → Prop
  | .prize _ n,k => n = k
  | .gate _ t,n+1 | .classical t,n+1 | .query _ t,n+1 => AtDepth t n
  | .split _ _ _ t,n+1 => ∀ r, AtDepth (t r) n
  | _,0 => False

theorem compiled_depth [HashSemantics] w a (keys : Fin users → _) b n q ts program :
    AtDepth (compile w a keys b n q ts program) n := by
  induction n generalizing q ts program with
  | zero => rfl
  | succ n ih =>
    cases program with
    | finish => rfl
    | gate => exact ih ..
    | measure => exact fun r => ih ..
    | query => cases q with | zero => rfl | succ => exact ih ..
    | sign => simp only [compile]; split <;> first | rfl | exact ih ..

private theorem gate_cap (g : Gate n) (e : Effect n) (k : Nat)
    (h : ∀ v, e.score v ≤ (2:Int)^k*mass _ v) (v) :
    (afterGate g e).score v ≤ (2:Int)^(k+1)*mass _ v := by
  have le := h (g.act v)
  rw [g.norm] at le
  cases hg : g.hadamardScale <;>
    simp [afterGate,scale,Effect.pull,hg,Int.pow_succ,Int.mul_assoc,Int.mul_left_comm ((2:Int)^k) 2] at * <;> omega

/-- Common normalization at every terminal branch including aborts. -/
theorem score_cap (t : Experiment users base a) (m xs n) (unique : xs.Nodup) (depth : AtDepth t n) (v) :
    (value m xs t).score v ≤ (2:Int)^n*mass _ v := by
  induction t generalizing n v with
  | prize i r =>
    change r = n at depth
    subst n
    cases i with
    | none => simp [value,scale,Effect.prize]; exact Int.mul_nonneg (Int.pow_nonneg (by decide)) (mass_nonneg _ _)
    | some i =>
      simp only [value,scale,Option.map_some,Option.getD_some,Effect.prize,ite_true]
      rw [unique.count]
      split <;> simp_all <;> exact Int.mul_nonneg (Int.pow_nonneg (by decide)) (mass_nonneg _ _)
  | classical t ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have le := ih n depth v
      simp only [value,Effect.twice,Effect.plus,Int.pow_succ,Int.mul_right_comm ((2:Int)^n) 2]
      omega
  | gate g t ih =>
    cases n with
    | zero => contradiction
    | succ n => exact gate_cap g _ n (ih n depth) v
  | query g t ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases m <;> first | exact gate_cap g _ n (ih n depth) v | exact observed_cap base a _ _ (gate_cap g _ n (ih n depth)) v
  | split op lin norm next ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have le := Int.add_le_add (ih false n (depth false) (op false v)) (ih true n (depth true) (op true v))
      rw [← Int.mul_add,norm] at le
      simp only [value,Effect.twice,Effect.plus,Effect.pull,Int.pow_succ,Int.mul_right_comm ((2:Int)^n) 2]
      omega

end Shrincs.Security.MultiKey
