import Proofs.QuantumMeasurement

namespace Shrincs.Quantum

def scaleWave : (n : Nat) → Int → Wave n → Wave n
  | 0,k,v => (k * (v : Int) : Int)
  | n+1,k,v => (scaleWave n k v.1,scaleWave n k v.2)

theorem sub_self (n) (v : Wave n) : sub n v v = zeroWave n := by
  induction n with
  | zero => simp [sub,zeroWave]
  | succ n ih => exact Prod.ext (ih v.1) (ih v.2)

theorem sub_add_cancel (n) (x y z : Wave n) :
    sub n x z = add n (sub n x y) (sub n y z) := by
  induction n with
  | zero =>
    have h (a b c : Int) : a-c = (a-b)+(b-c) := by omega
    exact h x y z
  | succ n ih => exact Prod.ext (ih ..) (ih ..)

private theorem sub_then_add (n) (x y : Wave n) : x = add n (sub n x y) y := by
  induction n with
  | zero =>
    have fact (a b : Int) : a = a-b+b := by omega
    exact fact x y
  | succ n ih => exact Prod.ext (ih ..) (ih ..)

private theorem add_then_sub (n) (x y : Wave n) : sub n (add n x y) y = x := by
  induction n with
  | zero =>
    have fact (a b : Int) : (a+b)-b=a := by omega
    exact fact x y
  | succ n ih => exact Prod.ext (ih ..) (ih ..)

theorem Gate.sub_linear (g : Gate n) (x y : Wave n) :
    sub n (g.act x) (g.act y) = g.act (sub n x y) := by
  have e := congrArg g.act (sub_then_add n x y)
  rw [g.linear] at e
  rw [e,add_then_sub]

private theorem weighted_identity (n) (k : Int) (x y : Wave n) :
    k*mass n (add n x y) + mass n (sub n x (scaleWave n k y)) =
    (k+1)*mass n x + (k*(k+1))*mass n y := by
  induction n with
  | zero =>
    have algebra (k a b : Int) :
        k*((a+b)*(a+b)) + (a-k*b)*(a-k*b) = (k+1)*(a*a)+(k*(k+1))*(b*b) := by
      simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.one_mul,
        Int.mul_left_comm k b,Int.mul_left_comm a k]
      omega
    exact algebra k x y
  | succ n ih =>
    have a := ih x.1 y.1
    have b := ih x.2 y.2
    simp only [mass,add,sub,scaleWave,Int.mul_add] at *
    omega

/-- Integer form of weighted Cauchy-Schwarz. Squared distances can be summed
    exactly, even when amplitudes share a power-of-two denominator. -/
theorem weighted_mass (n) (k : Int) (x y : Wave n) :
    k*mass n (add n x y) ≤ (k+1)*mass n x + (k*(k+1))*mass n y := by
  have := weighted_identity n k x y
  have := mass_nonneg n (sub n x (scaleWave n k y))
  omega

/-- Squared amplitude at addresses where a hash patch can change the answer. -/
def addressMass (base : Nat) (marked : Nat → Bool) : (a : Nat) → Nat → Wave (base+a) → Int
  | 0,i,v => if marked i then mass base v else 0
  | a+1,i,v => addressMass base marked a (2*i) v.1 + addressMass base marked a (2*i+1) v.2

theorem lookup_distance (H G : Bytes → Digest) (enc : Nat → Bytes)
    (w b a i) (v : Wave (w+b+a)) :
    mass _ (sub _ (lookup H enc w b a i v) (lookup G enc w b a i v)) ≤
      4 * addressMass (w+b) (fun j => H (enc j) != G (enc j)) a i v := by
  induction a generalizing i with
  | zero =>
    by_cases same : H (enc i) = G (enc i)
    · simp [addressMass,lookup,same,sub_self]
    · simp only [addressMass,lookup,bne_iff_ne,ne_eq,same,not_false_eq_true,ite_true]
      have h := parallelogram (w+b)
        (lookup H enc w b 0 i v) (lookup G enc w b 0 i v)
      have nonneg := mass_nonneg _ (add _ (lookup H enc w b 0 i v) (lookup G enc w b 0 i v))
      have hh := lookup_norm H enc w b 0 i v
      have hg := lookup_norm G enc w b 0 i v
      dsimp only [lookup,Nat.add_zero] at hh hg h nonneg ⊢
      rw [hh,hg] at h
      omega
  | succ a ih =>
    have h₀ := ih (2*i) v.1
    have h₁ := ih (2*i+1) v.2
    simp only [mass,sub,lookup,addressMass,Int.mul_add] at *
    exact Int.add_le_add h₀ h₁

private theorem sum_le {xs : List α} {f g : α → Int} (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    exact Int.add_le_add (h x List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem sum_add (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_scale (xs : List α) (f : α → Int) (k : Int) :
    (xs.map (fun x => k * f x)).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

/-- A fixed address can be affected in at most K of the equally weighted
    worlds. The bound sums over quantum amplitudes and contains no factor
    exponential in the address width. -/
theorem average_address_mass (worlds : List α) (mark : α → Nat → Bool) (K : Nat)
    (cap : ∀ i, worlds.countP (fun u => mark u i) ≤ K)
    (base a i) (v : Wave (base+a)) :
    (worlds.map (fun u => addressMass base (mark u) a i v)).sum ≤ K * mass _ v := by
  induction a generalizing i with
  | zero =>
    have eq : (worlds.map (fun u => addressMass base (mark u) 0 i v)).sum =
        (worlds.countP (fun u => mark u i) : Int) * mass base v := by
      clear cap
      induction worlds with
      | nil => simp
      | cons u us ih =>
        simp only [addressMass] at ih
        cases h : mark u i <;>
          simp only [List.countP_cons,List.map_cons,List.sum_cons,addressMass,h,ite_true,ite_false,
            Bool.false_eq_true,Int.natCast_add,Int.add_mul,Int.zero_add,ih] <;> omega
    rw [eq]
    exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (cap i)) (mass_nonneg _ _)
  | succ a ih =>
    simp only [addressMass,sum_add,mass,Int.mul_add]
    exact Int.add_le_add (ih (2*i) v.1) (ih (2*i+1) v.2)

theorem average_lookup_distance (worlds : List α) (H : α → Bytes → Digest) (G : Bytes → Digest)
    (enc : Nat → Bytes) (K : Nat)
    (cap : ∀ a, worlds.countP (fun u => H u (enc a) != G (enc a)) ≤ K)
    (w b a i) (v : Wave (w+b+a)) :
    (worlds.map (fun u => mass _ (sub _ (lookup (H u) enc w b a i v) (lookup G enc w b a i v)))).sum ≤
      (4*K : Int)*mass _ v := by
  apply Int.le_trans (sum_le (fun u _ => lookup_distance (H u) G enc w b a i v))
  rw [sum_scale,Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_left (average_address_mass worlds _ K cap _ _ _ v) (by decide)

/-- A sequence of shared gates and oracle changes. Local gates can include
    Hadamards. Only the changed oracle steps count as queries in the bound. -/
inductive Hybrid (worlds : List α) (n : Nat) (exposure : Nat) where
  | init (v : Wave n)
  | gate (g : Gate n) (previous : Hybrid worlds n exposure)
  | query (base : Gate n) (patch : α → Gate n)
      (scale : ∀ u, (patch u).hadamardScale = base.hadamardScale)
      (oneQuery : ∀ v, (worlds.map (fun u => mass n (sub n ((patch u).act v) (base.act v)))).sum ≤
        (exposure : Int) * mass n (base.act v))
      (previous : Hybrid worlds n exposure)

def Hybrid.base : Hybrid worlds n exposure → Wave n
  | .init v => v
  | .gate g t => g.act t.base
  | .query g _ _ _ t => g.act t.base

def Hybrid.world (u : α) : Hybrid (α := α) worlds n exposure → Wave n
  | .init v => v
  | .gate g t => g.act (t.world u)
  | .query _ g _ _ t => (g u).act (t.world u)

def Hybrid.calls : Hybrid worlds n exposure → Nat
  | .init _ => 0
  | .gate _ t => t.calls
  | .query _ _ _ _ t => t.calls+1

/-- The patched and baseline evolutions share the same squared normalization.
    In particular, averaging their mass uses a common denominator. -/
theorem Hybrid.world_mass {worlds : List α} (t : Hybrid worlds n exposure) (u : α) :
    mass n (t.world u) = mass n t.base := by
  induction t with
  | init => rfl
  | gate g t ih => simp only [Hybrid.world,Hybrid.base,g.norm,ih]
  | query base patch scale _ t ih =>
    simp only [Hybrid.world,Hybrid.base,Gate.norm,scale,ih]

private theorem algebra_step (k m c : Int) :
    (k+1)*(c*(k*k*m)) + (k*(k+1))*(c*m) = k*(c*((k+1)*(k+1)*m)) := by
  simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one,Int.mul_assoc]
  rw [Int.mul_left_comm c k,Int.mul_left_comm c k]

/-- Hybrid distance grows quadratically in the number of changed queries.
    The additive 1 makes the same invariant work at the zero-query base case. -/
theorem hybrid_distance {worlds : List α} (t : Hybrid worlds n exposure) :
    (worlds.map (fun u => mass n (sub n (t.world u) t.base))).sum ≤
      ((t.calls:Int)+1)*((t.calls:Int)+1) * ((exposure:Int)*mass n t.base) := by
  induction t with
  | init v =>
    simp only [Hybrid.world,Hybrid.base,sub_self,zero_mass,Hybrid.calls,Int.natCast_zero,Int.zero_add,Int.one_mul]
    have empty (xs : List α) : (xs.map (fun _ => (0:Int))).sum = 0 := by
      induction xs <;> simp [*]
    rw [empty]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (mass_nonneg _ _)
  | gate g t ih =>
    let c : Int := if g.hadamardScale then 2 else 1
    have cn : 0 ≤ c := by unfold c; split <;> decide
    simp only [Hybrid.base,Hybrid.world,Hybrid.calls,Gate.sub_linear,g.norm,sum_scale]
    simpa only [Int.mul_left_comm c] using Int.mul_le_mul_of_nonneg_left ih cn
  | query base patch scale bound t ih =>
    let k : Int := (t.calls:Int)+1
    let c : Int := if base.hadamardScale then 2 else 1
    let m := (exposure:Int)*mass n t.base
    have kp : 0 < k := by have := Int.natCast_nonneg t.calls; unfold k; omega
    have cn : 0 ≤ c := by unfold c; split <;> decide
    let moved := fun u => sub n ((patch u).act (t.world u)) ((patch u).act t.base)
    let delta := fun u => sub n ((patch u).act t.base) (base.act t.base)
    have step (u : α) :
        k*mass n (sub n ((patch u).act (t.world u)) (base.act t.base)) ≤
          (k+1)*mass n (moved u) + (k*(k+1))*mass n (delta u) := by
      rw [sub_add_cancel n ((patch u).act (t.world u)) ((patch u).act t.base) (base.act t.base)]
      exact weighted_mass n k _ _
    have sm := sum_le (xs := worlds) (fun u _ => step u)
    simp only [sum_scale,sum_add] at sm
    have m₁ : (worlds.map (fun u => mass n (moved u))).sum ≤ c*(k*k*m) := by
      simp only [moved,Gate.sub_linear,Gate.norm,scale,sum_scale]
      exact Int.mul_le_mul_of_nonneg_left ih cn
    have m₂ : (worlds.map (fun u => mass n (delta u))).sum ≤ c*m := by
      have h := bound t.base
      rw [base.norm] at h
      change _ ≤ (exposure:Int)*(c*mass n t.base) at h
      simpa only [m,Int.mul_left_comm (exposure:Int) c] using h
    have summed := Int.le_trans sm (Int.add_le_add
      (Int.mul_le_mul_of_nonneg_left m₁ (by omega))
      (Int.mul_le_mul_of_nonneg_left m₂ (Int.mul_nonneg (by omega) (by omega))))
    rw [algebra_step] at summed
    have goal := Int.le_of_mul_le_mul_left summed kp
    simp only [Hybrid.base,Hybrid.world,Hybrid.calls,Int.natCast_add,Int.natCast_one,base.norm]
    refine Int.le_trans goal (Int.le_of_eq ?_)
    simp only [k,c,m]
    ac_rfl


/-- Output success is a positive quadratic effect dominated by total mass.
    This pays for both blind success and interference in the changed worlds. -/
theorem hybrid_readout {worlds : List α} (t : Hybrid worlds n exposure) (readout : α → Effect n)
    (cap : ∀ u v, (readout u).score v ≤ mass n v) :
    (worlds.map (fun u => (readout u).score (t.world u))).sum ≤
      2 * (worlds.map (fun u => (readout u).score t.base)).sum +
        2 * (((t.calls:Int)+1)*((t.calls:Int)+1) * ((exposure:Int)*mass n t.base)) := by
  have one (u : α) : (readout u).score (t.world u) ≤
      2*( (readout u).score t.base + mass n (sub n (t.world u) t.base)) := by
    have h := (readout u).add_le (sub n (t.world u) t.base) t.base
    rw [← sub_then_add] at h
    have := cap u (sub n (t.world u) t.base)
    omega
  apply Int.le_trans (sum_le (xs := worlds) (fun u _ => one u))
  rw [sum_scale,sum_add,Int.mul_add]
  exact Int.add_le_add_left (Int.mul_le_mul_of_nonneg_left (hybrid_distance t) (by decide)) _

def restrictAddress (base : Nat) (marked : Nat → Bool) : (a : Nat) → Nat → Wave (base+a) → Wave (base+a)
  | 0,i,v => if marked i then v else zeroWave base
  | a+1,i,v => (restrictAddress base marked a (2*i) v.1,restrictAddress base marked a (2*i+1) v.2)

private theorem restrict_linear (base mark a i) (x y : Wave (base+a)) :
    restrictAddress base mark a i (add _ x y) =
      add _ (restrictAddress base mark a i x) (restrictAddress base mark a i y) := by
  induction a generalizing i with
  | zero => cases h : mark i <;> simp [restrictAddress,h,(add_zero base (zeroWave base)).1]
  | succ a ih => exact Prod.ext (ih ..) (ih ..)

private theorem restrict_mass (base mark a i) (v : Wave (base+a)) :
    mass _ (restrictAddress base mark a i v) = addressMass base mark a i v := by
  induction a generalizing i with
  | zero => cases h : mark i <;> simp [restrictAddress,addressMass,h]
  | succ a ih =>
    simp only [restrictAddress,addressMass,mass]
    exact congr (congrArg Int.add (ih (2*i) v.1)) (ih (2*i+1) v.2)

private theorem address_cap (base mark a i) (v : Wave (base+a)) :
    addressMass base mark a i v ≤ mass _ v := by
  induction a generalizing i with
  | zero => cases h : mark i <;> simp [addressMass,h,mass_nonneg]
  | succ a ih => exact Int.add_le_add (ih (2*i) v.1) (ih (2*i+1) v.2)

/-- Address measurement with one predicate per hidden world. The public
    comparison state is the same for all worlds. -/
theorem hybrid_search {worlds : List α} (t : Hybrid worlds (base+a) exposure)
    (marked : α → Nat → Bool) (K : Nat)
    (cap : ∀ i, worlds.countP (fun u => marked u i) ≤ K) :
    (worlds.map (fun u => addressMass base (marked u) a 0 (t.world u))).sum ≤
      (2*(K:Int) + 2*((t.calls:Int)+1)*((t.calls:Int)+1)*(exposure:Int)) * mass _ t.base := by
  let effect (u : α) := (Effect.prize (base+a) true).pull (restrictAddress base (marked u) a 0)
    (restrict_linear base (marked u) a 0)
  have exactMass (u : α) v : (effect u).score v = addressMass base (marked u) a 0 v :=
    restrict_mass base (marked u) a 0 v
  have bnd := hybrid_readout t effect (fun u v => exactMass u v ▸ address_cap base (marked u) a 0 v)
  simp only [exactMass] at bnd
  have init := average_address_mass worlds marked K cap base a 0 t.base
  apply Int.le_trans bnd
  have sum := Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left init (by decide : (0:Int)≤2))
    (2 * (((t.calls:Int)+1)*((t.calls:Int)+1)*((exposure:Int)*mass _ t.base)))
  apply Int.le_trans sum (Int.le_of_eq ?_)
  rw [Int.add_mul (2*(K:Int)) _ (mass _ t.base)]
  congr 1 <;> ac_rfl

/-- Construct a changed-oracle step directly from the XOR-coupled SHA
    functions. Four times the address incidence bounds its squared error. -/
def lookupStep (worlds : List α) (H : α → Bytes → Digest) (G : Bytes → Digest)
    (enc : Nat → Bytes) (K w b a : Nat)
    (cap : ∀ i, worlds.countP (fun u => H u (enc i) != G (enc i)) ≤ K)
    (prior : Hybrid worlds (w+b+a) (4*K)) : Hybrid worlds (w+b+a) (4*K) :=
  let gate (F : Bytes → Digest) : Gate (w+b+a) := {
    act := lookup F enc w b a 0
    hadamardScale := false
    linear := fun v z => lookup_add F enc w b a 0 v z
    norm := fun v => by simpa only [ite_false,Bool.false_eq_true,Int.one_mul] using lookup_norm F enc w b a 0 v }
  .query (gate G) (fun u => gate (H u)) (fun _ => rfl) (fun v => by
    change _ ≤ ((4*K : Nat) : Int)*mass _ (lookup G enc w b a 0 v)
    rw [lookup_norm]
    exact average_lookup_distance worlds H G enc K cap w b a 0 v) prior


end Shrincs.Quantum
