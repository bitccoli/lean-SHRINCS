import Scheme.StatefulHash

namespace Shrincs.Quantum

/-- Real path amplitudes with a shared power-of-two squared normalization.
    An extra real qubit can carry real/imaginary components. -/
abbrev Wave : Nat → Type
  | 0 => Int
  | n+1 => Wave n × Wave n

def zeroWave : (n : Nat) → Wave n
  | 0 => (0 : Int)
  | n+1 => (zeroWave n,zeroWave n)

def initial : (n : Nat) → Wave n
  | 0 => (1 : Int)
  | n+1 => (initial n,zeroWave n)

def add : (n : Nat) → Wave n → Wave n → Wave n
  | 0,x,y => ((x : Int) + (y : Int) : Int)
  | n+1,x,y => (add n x.1 y.1,add n x.2 y.2)

def sub : (n : Nat) → Wave n → Wave n → Wave n
  | 0,x,y => ((x : Int) - (y : Int) : Int)
  | n+1,x,y => (sub n x.1 y.1,sub n x.2 y.2)

def mass : (n : Nat) → Wave n → Int
  | 0,x => ((x : Int) * (x : Int) : Int)
  | n+1,x => mass n x.1 + mass n x.2

theorem mass_nonneg (n) (v : Wave n) : 0 ≤ mass n v := by
  induction n with
  | zero => simpa only [mass,Int.pow_succ,Int.pow_zero,Int.one_mul] using Int.sq_nonneg v
  | succ n ih => exact Int.add_nonneg (ih _) (ih _)

@[simp] theorem zero_mass (n) : mass n (zeroWave n) = 0 := by induction n <;> simp [mass,zeroWave, *]
@[simp] theorem initial_mass (n) : mass n (initial n) = 1 := by induction n <;> simp [mass,initial, *]

theorem parallelogram (n) (x y : Wave n) :
    mass n (add n x y) + mass n (sub n x y) = 2*(mass n x + mass n y) := by
  induction n with
  | zero =>
    simp only [mass,add,sub,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub]
    omega
  | succ n ih =>
    have := ih x.1 y.1
    have := ih x.2 y.2
    simp only [mass,add,sub]; omega

theorem add_mass_le (n) (x y : Wave n) : mass n (add n x y) ≤ 2*(mass n x + mass n y) := by
  have := parallelogram n x y
  have := mass_nonneg n (sub n x y)
  omega

theorem interchange (n) (x y u v : Wave n) :
    add n (add n x y) (add n u v) = add n (add n x u) (add n y v) ∧
    sub n (add n x y) (add n u v) = add n (sub n x u) (sub n y v) := by
  induction n with
  | zero =>
    have h (a b c d : Int) : (a+b)+(c+d) = (a+c)+(b+d) ∧ (a+b)-(c+d) = (a-c)+(b-d) := by constructor <;> omega
    exact h x y u v
  | succ n ih =>
    obtain ⟨a,b⟩ := ih x.1 y.1 u.1 v.1
    obtain ⟨c,d⟩ := ih x.2 y.2 u.2 v.2
    exact ⟨Prod.ext a c,Prod.ext b d⟩

@[simp] theorem add_zero (n) (v : Wave n) : add n v (zeroWave n) = v ∧ add n (zeroWave n) v = v := by
  induction n with
  | zero => simp [add,zeroWave]
  | succ n ih =>
    exact ⟨Prod.ext (ih v.1).1 (ih v.2).1,Prod.ext (ih v.1).2 (ih v.2).2⟩

/-- Local operations are linear on amplitudes and preserve physical norm.
    Hadamard uses integer amplitudes and doubles the squared denominator. -/
structure Gate (n : Nat) where
  act : Wave n → Wave n
  hadamardScale : Bool
  linear : ∀ x y, act (add n x y) = add n (act x) (act y)
  norm : ∀ v, mass n (act v) = (if hadamardScale then 2 else 1)*mass n v

def hadamard (n : Nat) : Gate (n+1) where
  act v := (add n v.1 v.2,sub n v.1 v.2)
  hadamardScale := true
  linear x y := Prod.ext (interchange n x.1 y.1 x.2 y.2).1 (interchange n x.1 y.1 x.2 y.2).2
  norm v := parallelogram n v.1 v.2

/-- XOR the digest into the answer register, preserving private workspace. -/
def xorWord (work : Nat) : (bits : Nat) → Nat → Wave (work+bits) → Wave (work+bits)
  | 0,_,v => v
  | b+1,d,v =>
    let left := xorWord work b d v.1
    let right := xorWord work b d v.2
    if d.testBit b then (right,left) else (left,right)

private theorem sum_eq {x y z t : Int} (a : x = y) (b : z = t) : x+z = y+t := by omega

theorem xor_norm (w b d) (v : Wave (w+b)) : mass _ (xorWord w b d v) = mass _ v := by
  induction b with
  | zero => rfl
  | succ b ih =>
    cases h : d.testBit b <;> simp only [xorWord,h,ite_true,ite_false,Bool.false_eq_true]
    · exact sum_eq (ih v.1) (ih v.2)
    · exact (sum_eq (ih v.2) (ih v.1)).trans (Int.add_comm ..)

theorem xor_add (w b d) (x y : Wave (w+b)) :
    xorWord w b d (add _ x y) = add _ (xorWord w b d x) (xorWord w b d y) := by
  induction b with
  | zero => rfl
  | succ b ih => cases h : d.testBit b <;> simp only [xorWord,h,ite_true,ite_false,Bool.false_eq_true] <;> exact Prod.ext (ih ..) (ih ..)

/-- A single coherent query, controlled by the high address register. The
    lower bits of the digest are used when testing smaller registers. -/
def lookup (H : Bytes → Digest) (encode : Nat → Bytes) (work bits : Nat) :
    (addr : Nat) → Nat → Wave (work+bits+addr) → Wave (work+bits+addr)
  | 0,i,v => xorWord work bits (fromBytes (H (encode i)).val) v
  | a+1,i,v => (lookup H encode work bits a (2*i) v.1, lookup H encode work bits a (2*i+1) v.2)

theorem lookup_norm (H enc w b a i) (v : Wave (w+b+a)) : mass _ (lookup H enc w b a i v) = mass _ v := by
  induction a generalizing i with
  | zero => exact xor_norm w b _ v
  | succ a ih => exact sum_eq (ih (2*i) v.1) (ih (2*i+1) v.2)

theorem lookup_add (H enc w b a i) (x y : Wave (w+b+a)) :
    lookup H enc w b a i (add _ x y) = add _ (lookup H enc w b a i x) (lookup H enc w b a i y) := by
  induction a generalizing i with
  | zero => exact xor_add w b _ x y
  | succ a ih => exact Prod.ext (ih ..) (ih ..)

/-- Measuring one address bit projects out the other half of that subspace.
    The two returned states are unnormalised classical branches. -/
def mask (n : Nat) (which : Bool) (v : Wave (n+1)) : Wave (n+1) :=
  if which then (zeroWave n,v.2) else (v.1,zeroWave n)

theorem mask_split (n) (v : Wave (n+1)) :
    add _ (mask n false v) (mask n true v) = v :=
  Prod.ext (add_zero n v.1).1 (add_zero n v.2).2

theorem mask_add (n which) (x y : Wave (n+1)) :
    mask n which (add _ x y) = add _ (mask n which x) (mask n which y) := by
  cases which <;> simp [mask,add,(add_zero n (zeroWave n)).1] <;> rfl

theorem mask_norm (n) (v : Wave (n+1)) :
    mass _ (mask n false v) + mass _ (mask n true v) = mass _ v := by simp [mask,mass]

end Shrincs.Quantum
