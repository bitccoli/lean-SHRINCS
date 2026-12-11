import Model.SufCma

namespace Shrincs.Security
set_option exponentiation.threshold 512

abbrev SeedRange : Nat := 2^128
abbrev SeedWords := Fin SeedRange × Fin SeedRange × Fin SeedRange

/-- The highest, middle and lowest 128-bit words of the BIP key tape. -/
def splitSeed (e : Fin (2^384)) : SeedWords :=
  (⟨e.val / 2^256, by apply (Nat.div_lt_iff_lt_mul (by decide)).mpr; exact e.isLt⟩,
   ⟨(e.val / 2^128) % SeedRange, Nat.mod_lt _ (by decide)⟩,
   ⟨e.val % SeedRange, Nat.mod_lt _ (by decide)⟩)

private theorem digit_bound {b x y : Nat} (hx : x < b) (hy : y < b) :
    b*x+y < b*b := by
  calc
    _ < b*x+b := Nat.add_lt_add_left hy _
    _ = b*(x+1) := (Nat.mul_succ _ _).symm
    _ ≤ b*b := Nat.mul_le_mul_left _ hx

private theorem triple_bound {b x y z : Nat} (hx : x < b) (hy : y < b) (hz : z < b) :
    b*(b*x+y)+z < b*(b*b) := by
  calc
    _ < b*(b*x+y)+b := Nat.add_lt_add_left hz _
    _ = b*(b*x+y+1) := (Nat.mul_succ b _).symm
    _ ≤ b*(b*b) := Nat.mul_le_mul_left _ (digit_bound hx hy)

def joinSeed (w : SeedWords) : Fin (2^384) :=
  let b := SeedRange
  ⟨b*(b*w.1.val+w.2.1.val)+w.2.2.val,by
    rw [show (2:Nat)^384 = SeedRange*(SeedRange*SeedRange) by decide]
    exact triple_bound w.1.isLt w.2.1.isLt w.2.2.isLt⟩

theorem join_split_seed (e : Fin (2^384)) : joinSeed (splitSeed e) = e := by
  apply Fin.ext
  change SeedRange*(SeedRange*(e.val / 2^256)+(e.val / SeedRange)%SeedRange)+e.val%SeedRange = e.val
  rw [show (2:Nat)^256 = SeedRange*SeedRange by rfl,← Nat.div_div_eq_div_mul,Nat.div_add_mod,Nat.div_add_mod]

theorem split_join_seed (w : SeedWords) : splitSeed (joinSeed w) = w := by
  have lo : w.2.2.val / SeedRange = 0 := Nat.div_eq_of_lt w.2.2.isLt
  have mid : w.2.1.val / SeedRange = 0 := Nat.div_eq_of_lt w.2.1.isLt
  have lowStep : (joinSeed w).val / SeedRange = SeedRange*w.1.val+w.2.1.val := by
    change (SeedRange*(SeedRange*w.1.val+w.2.1.val)+w.2.2.val)/SeedRange = _
    rw [Nat.mul_add_div (by decide),lo,Nat.add_zero]
  have eqA : (joinSeed w).val / 2^256 = w.1.val := by
    rw [show (2:Nat)^256 = SeedRange*SeedRange by rfl,← Nat.div_div_eq_div_mul,lowStep,
      Nat.mul_add_div (by decide),mid,Nat.add_zero]
  have eqB : ((joinSeed w).val / 2^128) % SeedRange = w.2.1.val := by
    change ((joinSeed w).val / SeedRange) % SeedRange = _
    rw [lowStep,Nat.mul_add_mod,Nat.mod_eq_of_lt w.2.1.isLt]
  have eqC : (joinSeed w).val % SeedRange = w.2.2.val := by
    change (SeedRange*(SeedRange*w.1.val+w.2.1.val)+w.2.2.val)%SeedRange = _
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt w.2.2.isLt]
  exact Prod.ext (Fin.ext eqA) (Prod.ext (Fin.ext eqB) (Fin.ext eqC))

theorem seedWordBytes (width v : Nat) : beBytes width (v % 256^width) = beBytes width v := by
  induction width generalizing v with
  | zero => rfl
  | succ n ih =>
    have pow : 256^(n+1) = 256*256^n := by rw [Nat.pow_succ,Nat.mul_comm]
    simp only [beBytes,pow,Nat.mod_mul_right_div_self,ih]
    congr 2
    apply UInt8.toNat_inj.mp
    simp [UInt8.toNat_ofNat',Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 256 _)]

/-- The three independent tape coordinates feed the exact key generator. This
    factors raw entropy only. The public roots still depend on the secret
    word through the sampled hash evaluations. -/
theorem keyFromTape_split [HashSemantics] (layout : Layout) (e : Fin (2^384)) :
    let w := splitSeed e
    let node := fun (x : Fin SeedRange) => (⟨beBytes 16 x.val,beBytes_length ..⟩ : Node)
    keyFromTape layout e = generateKey (node w.1) (node w.2.1) (node w.2.2) layout := by
  change generateKey _ _ _ _ = generateKey _ _ _ _
  have seedBase : SeedRange = 256^16 := by decide
  simp only [splitSeed,seedBase,seedWordBytes]

end Shrincs.Security
