import Proofs.KeygenAddresses
import Proofs.NoHitOperand

namespace Shrincs.Security
open WotsC

variable [HashSemantics]

private theorem walk_site {seed k c j v n a}
    (mem : a ∈ walkInputs seed k c j v n) :
    ∃ t, j ≤ t ∧ t < j+n ∧ ∃ x, a = stepInput seed k c t x := by
  induction n generalizing j v with
  | zero => simp [walkInputs] at mem
  | succ n ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨j,Nat.le_refl _,by omega,v,rfl⟩
    · obtain ⟨t,lo,hi,x,eq⟩ := ih tail
      exact ⟨t,by omega,by omega,x,eq⟩

private theorem suffix_site {seed k c ds vs a}
    (bounded : ∀ d ∈ ds, d ≤ 15)
    (mem : a ∈ chainInputs seed k c ds vs) :
    ∃ i d j, ds[i]? = some d ∧ d ≤ j ∧ j < 15 ∧ ∃ x, a = stepInput seed k (c+i) j x := by
  induction ds generalizing c vs with
  | nil => simp [chainInputs] at mem
  | cons d ds ih =>
    cases vs with
    | nil => simp [chainInputs] at mem
    | cons v vs =>
      rcases List.mem_append.mp mem with head | tail
      · obtain ⟨j,lo,hi,x,eq⟩ := walk_site head
        have hd := bounded d List.mem_cons_self
        unfold remaining at hi
        exact ⟨0,d,j,rfl,lo,by omega,x,by simpa using eq⟩
      · obtain ⟨i,g,j,m,lo,hi,x,eq⟩ := ih (fun d h => bounded d (List.mem_cons_of_mem _ h)) tail
        exact ⟨i+1,g,j,by simpa using m,lo,hi,x,by simpa [Nat.add_assoc,Nat.add_comm 1] using eq⟩

/-- Every public WOTS+C suffix call for a stateful leaf retains that leaf's
    position in its compressed address, irrespective of chain payload. -/
theorem stateful_suffix_address {seed : Node} {p : Position}
    {ds : List Nat} {vs : List Node} {a : Bytes}
    (bounded : ∀ d ∈ ds, d ≤ 15)
    (member : a ∈ chainInputs seed (.sf p) 0 ds vs) :
    ∃ (chain step : Nat), Work.inputAddress a =
      addressBytes p (.chain chain.toUInt32 step.toUInt32) := by
  obtain ⟨i,_,j,_,_,_,x,eq⟩ := suffix_site bounded member
  refine ⟨i,j,?_⟩
  rw [eq]
  change Work.inputAddress (paddedSeed seed ++
    addressBytes p (.chain (0+i).toUInt32 j.toUInt32) ++ x.val) = _
  simpa using Work.padded_address seed p (.chain i.toUInt32 j.toUInt32) x.val

omit [HashSemantics] in
private theorem stateful_coordinates {seed p c j x c' j' x'}
    (eq : stepInput seed (.sf p) c j x = stepInput seed (.sf p) c' j' x')
    (c₁ : c < 32) (c₂ : c' < 32) (j₁ : j < 15) (j₂ : j' < 15) : c = c' ∧ j = j' := by
  have ea := congrArg Work.inputAddress eq
  change Work.inputAddress (paddedSeed seed ++ addressBytes p (.chain c.toUInt32 j.toUInt32) ++ x.val) =
    Work.inputAddress (paddedSeed seed ++ addressBytes p (.chain c'.toUInt32 j'.toUInt32) ++ x'.val) at ea
  rw [Work.padded_address,Work.padded_address] at ea
  have ⟨chains,steps⟩ := StatefulRole.chain.inj (statefulAddress_injective ea).2
  have nc := congrArg UInt32.toNat chains
  have nj := congrArg UInt32.toNat steps
  exact ⟨by simpa [Nat.mod_eq_of_lt (show c < 2^32 by omega),Nat.mod_eq_of_lt (show c' < 2^32 by omega)] using nc,
    by simpa [Nat.mod_eq_of_lt (show j < 2^32 by omega),Nat.mod_eq_of_lt (show j' < 2^32 by omega)] using nj⟩

omit [HashSemantics] in
private theorem stateful_address_coordinates {p : Position} {c j c' j' : Nat}
    (eq : addressBytes p (.chain c.toUInt32 j.toUInt32) =
      addressBytes p (.chain c'.toUInt32 j'.toUInt32))
    (c₁ : c < 32) (c₂ : c' < 32) (j₁ : j < 15) (j₂ : j' < 15) :
    c = c' ∧ j = j' := by
  have ⟨chains,steps⟩ := StatefulRole.chain.inj (statefulAddress_injective eq).2
  have nc := congrArg UInt32.toNat chains
  have nj := congrArg UInt32.toNat steps
  exact ⟨by simpa [Nat.mod_eq_of_lt (show c < 2^32 by omega),
      Nat.mod_eq_of_lt (show c' < 2^32 by omega)] using nc,
    by simpa [Nat.mod_eq_of_lt (show j < 2^32 by omega),
      Nat.mod_eq_of_lt (show j' < 2^32 by omega)] using nj⟩

/-- A stateful signature's public WOTS-C replay starts at its disclosed
    digit. It cannot release the input to the preceding step in any chain
    of that same signature. This excludes the same-opening suffix from the
    previously released branch of the no-hit decomposition. -/
theorem predecessor_not_released_by_suffix {seed p ds vs input y}
    (size : (ds : List Nat).length = 32)
    (bounded : ∀ d ∈ ds, d ≤ 15)
    (producer : Before seed (.sf p) 0 ds vs input y) :
    input ∉ chainInputs seed (.sf p) 0 ds vs := by
  rintro replay
  obtain ⟨i,j,x,di,_,eq⟩ := producer
  obtain ⟨i',d,j',get',lower,high,x',eq'⟩ := suffix_site bounded replay
  have ilt := (List.getElem?_eq_some_iff.mp di).1
  have ilt' := (List.getElem?_eq_some_iff.mp get').1
  have upper := bounded (j+1) (List.mem_iff_getElem?.mpr ⟨i,di⟩)
  obtain ⟨ic,jc⟩ := stateful_coordinates (eq.symm.trans eq')
    (by omega) (by omega) (by omega) high
  have same : i = i' := by omega
  subst i'
  have digit := Option.some.inj (di.symm.trans get')
  omega

/-- Every step strictly before the disclosed digit is absent from the
    public verification suffix of that same WOTS+C signature. This covers
    hidden predecessors earlier than the immediately preceding step. -/
theorem prior_step_not_released_by_suffix
    {seed p ds vs c j d x}
    (size : (ds : List Nat).length = 32)
    (bounded : ∀ v ∈ ds, v ≤ 15)
    (digit : ds[c]? = some d)
    (early : j < d) (small : j < 15) :
    stepInput seed (.sf p) c j x ∉ chainInputs seed (.sf p) 0 ds vs := by
  intro replay
  obtain ⟨i',d',j',get',lower,high,x',equal⟩ :=
    suffix_site bounded replay
  have cSmall : c < 32 := by
    have := (List.getElem?_eq_some_iff.mp digit).1
    omega
  have iSmall : i' < 32 := by
    have := (List.getElem?_eq_some_iff.mp get').1
    omega
  simp only [Nat.zero_add] at equal
  obtain ⟨sameChain,sameStep⟩ := stateful_coordinates equal
    cSmall iSmall small high
  have sameDigit : d = d' := by
    rw [sameChain] at digit
    exact Option.some.inj (digit.symm.trans get')
  omega

/-- A cache input at any WOTS+C step address before the disclosed digit is
    absent from the same signature's public suffix, regardless of its
    predecessor payload. This is stable under resampling a hidden draw. -/
theorem prior_step_address_not_released_by_suffix
    {seed : Node} {p : Position} {ds : List Nat} {vs : List Node}
    {c j d : Nat} {a : Bytes}
    (size : (ds : List Nat).length = 32)
    (bounded : ∀ v ∈ ds, v ≤ 15)
    (digit : ds[c]? = some d)
    (early : j < d) (small : j < 15)
    (address : Work.inputAddress a =
      addressBytes p (.chain c.toUInt32 j.toUInt32)) :
    a ∉ chainInputs seed (.sf p) 0 ds vs := by
  intro replay
  obtain ⟨i',d',j',get',lower,high,x',equal⟩ :=
    suffix_site bounded replay
  have cSmall : c < 32 := by
    have := (List.getElem?_eq_some_iff.mp digit).1
    omega
  have iSmall : i' < 32 := by
    have := (List.getElem?_eq_some_iff.mp get').1
    omega
  have actualAddress : Work.inputAddress a =
      addressBytes p (.chain i'.toUInt32 j'.toUInt32) := by
    rw [equal]
    change Work.inputAddress (paddedSeed seed ++
      addressBytes p (.chain (0+i').toUInt32 j'.toUInt32) ++ x'.val) = _
    rw [Work.padded_address]
    simp
  obtain ⟨sameChain,sameStep⟩ := stateful_address_coordinates
    (address.symm.trans actualAddress) cSmall iSmall small high
  have sameDigit : d = d' := by
    rw [sameChain] at digit
    exact Option.some.inj (digit.symm.trans get')
  omega

/-- If a different stateful opening reveals a predecessor, it must start
    strictly earlier in that chain than the opening whose disclosed value is
    the predecessor's target. The two signatures may have different chain
    values, so this statement uses only serialized address coordinates. -/
theorem predecessor_released_by_other_suffix {seed p ds vs es ws input y}
    (size : (ds : List Nat).length = 32)
    (otherSize : (es : List Nat).length = 32)
    (targetBound : ∀ d ∈ ds, d ≤ 15)
    (bounded : ∀ d ∈ es, d ≤ 15)
    (producer : Before seed (.sf p) 0 ds vs input y)
    (replay : input ∈ chainInputs seed (.sf p) 0 es ws) :
    ∃ (i j d : Nat), ds[i]? = some (j+1) ∧ es[i]? = some d ∧ d < j+1 := by
  obtain ⟨i,j,x,di,_,eq⟩ := producer
  obtain ⟨i',d,j',get',lower,high,x',eq'⟩ := suffix_site bounded replay
  have ilt := (List.getElem?_eq_some_iff.mp di).1
  have ilt' := (List.getElem?_eq_some_iff.mp get').1
  have targetUpper := targetBound (j+1) (List.mem_iff_getElem?.mpr ⟨i,di⟩)
  have upper := bounded d (List.mem_iff_getElem?.mpr ⟨i',get'⟩)
  obtain ⟨ic,_⟩ := stateful_coordinates (eq.symm.trans eq')
    (by omega) (by omega) (by omega) high
  have same : i = i' := by omega
  subst i'
  exact ⟨i,j,d,di,get',by omega⟩

end Shrincs.Security
