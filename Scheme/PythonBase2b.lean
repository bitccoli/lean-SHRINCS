import Scheme.PythonVerifier

namespace Shrincs.PythonBase2b

/-- Direct translation of the integer state in the pinned Python `base_2b` loop.
    The separate `index` advances even when Python reads past the input and
    substitutes zero. -/
structure State where
  index : Nat := 0
  bits : Nat := 0
  total : Nat := 0
  values : List Nat := []
  deriving Inhabited, Repr

def ceildiv8 (n : Nat) : Nat := (n + 7) / 8

theorem ceildiv8_cover (n : Nat) : n ≤ 8 * ceildiv8 n := by
  unfold ceildiv8
  omega

theorem ceildiv8_minimal (n : Nat) (positive : 0 < n) :
    8 * (ceildiv8 n - 1) < n := by
  unfold ceildiv8
  omega

def refill (bytes : Bytes) (state : State) : State :=
  { state with
    index := state.index + 1
    bits := state.bits + 8
    total := state.total * 256 + (bytes[state.index]?.getD 0).toNat }

/-- The number represented by the first `index` source bytes. Reads beyond
    the end use the zero byte, exactly as the pinned loop does. -/
def readPrefix (bytes : Bytes) (index : Nat) : Nat :=
  (List.range index).foldl (fun total i => total * 256 + (bytes[i]?.getD 0).toNat) 0

theorem readPrefix_succ (bytes : Bytes) (index : Nat) :
    readPrefix bytes (index+1) =
      readPrefix bytes index * 256 + (bytes[index]?.getD 0).toNat := by
  simp [readPrefix,List.range_succ]

theorem readPrefix_full (bytes : Bytes) :
    readPrefix bytes bytes.length = fromBytes bytes := by
  have selected : (List.range bytes.length).map (fun i => bytes[i]?.getD 0) = bytes := by
    apply List.ext_getElem
    · simp
    · intro i h _
      simp at h
      simp [h]
  calc
    readPrefix bytes bytes.length =
      ((List.range bytes.length).map (fun i => bytes[i]?.getD 0)).foldl
        (fun total byte => total * 256 + byte.toNat) 0 := by
          rw [List.foldl_map]
          rfl
    _ = fromBytes bytes := by rw [selected]; rfl

def digitsNumber (width : Nat) (values : List Nat) : Nat :=
  values.foldl (fun value digit => value * 2^width + digit) 0

theorem digitsNumber_append (width : Nat) (values : List Nat) (digit : Nat) :
    digitsNumber width (values ++ [digit]) =
      digitsNumber width values * 2^width + digit := by
  simp [digitsNumber,List.foldl_append]

private theorem snoc_induction {P : List α → Prop}
    (empty : P []) (snoc : ∀ xs x, P xs → P (xs ++ [x])) :
    ∀ xs, P xs := by
  intro xs
  have reverse (ys : List α) : P ys.reverse := by
    induction ys with
    | nil => simpa using empty
    | cons x ys ih => simpa [List.reverse_cons] using snoc ys.reverse x ih
  simpa using reverse xs.reverse

theorem digitsNumber_injective (width : Nat) (xs ys : List Nat)
    (length : xs.length = ys.length)
    (xb : ∀ x ∈ xs, x < 2^width) (yb : ∀ y ∈ ys, y < 2^width)
    (same : digitsNumber width xs = digitsNumber width ys) : xs = ys := by
  induction xs using snoc_induction generalizing ys with
  | empty => cases ys <;> simp at length ⊢
  | snoc xs x ih =>
    induction ys using snoc_induction with
    | empty => simp at length
    | snoc ys y =>
      have xBound : x < 2^width := xb x (by simp)
      have yBound : y < 2^width := yb y (by simp)
      rw [digitsNumber_append,digitsNumber_append] at same
      have digit : x = y := by
        have eq := congrArg (· % 2^width) same
        simpa [Nat.mul_add_mod,Nat.mod_eq_of_lt xBound,Nat.mod_eq_of_lt yBound] using eq
      have samePrefix : digitsNumber width xs = digitsNumber width ys := by
        rw [digit] at same
        exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide))
          (Nat.add_right_cancel same)
      have prefixEq := ih ys (by simpa using length)
        (fun z hz => xb z (by simp [hz])) (fun z hz => yb z (by simp [hz])) samePrefix
      simp [prefixEq,digit]

def Accumulator (bytes : Bytes) (width : Nat) (state : State) : Prop :=
  readPrefix bytes state.index =
    digitsNumber width state.values * 2^state.bits + state.total

theorem refill_accumulator (bytes : Bytes) (width : Nat) (state : State)
    (invariant : Accumulator bytes width state) :
    Accumulator bytes width (refill bytes state) := by
  unfold Accumulator at invariant ⊢
  simp only [refill]
  rw [readPrefix_succ,invariant]
  rw [show 2^(state.bits+8) = 2^state.bits * 256 by simp [Nat.pow_add]]
  simp [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem refill_total_bound (bytes : Bytes) (state : State)
    (bound : state.total < 2^state.bits) :
    (refill bytes state).total < 2^(refill bytes state).bits := by
  have byteBound : (bytes[state.index]?.getD 0).toNat < 256 := UInt8.toNat_lt _
  simp only [refill]
  rw [show 2^(state.bits+8) = 2^state.bits * 256 by simp [Nat.pow_add]]
  omega

theorem refill_many_total_bound (bytes : Bytes) (count : Nat) (state : State)
    (bound : state.total < 2^state.bits) :
    let filled := (List.range count).foldl (fun s _ => refill bytes s) state
    filled.total < 2^filled.bits := by
  induction count with
  | zero => simpa using bound
  | succ count ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact refill_total_bound bytes _ ih

theorem refill_many_accumulator (bytes : Bytes) (width count : Nat) (state : State)
    (invariant : Accumulator bytes width state) :
    Accumulator bytes width
      ((List.range count).foldl (fun s _ => refill bytes s) state) := by
  induction count with
  | zero => simpa using invariant
  | succ count ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact refill_accumulator bytes width _ ih

theorem emit_accumulator (bytes : Bytes) (width : Nat) (filled : State)
    (enough : width ≤ filled.bits) (invariant : Accumulator bytes width filled) :
    readPrefix bytes filled.index =
      digitsNumber width (filled.values ++ [filled.total >>> (filled.bits-width)]) *
        2^(filled.bits-width) + filled.total % 2^(filled.bits-width) := by
  let remaining := filled.bits-width
  have split : filled.bits = width+remaining := by dsimp [remaining]; omega
  rw [invariant,split,digitsNumber_append,Nat.pow_add,Nat.shiftRight_eq_div_pow]
  simp only [Nat.add_sub_cancel_left,Nat.add_mul,Nat.mul_assoc]
  have division : filled.total =
      (filled.total / 2^remaining) * 2^remaining + filled.total % 2^remaining :=
    by simpa [Nat.mul_comm] using (Nat.div_add_mod filled.total (2^remaining)).symm
  omega

theorem refill_bits (bytes : Bytes) (state : State) :
    (refill bytes state).bits = state.bits + 8 := rfl

theorem refill_many_bits (bytes : Bytes) (count : Nat) (state : State) :
    ((List.range count).foldl (fun s _ => refill bytes s) state).bits = state.bits + 8 * count := by
  induction count with
  | zero => simp
  | succ count ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,refill_bits,ih]
    omega

theorem refill_many_index (bytes : Bytes) (count : Nat) (state : State) :
    ((List.range count).foldl (fun s _ => refill bytes s) state).index = state.index + count := by
  induction count with
  | zero => simp
  | succ count ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [show (refill bytes ((List.range count).foldl (fun s _ => refill bytes s) state)).index =
      ((List.range count).foldl (fun s _ => refill bytes s) state).index + 1 from rfl,ih]
    omega

def step (bytes : Bytes) (width : Nat) (state : State) : State := Id.run do
  let needed := if width > state.bits then width - state.bits else 0
  let filled := (List.range (ceildiv8 needed)).foldl (fun s _ => refill bytes s) state
  let remaining := filled.bits - width
  return { filled with
    bits := remaining
    total := filled.total % 2^remaining
    values := filled.values ++ [filled.total >>> remaining] }

/-- The Python refill count always supplies enough bits for the subtraction
    that follows it, including when the source has been exhausted. -/
theorem step_fills_width (_bytes : Bytes) (width : Nat) (state : State) :
    width ≤ state.bits + 8 * ceildiv8 (width - state.bits) := by
  have cover := ceildiv8_cover (width - state.bits)
  omega

/-- Every completed source-loop step leaves fewer than eight pending bits,
    provided the previous step did. This is the invariant needed to reason
    about subsequent byte refills. -/
theorem step_bits_lt_eight (bytes : Bytes) (width : Nat) (state : State)
    (small : state.bits < 8) : (step bytes width state).bits < 8 := by
  by_cases h : state.bits < width
  · have cover := ceildiv8_cover (width - state.bits)
    have near : 8 * ceildiv8 (width - state.bits) < width - state.bits + 8 := by
      unfold ceildiv8
      omega
    simp only [step,refill_many_bits,pure,Id.run]
    rw [ite_eq_left (by omega : width > state.bits)]
    omega
  · simp only [step,refill_many_bits,pure,Id.run]
    rw [ite_eq_right (by omega : ¬ width > state.bits)]
    simp [ceildiv8]
    omega

/-- The accumulator always contains only the pending low bits after an
    output, which is the numeric invariant used by the Python loop. -/
theorem step_total_bound (bytes : Bytes) (width : Nat) (state : State) :
    (step bytes width state).total < 2^(step bytes width state).bits := by
  simp only [step,pure,Id.run]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem refill_many_values (bytes : Bytes) (count : Nat) (state : State) :
    ((List.range count).foldl (fun s _ => refill bytes s) state).values = state.values := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change ((List.range count).foldl (fun s _ => refill bytes s) state).values = state.values
    exact ih

theorem step_accumulator (bytes : Bytes) (width : Nat) (state : State)
    (invariant : Accumulator bytes width state) :
    Accumulator bytes width (step bytes width state) := by
  have needed : (if width > state.bits then width - state.bits else 0) = width - state.bits := by
    by_cases h : width > state.bits
    · simp [h]
    · have le : width ≤ state.bits := by omega
      simp [h,Nat.sub_eq_zero_of_le le]
  let filled := (List.range (ceildiv8 (width - state.bits))).foldl
    (fun s _ => refill bytes s) state
  have filledInvariant : Accumulator bytes width filled :=
    refill_many_accumulator bytes width _ state invariant
  have filledEnough : width ≤ filled.bits := by
    rw [show filled.bits = state.bits + 8*ceildiv8 (width-state.bits) from
      refill_many_bits bytes _ state]
    exact step_fills_width bytes width state
  have sameValues : filled.values = state.values := refill_many_values bytes _ state
  unfold Accumulator
  simp only [step,needed,pure,Id.run]
  exact emit_accumulator bytes width filled filledEnough filledInvariant

theorem step_new_digit_bound (bytes : Bytes) (width : Nat) (state : State)
    (bound : state.total < 2^state.bits) :
    let filled := (List.range (ceildiv8 (width-state.bits))).foldl
      (fun s _ => refill bytes s) state
    filled.total >>> (filled.bits-width) < 2^width := by
  let filled := (List.range (ceildiv8 (width-state.bits))).foldl
    (fun s _ => refill bytes s) state
  have filledBound : filled.total < 2^filled.bits :=
    refill_many_total_bound bytes _ state bound
  have filledBits : filled.bits = state.bits + 8*ceildiv8 (width-state.bits) :=
    refill_many_bits bytes _ state
  have enough : width ≤ filled.bits := by rw [filledBits]; exact step_fills_width bytes width state
  have split : filled.bits = width + (filled.bits-width) := by omega
  dsimp only
  rw [Nat.shiftRight_eq_div_pow]
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
  rw [split,Nat.pow_add] at filledBound
  simpa [Nat.mul_comm] using filledBound

theorem step_values_bounded (bytes : Bytes) (width : Nat) (state : State)
    (totalBound : state.total < 2^state.bits)
    (old : ∀ d ∈ state.values, d < 2^width) :
    ∀ d ∈ (step bytes width state).values, d < 2^width := by
  have needed : (if width > state.bits then width - state.bits else 0) = width-state.bits := by
    by_cases h : width > state.bits
    · simp [h]
    · have le : width ≤ state.bits := by omega
      simp [h,Nat.sub_eq_zero_of_le le]
  let filled := (List.range (ceildiv8 (width-state.bits))).foldl
    (fun s _ => refill bytes s) state
  have sameValues : filled.values = state.values := refill_many_values bytes _ state
  have digit := step_new_digit_bound bytes width state totalBound
  simp only [step,needed,pure,Id.run]
  intro d hd
  rcases List.mem_append.mp hd with prior | new
  · exact old d (sameValues ▸ prior)
  · have eq := List.mem_singleton.mp new
    subst d
    exact digit

/-- Source shaped translation of `base_2b`, for positive width and count. -/
def run (bytes : Bytes) (width count : Nat) : List Nat :=
  ((List.range count).foldl (fun state _ => step bytes width state) {}).values

theorem step_adds_one (bytes : Bytes) (width : Nat) (state : State) :
    (step bytes width state).values.length = state.values.length + 1 := by
  have fills (n : Nat) (s : State) :
      ((List.range n).foldl (fun s _ => refill bytes s) s).values = s.values := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (refill bytes ((List.range n).foldl (fun s _ => refill bytes s) s)).values = s.values
      simpa [refill] using ih s
  simp [step, List.length_append, fills]

theorem run_pending_lt_eight (bytes : Bytes) (width count : Nat) :
    (((List.range count).foldl (fun s _ => step bytes width s) {}).bits) < 8 := by
  induction count with
  | zero => simp
  | succ count ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact step_bits_lt_eight bytes width _ ih

theorem run_total_bound (bytes : Bytes) (width count : Nat) :
    let state := (List.range count).foldl (fun s _ => step bytes width s) ({} : State)
    state.total < 2^state.bits := by
  induction count with
  | zero => simp
  | succ count ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact step_total_bound bytes width _

theorem run_values_bounded (bytes : Bytes) (width count : Nat) :
    let state := (List.range count).foldl (fun s _ => step bytes width s) ({} : State)
    ∀ d ∈ state.values, d < 2^width := by
  induction count with
  | zero => simp
  | succ count ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact step_values_bounded bytes width _ (run_total_bound bytes width count) ih

theorem run_accumulator (bytes : Bytes) (width count : Nat) :
    Accumulator bytes width
      ((List.range count).foldl (fun s _ => step bytes width s) ({} : State)) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact step_accumulator bytes width _ ih

/-- Two 4-bit source-loop iterations consume exactly one byte. This includes
    the Python zero-padding behavior when the index is past the input. -/
theorem step_four_pair (bytes : Bytes) (index : Nat) (values : List Nat) :
    step bytes 4 (step bytes 4 ⟨index,0,0,values⟩) =
      ⟨index+1,0,0,values ++
        [((bytes[index]?.getD 0).toNat)/16,((bytes[index]?.getD 0).toNat)%16]⟩ := by
  simp [step,ceildiv8,refill,Nat.shiftRight_eq_div_pow,List.append_assoc,Nat.mod_one]

theorem fold_four_pairs (bytes : Bytes) (count : Nat) :
    (List.range (2*count)).foldl (fun state _ => step bytes 4 state) {} =
      ⟨count,0,0,(List.range count).flatMap (fun i =>
        [((bytes[i]?.getD 0).toNat)/16,((bytes[i]?.getD 0).toNat)%16])⟩ := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have twice : 2*(n+1) = (2*n+1)+1 := by omega
    rw [twice,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    rw [step_four_pair]
    simp [List.range_succ,List.flatMap_append]

theorem run_four (bytes : Bytes) (count : Nat) :
    run bytes 4 (2*count) =
      (List.range count).flatMap (fun i =>
        [((bytes[i]?.getD 0).toNat)/16,((bytes[i]?.getD 0).toNat)%16]) := by
  unfold run
  rw [fold_four_pairs]

theorem run_four_bytes (bytes : Bytes) :
    run bytes 4 (2*bytes.length) =
      bytes.flatMap (fun b => [b.toNat/16,b.toNat%16]) := by
  rw [run_four]
  have selected : (List.range bytes.length).map (fun i => bytes[i]?.getD 0) = bytes := by
    apply List.ext_getElem
    · simp
    · intro i h _
      simp at h
      simp [h]
  calc
    (List.range bytes.length).flatMap (fun i =>
        [((bytes[i]?.getD 0).toNat)/16,((bytes[i]?.getD 0).toNat)%16]) =
      ((List.range bytes.length).map (fun i => bytes[i]?.getD 0)).flatMap
        (fun b => [b.toNat/16,b.toNat%16]) := by rw [List.flatMap_map]
    _ = bytes.flatMap (fun b => [b.toNat/16,b.toNat%16]) := by rw [selected]

/-- This is the 32-digit WOTS+C and WOTS-TW message case used by the pinned
    verifier. -/
theorem run_four_node (word : Node) :
    run word.val 4 32 =
      word.val.flatMap (fun b => [b.toNat/16,b.toNat%16]) := by
  simpa [word.property] using run_four_bytes word.val

def shapeStep (width : Nat) (shape : Nat × Nat) : Nat × Nat :=
  let count := ceildiv8 (width - shape.2)
  (shape.1 + count,shape.2 + 8*count - width)

theorem step_shape (bytes : Bytes) (width : Nat) (state : State) :
    ((step bytes width state).index,(step bytes width state).bits) =
      shapeStep width (state.index,state.bits) := by
  unfold shapeStep
  simp only [step,refill_many_bits,refill_many_index,pure,Id.run]
  by_cases h : width > state.bits
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have sub : width - state.bits = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [sub]

private theorem fold_shape (bytes : Bytes) (width count : Nat) (state : State) :
    let result := (List.range count).foldl (fun s _ => step bytes width s) state
    (result.index,result.bits) =
      (List.range count).foldl (fun shape _ => shapeStep width shape)
        (state.index,state.bits) := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [step_shape,ih]

/-- The 13-bit, ten-output FORS selector consumes seventeen bytes and leaves
    six bits in the accumulator. The source loop reads the trailing six bits
    even though the verifier does not use them. -/
theorem run_thirteen_shape (bytes : Bytes) :
    let state := (List.range 10).foldl (fun s _ => step bytes 13 s) ({} : State)
    state.index = 17 ∧ state.bits = 6 := by
  have shape := fold_shape bytes 13 10 {}
  dsimp only at shape ⊢
  have result : (List.range 10).foldl (fun shape _ => shapeStep 13 shape) (0,0) = (17,6) := by
    decide
  rw [result] at shape
  exact ⟨congrArg Prod.fst shape,congrArg Prod.snd shape⟩

/-- The ten 13-bit source-loop digits represent exactly the leading 130 bits
    of a 17-byte digest, independent of all byte values. -/
theorem run_thirteen_value (bytes : Bytes) (length : bytes.length = 17) :
    digitsNumber 13 (run bytes 13 10) = fromBytes bytes / 64 := by
  let state := (List.range 10).foldl (fun s _ => step bytes 13 s) ({} : State)
  have shape := run_thirteen_shape bytes
  have acc := run_accumulator bytes 13 10
  have bound := run_total_bound bytes 13 10
  change state.index = 17 ∧ state.bits = 6 at shape
  change Accumulator bytes 13 state at acc
  change state.total < 2^state.bits at bound
  unfold Accumulator at acc
  rw [shape.1,← length,readPrefix_full,shape.2] at acc
  rw [shape.2] at bound
  change state.total < 64 at bound
  change digitsNumber 13 state.values = fromBytes bytes / 64
  omega

theorem run_thirteen_first (bytes : Bytes) :
    run bytes 13 1 =
      [((bytes[0]?.getD 0).toNat * 256 + (bytes[1]?.getD 0).toNat) / 8] := by
  simp only [run,show List.range 1 = [0] by decide,List.foldl_cons,List.foldl_nil]
  simp [step,refill,ceildiv8,show List.range 2 = [0,1] by decide,
    Nat.shiftRight_eq_div_pow]

private theorem fold_length (bytes : Bytes) (width count : Nat) (state : State) :
    ((List.range count).foldl (fun state _ => step bytes width state) state).values.length =
      state.values.length + count := by
  induction count with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [step_adds_one, ih]
    omega

theorem run_length (bytes : Bytes) (width count : Nat) :
    (run bytes width count).length = count := by
  simpa [run] using fold_length bytes width count {}

theorem run_succ_take (bytes : Bytes) (width count : Nat) :
    (run bytes width (count+1)).take count = run bytes width count := by
  let state := (List.range count).foldl (fun s _ => step bytes width s) ({} : State)
  have length : state.values.length = count := by
    simpa [state] using fold_length bytes width count {}
  have values : (step bytes width state).values =
      state.values ++ [((List.range (ceildiv8 (width-state.bits))).foldl
        (fun s _ => refill bytes s) state).total >>>
          (((List.range (ceildiv8 (width-state.bits))).foldl
            (fun s _ => refill bytes s) state).bits-width)] := by
    have needed : (if width > state.bits then width-state.bits else 0) = width-state.bits := by
      by_cases h : width > state.bits
      · simp [h]
      · have le : width ≤ state.bits := by omega
        simp [h,Nat.sub_eq_zero_of_le le]
    simp only [step,needed,pure,Id.run]
    rw [refill_many_values]
  unfold run
  rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change (step bytes width state).values.take count = state.values
  rw [values]
  simp [length]

end Shrincs.PythonBase2b
