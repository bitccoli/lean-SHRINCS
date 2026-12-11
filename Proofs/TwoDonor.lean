import Proofs.SigningQuota

namespace Shrincs.Security.ForestCoverage.TwoDonor
open DigestSpace Grinding Stateless
attribute [local irreducible] domain leaves fromBytes
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

/-- Keep the digits at the indicated rows, preserving their order. -/
def keep : List Bool → List Nat → List Nat
  | b::bs,x::xs => if b then x :: keep bs xs else keep bs xs
  | _,_ => []

def projection (mask : List Bool) (d : Digest) :=
  ((selected d).1,keep mask (selected d).2)

/-- Fill the omitted rows with any BIP leaf index. -/
def completions : List Bool → List Nat → List (List Nat)
  | [],ys => if ys.isEmpty then [[]] else []
  | true::_,[] => []
  | true::bs,y::ys => (completions bs ys).map (y :: ·)
  | false::bs,ys => leaves.flatMap fun x => (completions bs ys).map (x :: ·)

private theorem fills (bs : List Bool) (xs : List Nat) (len : bs.length = xs.length)
    (ok : ∀ x ∈ xs, x ∈ leaves) : xs ∈ completions bs (keep bs xs) := by
  induction bs generalizing xs with
  | nil => cases xs <;> simp_all [completions,keep]
  | cons b bs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have sub := ih xs (by simpa using len) (fun y hy => ok y (List.mem_cons_of_mem _ hy))
      cases b
      · exact List.mem_flatMap.mpr ⟨x,ok _ List.mem_cons_self,List.mem_map.mpr ⟨xs,sub,rfl⟩⟩
      · exact List.mem_map.mpr ⟨xs,sub,rfl⟩

private theorem fill_length (xs : List Nat) (ss : List (List Nat)) :
    (xs.flatMap fun x => ss.map (x :: ·)).length = xs.length * ss.length := by
  simp [List.length_flatMap,List.map_const']

private theorem sizes (bs : List Bool) (ys : List Nat) :
    (completions bs ys).length ≤ 8192 ^ bs.count false := by
  induction bs generalizing ys with
  | nil => cases ys <;> simp [completions]
  | cons b bs ih =>
    cases b with
    | true => cases ys <;> simp [completions,ih]
    | false =>
      have hl : leaves.length = 8192 := by unfold leaves; exact List.length_range
      rw [completions,fill_length,hl,List.count_cons_self,Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (ih ys)

def masksFor (omitted : Nat) := (draws [false,true] 10).filter (fun bs => decide (bs.count false ≤ omitted))

def masks := masksFor 5

/-- A mask discards one 13-bit index per false row, plus the 81 unused digest bits. -/
def weight (mask : List Bool) := 8192 ^ mask.count false * 2^81

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem total_weight : (masks.map weight).sum ≤ 2^154 := by decide +kernel

/-- At a quota between two and nine, cap+1 is the least number of
    matching rows forced on one donor. At higher quotas use the first row. -/
def rowCap (quota : Nat) := if quota ≤ 2 then 4 else if quota = 3 then 3 else if quota = 4 then 2 else 1

def quotaFiber (quota : Nat) := if quota ≤ 2 then 2^154 else if quota = 3 then 2^167
  else if quota = 4 then 2^179 else 2^191

theorem cap_product {n quota : Nat} (le : n ≤ quota) (few : quota < 10) :
    n * rowCap quota < 10 := by
  unfold rowCap; split <;> (try split) <;> (try split) <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem quota_weight (quota : Nat) :
    ((masksFor (9-rowCap quota)).map weight).sum ≤ quotaFiber quota := by
  unfold rowCap quotaFiber
  split <;> (try split) <;> (try split) <;> decide +kernel

theorem projected_fiber {mask} (mem : mask ∈ draws [false,true] 10) (y : Nat × List Nat) :
    domain.countP (fun x => decide (projection mask x = y)) ≤ weight mask := by
  letI : BEq (Nat × List Nat) := instBEqOfDecidableEq
  have len {n} {xs : List Bool} (h : xs ∈ draws [false,true] n) : xs.length = n := by
    induction n generalizing xs with
    | zero => simpa [draws] using h
    | succ n ih =>
      obtain ⟨_,_,ht⟩ := List.mem_flatMap.mp h
      obtain ⟨_,tail,rfl⟩ := List.mem_map.mp ht
      simp [ih tail]
  let ts := (completions mask y.2).map (y.1,·)
  have sub : domain.countP (fun x => decide (projection mask x = y)) ≤
      domain.countP (fun x => decide (selected x ∈ ts)) := by
    apply List.countP_mono_left
    intro d _ eq
    obtain ⟨site,rows⟩ := Prod.ext_iff.mp (of_decide_eq_true eq)
    apply decide_eq_true
    apply List.mem_map.mpr
    refine ⟨(selected d).2,?_,Prod.ext site.symm rfl⟩
    rw [← rows]
    apply fills _ _ ((len mem).trans (digits_length ..).symm)
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    unfold leaves
    exact List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have small : ts.length ≤ 8192^mask.count false := by simpa only [ts,List.length_map] using sizes mask y.2
  exact Nat.le_trans sub (Nat.le_trans (Probability.target_count domain selected ts _ selected_fiber)
    (Nat.mul_le_mul_right (2^81) small))

theorem mask_fiber {mask} (hm : mask ∈ masks) (y : Nat × List Nat) :
    domain.countP (fun x => decide (projection mask x = y)) ≤ weight mask :=
  projected_fiber (List.mem_filter.mp hm).1 y

private theorem all_bits (bs : List Bool) : bs ∈ draws [false,true] bs.length := by
  induction bs with
  | nil => simp [draws]
  | cons b bs ih =>
    exact List.mem_flatMap.mpr ⟨b,by cases b <;> simp,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

/-- Choose all rows supplied by the majority donor. Repeated coordinates
    may be assigned to either donor before the majority is taken. -/
theorem majority (assign : Fin 10 → Bool) :
    ∃ side, ((List.finRange 10).map fun i => assign i == side) ∈ masks := by
  let isSide := fun b : Bool => (List.finRange 10).map fun i => assign i == b
  have both (xs : List (Fin 10)) : ((xs.map fun i => assign i == true).count false) +
      ((xs.map fun i => assign i == false).count false) = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases h : assign x <;> simp [h] at * <;> omega
  have sum := both (List.finRange 10)
  simp only [List.length_finRange] at sum
  have choose : ∃ b, (isSide b).count false ≤ 5 := by
    by_cases h : (isSide true).count false ≤ 5
    · exact ⟨true,h⟩
    · exact ⟨false,by dsimp [isSide] at *; omega⟩
  obtain ⟨b,h⟩ := choose
  exact ⟨b,List.mem_filter.mpr ⟨by simpa [isSide] using all_bits (isSide b),decide_eq_true h⟩⟩

private def digit (d : Digest) (i : Fin 10) := (selected d).2[i.val]'(by
  have h : (selected d).2.length = 10 := digits_length ..
  omega)

private def row (d : Digest) (i : Fin 10) :=
  forsAddress (selectDigest d).bottom 0 (i.val*8192 + digit d i)

private theorem row_mem (d : Digest) (i : Fin 10) : row d i ∈ coordinates d :=
  List.mem_map_of_mem (List.mem_mapIdx.mpr ⟨i.val,by
    have h : (selected d).2.length = 10 := digits_length ..
    change i.val < (selected d).2.length
    omega,rfl⟩)

private theorem row_eq {d e : Digest} {i : Fin 10} (h : row d i ∈ coordinates e) :
    (selected d).1 = (selected e).1 ∧ digit d i = digit e i := by
  obtain ⟨n,hn,addr⟩ := List.mem_map.mp h
  obtain ⟨j,hj,eq⟩ := List.mem_mapIdx.mp hn
  obtain ⟨pos,role⟩ := statelessAddress_injective (congrArg (fun a : RawAddress => a.val.val) addr)
  obtain ⟨lf,_,ix⟩ := StatelessRole.forsTree.inj role
  have pt := congrArg (fun v : Position => v.index.toNat) pos
  have pl := congrArg UInt32.toNat lf
  have pn := congrArg UInt32.toNat ix
  change (_ % 2^36) % 2^64 = (_ % 2^36) % 2^64 at pt
  change (_ % 512) % 2^32 = (_ % 512) % 2^32 at pl
  constructor
  · change _ % 2^36 * 512 + _ % 512 = _ % 2^36 * 512 + _ % 512
    omega
  · change j < (selected e).2.length at hj
    change j*8192 + (selected e).2[j] = n at eq
    change n % 2^32 = (i.val*8192 + digit d i) % 2^32 at pn
    have small (x : Digest) (j : Nat) (b : j < (selected x).2.length) : (selected x).2[j] < 8192 := by
      obtain ⟨_,_,eq⟩ := List.mem_map.mp (List.getElem_mem b)
      rw [← eq]; exact Nat.mod_lt _ (by decide)
    have je := small e j hj
    have id : digit d i < 8192 := small d _ _
    have le : (selected e).2.length = 10 := digits_length ..
    obtain rfl : j = i.val := by omega
    unfold digit at *
    omega

private theorem digits_eq (d : Digest) : (List.finRange 10).map (digit d) = (selected d).2 := by
  apply List.ext_getElem
  · simp [selected]
  · intro j h k
    simp only [List.getElem_map,List.getElem_finRange,digit,Fin.val_cast]

private theorem keep_eq (js : List (Fin 10)) (sel : Fin 10 → Bool) (d e : Digest)
    (agree : ∀ i, sel i = true → digit d i = digit e i) :
    keep (js.map sel) (js.map (digit d)) = keep (js.map sel) (js.map (digit e)) := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    cases h : sel i <;> simp [keep,h,ih,agree i]

private theorem pigeon {α : Type} [DecidableEq α] (sources rows : List α)
    (covered : rows ⊆ sources) (cap : Nat) (small : sources.length*cap < rows.length) :
    ∃ a ∈ sources, cap < rows.count a := by
  have cover (xs : List α) (ok : xs ⊆ sources) :
      xs.length ≤ (sources.map (fun a => xs.count a)).sum := by
    induction xs with
    | nil => simp
    | cons y xs ih =>
      have tail := ih (fun _ h => ok (List.mem_cons_of_mem _ h))
      have mem := ok (a := y) List.mem_cons_self
      have add (ss : List α) :
          (ss.map (fun a => (y::xs).count a)).sum =
          (ss.map (fun a => xs.count a)).sum + ss.count y := by
        induction ss with
        | nil => simp
        | cons a ss ih =>
          simp only [List.map_cons,List.sum_cons,ih]
          by_cases eq : a = y <;> simp [eq,Ne.symm] <;> omega
      rw [add]
      have := List.count_pos_iff.mpr mem
      simp only [List.length_cons]; omega
  apply Classical.byContradiction
  intro h
  have upper (ss : List α) (sub : ss ⊆ sources) :
      (ss.map (fun a => rows.count a)).sum ≤ ss.length*cap := by
    induction ss with
    | nil => simp
    | cons a ss ih =>
      have top : rows.count a ≤ cap := Nat.le_of_not_gt (fun gt => h ⟨a,sub List.mem_cons_self,gt⟩)
      have rest := ih (fun _ hm => sub (List.mem_cons_of_mem _ hm))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  exact Nat.not_lt_of_ge (Nat.le_trans (cover rows covered) (upper sources (fun _ h => h))) small

variable [HashSemantics]

/-- If at most cap rows per donor cannot cover ten trees, some donor shares
    the site and at least cap+1 specific rows with the candidate. -/
theorem many_donors {pk t x o} (op : opening pk x = some o)
    (w : witness pk t x o .forestCoverage) (cap : Nat) (small : (donors pk t).length * cap < 10) :
    ∃ rec ∈ records pk t, ∃ a ∈ descriptorInputs pk x o, ∃ b ∈ descriptorInputs pk rec.triple rec.opening,
      a ≠ b ∧ (Binding.Hash16 a = Binding.Hash16 b ∨
        ∃ mask ∈ masksFor (9-cap), projection mask (evalHash a) = projection mask (evalHash b)) := by
  classical
  have shape := w.2
  split at shape <;> try contradiction
  rename_i r as hd ch
  obtain ⟨rc,f,hc,hf,rfl⟩ := sl_descriptor op ch
  let d := evalHash (outer pk rc f)
  have source (i : Fin 10) := forest_witness w hd ch _ (row_mem d i)
  let src := fun i => (source i).choose
  have data (i) := (source i).choose_spec
  have donor (i) : src i ∈ donors pk t := by
    obtain ⟨coords,h,_⟩ := (data i).2.2
    exact List.mem_filter.mpr ⟨(data i).1,by simp only [src,h,Sum.isRight]⟩
  let js := List.finRange 10
  have all : js.map src ⊆ donors pk t := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact donor i
  obtain ⟨recd,_,numerous⟩ := pigeon _ _ all cap (by simpa only [List.length_map,List.length_finRange,js] using small)
  let pick := fun i => decide (src i = recd)
  let mask := js.map pick
  have same (i) (h : pick i = true) : src i = recd := of_decide_eq_true h
  have partition (xs : List (Fin 10)) :
      (xs.map src).count recd + (xs.map pick).count false = xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => by_cases eq : src i = recd <;> simp [pick,eq] at * <;> omega
  have hm : mask ∈ masksFor (9-cap) := by
    have partitioned := partition js
    change cap < (js.map src).count recd at numerous
    have size : js.length = 10 := List.length_finRange
    exact List.mem_filter.mpr ⟨by simpa [mask,js] using all_bits mask,decide_eq_true (by dsimp only [mask]; omega)⟩
  obtain ⟨i,_,hi'⟩ := List.mem_map.mp (List.count_pos_iff.mp (Nat.zero_lt_of_lt numerous))
  have hi : pick i = true := decide_eq_true hi'
  have hs := same i hi
  obtain ⟨hr,ne,coords,co,mi⟩ := data i
  change src i ∈ _ at hr
  change ¬ sameDescriptor x o (src i) at ne
  change (src i).opening.challenge = _ at co
  rw [hs] at hr ne co
  obtain ⟨u,_,hr'⟩ := List.mem_filterMap.mp hr
  obtain ⟨_,checked,er⟩ := Option.map_eq_some_iff.mp hr'
  have opRec : opening pk recd.triple = some recd.opening := by
    rw [← er]; exact (Option.filter_eq_some_iff.mp checked).1
  obtain ⟨rr,g,hg,fg,rfl⟩ := sl_descriptor opRec co
  let e := evalHash (outer pk rr g)
  have rows (j) (hj : pick j = true) : (selected d).1 = (selected e).1 ∧ digit d j = digit e j := by
    obtain ⟨cs,hcs,inRow⟩ := (data j).2.2
    change (src j).opening.challenge = _ at hcs
    rw [same j hj,co] at hcs
    cases hcs
    exact row_eq inRow
  refine ⟨recd,hr,?_⟩
  simp only [descriptorInputs,hc,hg,hf,fg]
  by_cases eq : outer pk rc f = outer pk rr g
  · have parts := List.append_inj' (List.append_cancel_right eq)
      ((evalHash (inner pk rc f)).property.trans (evalHash (inner pk rr g)).property.symm)
    have er : rc = rr := Subtype.ext (List.append_cancel_right parts.1)
    subst rr
    refine ⟨inner pk rc f,by simp,inner pk rc g,by simp,?_,Or.inl (congrArg truncate16 (Subtype.ext parts.2))⟩
    intro sameInput
    have ef : f = g := List.append_cancel_left sameInput
    obtain ⟨ec,_,em⟩ := Binding.frame_injective (ef ▸ hf) fg
    exact ne ⟨ec,em,hc.trans hg.symm⟩
  · refine ⟨_,by simp,_,by simp,eq,Or.inr ⟨mask,hm,Prod.ext (rows i hi).1 ?_⟩⟩
    change keep mask (selected d).2 = keep mask (selected e).2
    rw [← digits_eq d,← digits_eq e]
    exact keep_eq _ _ d e fun j hj => (rows j hj).2


theorem two_donors {pk t x o} (op : opening pk x = some o)
    (w : witness pk t x o .forestCoverage) (bound : (donors pk t).length ≤ 2) :
    ∃ rec ∈ records pk t, ∃ a ∈ descriptorInputs pk x o, ∃ b ∈ descriptorInputs pk rec.triple rec.opening,
      a ≠ b ∧ (Binding.Hash16 a = Binding.Hash16 b ∨
        ∃ mask ∈ masks, projection mask (evalHash a) = projection mask (evalHash b)) :=
  many_donors op w 4 (by omega)

end Shrincs.Security.ForestCoverage.TwoDonor
