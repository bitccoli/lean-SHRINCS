import Proofs.OpeningSources
import Proofs.SampledOracle

namespace Shrincs.Security.ForestCoverage

variable [HashSemantics]
open Stateless Grinding

/-- Each row describes the locally covered leaves of a single FORS tree at
    this site. A leaf disclosed repeatedly counts once. -/
def accepts : List (Nat → Bool) → List Nat → Bool
  | [],[] => true
  | p::ps,x::xs => p x && accepts ps xs
  | _,_ => false

omit [HashSemantics] in
private theorem weighted (xs : List α) (p : α → Bool) (n : Nat) :
    (xs.map (fun x => if p x then n else 0)).sum = xs.countP p*n := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h,ih,Nat.succ_mul,Nat.add_comm]

omit [HashSemantics] in
theorem count_rows (domain : List Nat) (rows : List (Nat → Bool)) :
    (draws domain rows.length).countP (accepts rows) =
      (rows.map (fun p => domain.countP p)).prod := by
  induction rows with
  | nil => simp [draws,accepts]
  | cons p ps ih =>
    simp only [List.length_cons,draws,List.countP_flatMap,List.map_cons,List.prod_cons]
    rw [← ih,← weighted]
    congr 1
    apply List.map_congr_left
    intro x _
    cases hx : p x <;> simp [Function.comp_def,List.countP_map,accepts,hx]

def sites := List.range (2^45)
def leaves := List.range 8192

/-- Uniform BIP selection experiment with one 45-bit site and ten 13-bit
    local indices. The discarded digest bits do not enter the experiment. -/
def selections := sites.flatMap fun s => (draws leaves 10).map (s,·)

attribute [local irreducible] sites leaves draws

omit [HashSemantics] in
theorem selection_count : selections.length = 2^175 := by
  simp [selections,List.length_flatMap,List.map_const',draws_length]
  simp [sites,leaves]

omit [HashSemantics] in
theorem fixed_history (rows : Nat → List (Nat → Bool)) (len : ∀ s, (rows s).length = 10) :
    selections.countP (fun (s,xs) => accepts (rows s) xs) =
      (sites.map fun s => ((rows s).map fun p => leaves.countP p).prod).sum := by
  have general (ss ls : List Nat) (n : Nat) (size : ∀ s, (rows s).length = n) :
      (ss.flatMap fun s => (draws ls n).map (s,·)).countP (fun (s,xs) => accepts (rows s) xs) =
        (ss.map fun s => ((rows s).map fun p => ls.countP p).prod).sum := by
    rw [List.countP_flatMap]
    congr 1
    apply List.map_congr_left
    intro s _
    simpa only [Function.comp_def,List.countP_map,size] using count_rows ls (rows s)
  exact general sites leaves 10 len

def rowsAt (published : List RawAddress) (site : Site) (start : Nat) : Nat → List (Nat → Bool)
  | 0 => []
  | n+1 => (fun localIndex => decide (forsAddress site 0 (start*8192+localIndex) ∈ published)) ::
      rowsAt published site (start+1) n

omit [HashSemantics] in
@[simp] theorem rows_length (published site start n) : (rowsAt published site start n).length = n := by
  induction n generalizing start <;> simp [rowsAt, *]

omit [HashSemantics] in
theorem rows_iff (published site start ds) : accepts (rowsAt published site start ds.length) ds = true ↔
    ∀ a ∈ ds.mapIdx (fun j v => forsAddress site 0 ((start+j)*8192+v)), a ∈ published := by
  induction ds generalizing start with
  | nil => simp [rowsAt,accepts]
  | cons x xs ih =>
    simp only [List.length_cons,rowsAt,accepts,Bool.and_eq_true,decide_eq_true_eq,ih,List.mapIdx_cons,
      Nat.add_zero,List.forall_mem_cons,Nat.add_assoc,Nat.add_comm 1]

def published (pk : StatefulPublicKey) (t : Transcript) : List RawAddress :=
  (records pk t).flatMap fun rec => match rec.opening.challenge with | .inl _ => [] | .inr addrs => addrs

omit [HashSemantics] in
/-- The indexed address is less than 8192 only in tree zero. -/
private theorem first_local (d : Digest) (i : Nat) (hi : i ∈ (selectDigest d).indices)
    (small : i < 8192) : i = (selectDigest d).indices.headD 0 := by
  let ds := digits (fromBytes (d.val.take 17) >>> 6) 13 10
  change i ∈ ds.mapIdx (fun j v => j*8192+v) at hi
  obtain ⟨j,hj,eq⟩ := List.mem_mapIdx.mp hi
  have zero : j = 0 := by omega
  subst j
  cases h : ds with
  | nil => simp [h] at hj
  | cons a as =>
    change i = (ds.mapIdx _).headD 0
    simp_all [List.mapIdx_cons]

omit [HashSemantics] in
private theorem index_bounds (d : Digest) :
    (selectDigest d).indices.headD 0 < 8192 ∧
    ∀ i ∈ (selectDigest d).indices, i < 81920 := by
  let ds := digits (fromBytes (d.val.take 17) >>> 6) 13 10
  have digit (v) (hv : v ∈ ds) : v < 8192 := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact Nat.mod_lt _ (by decide)
  have len : ds.length = 10 := digits_length ..
  change (ds.mapIdx (fun j v => j*8192+v)).headD 0 < 8192 ∧ ∀ i ∈ ds.mapIdx (fun j v => j*8192+v), i < 81920
  constructor
  · cases h : ds with
    | nil => simp
    | cons x xs => simpa [List.mapIdx_cons] using digit x (by simp [h])
  · intro i hi
    obtain ⟨j,hj,eq⟩ := List.mem_mapIdx.mp hi
    have := digit _ (List.getElem_mem hj)
    omega

def coordinates (d : Digest) := (selectDigest d).indices.map (forsAddress (selectDigest d).bottom 0)
def firstAddress (d : Digest) := forsAddress (selectDigest d).bottom 0 ((selectDigest d).indices.headD 0)

omit [HashSemantics] in
theorem first_mem (d : Digest) : firstAddress d ∈ coordinates d := by
  apply List.mem_map_of_mem
  have len : (selectDigest d).indices.length = 10 := by simp [selectDigest]
  cases h : (selectDigest d).indices <;> simp_all

omit [HashSemantics] in
theorem covered_first {d e : Digest} (covered : firstAddress d ∈ coordinates e) :
    firstAddress d = firstAddress e := by
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp covered
  have same := congrArg (fun a : RawAddress => a.val.val) eq
  have role := (statelessAddress_injective same).2
  have hx := (StatelessRole.forsTree.inj role).2.2
  have val := congrArg UInt32.toNat hx
  have small := (index_bounds d).1
  have rng := (index_bounds e).2 _ hi
  change i % 2^32 = (selectDigest d).indices.headD 0 % 2^32 at val
  have first := first_local e i hi (by omega)
  exact eq.symm.trans (congrArg (forsAddress (selectDigest e).bottom 0) first)

/-- Same-input H_msg replay by a different descriptor already supplies
    a full-width collision at the inner SHA invocation. -/
theorem sl_descriptor {pk x o as} (op : opening pk x = some o) (ch : o.challenge = .inr as) :
    ∃ r f, o.header = .sl r ∧ boundMessage x.context pk.sfRoot x.message = .ok f ∧
      as = coordinates (evalHash (outer pk r f)) := by
  cases dec : decodeSignature x.signature with
  | none => simp [opening,dec] at op
  | some sig =>
    cases sig with
    | stateful s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at op
      obtain ⟨_,_,_,_,_,_,eq⟩ := op
      cases eq; cases ch
    | stateless s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at op
      obtain ⟨f,hf,eq⟩ := op
      cases eq; cases ch
      exact ⟨_,_,rfl,by cases h : boundMessage x.context pk.sfRoot x.message <;> simp_all [Except.toOption],rfl⟩

theorem covered_rows {pk t x o} (op : opening pk x = some o) (w : witness pk t x o .forestCoverage) :
    ∃ r f, let d := evalHash (outer pk r f)
      o.header = .sl r ∧ boundMessage x.context pk.sfRoot x.message = .ok f ∧
      accepts (rowsAt (published pk t) (selectDigest d).bottom 0 10)
        (digits (fromBytes (d.val.take 17) >>> 6) 13 10) = true := by
  have shape := w.2
  split at shape <;> try contradiction
  rename_i r as hd ch
  obtain ⟨rc,f,hc,hf,rfl⟩ := sl_descriptor op ch
  refine ⟨rc,f,hc,hf,?_⟩
  let d := evalHash (outer pk rc f)
  let ds := digits (fromBytes (d.val.take 17) >>> 6) 13 10
  have len : ds.length = 10 := digits_length ..
  change accepts (rowsAt _ _ _ _) ds = true
  rw [← len,rows_iff]
  intro a ha
  have mem : a ∈ coordinates d := by
    simpa only [coordinates,selectDigest,List.mapIdx_eq_zipIdx_map,List.map_map,Nat.zero_add,ds,Function.comp_def] using ha
  obtain ⟨rec,hr,_,coords,co,seen⟩ := forest_witness w hd ch a mem
  exact List.mem_flatMap.mpr ⟨rec,hr,by simpa only [co] using seen⟩

/-- Coverage implies a pair of distinct queried inputs with equal 128-bit
    prefixes or equal site and first FORS address, regardless of query order. -/
theorem coverage_collision {pk t x o} (op : opening pk x = some o)
    (w : witness pk t x o .forestCoverage) :
    ∃ rec ∈ records pk t, ∃ a ∈ descriptorInputs pk x o, ∃ b ∈ descriptorInputs pk rec.triple rec.opening,
      a ≠ b ∧ (Binding.Hash16 a = Binding.Hash16 b ∨
      firstAddress (evalHash a) = firstAddress (evalHash b)) := by
  have shape := w.2
  split at shape <;> try contradiction
  rename_i r as hd ch
  obtain ⟨rc,f,hc,hf,rfl⟩ := sl_descriptor op ch
  obtain ⟨rec,hr,ne,coords,co,mem⟩ := forest_witness w hd ch _ (first_mem _)
  obtain ⟨u,_,hr'⟩ := List.mem_filterMap.mp hr
  obtain ⟨_,checked,rfl⟩ := Option.map_eq_some_iff.mp hr'
  obtain ⟨rr,g,hg,fg,rfl⟩ := sl_descriptor (Option.filter_eq_some_iff.mp checked).1 co
  refine ⟨_,hr,?_⟩
  simp only [descriptorInputs,hc,hg,hf,fg]
  by_cases eq : outer pk rc f = outer pk rr g
  · have parts :=  List.append_inj' (List.append_cancel_right eq)
      ((evalHash (inner pk rc f)).property.trans (evalHash (inner pk rr g)).property.symm)
    have er : rc = rr := Subtype.ext (List.append_cancel_right parts.1)
    subst rr
    refine ⟨inner pk rc f,by simp,inner pk rc g,by simp,?_,Or.inl (congrArg truncate16 (Subtype.ext parts.2))⟩
    intro same
    have ef : f = g := List.append_cancel_left same
    obtain ⟨ec,_,em⟩ := Binding.frame_injective (ef ▸ hf) fg
    exact ne ⟨ec,em,hc.trans hg.symm⟩
  · exact ⟨_,by simp,_,by simp,eq,Or.inr (covered_first mem)⟩

end Shrincs.Security.ForestCoverage
