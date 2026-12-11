import Proofs.DigestSpace

namespace Shrincs.Security.ForestCoverage
open Stateless DigestSpace
set_option maxRecDepth 4096
attribute [local irreducible] fromBytes

private theorem digit_small (d : Digest) {j : Nat} (h : j < (selected d).2.length) :
    (selected d).2[j] < 8192 := by
  have hv := List.getElem_mem h
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hv
  rw [← eq]; exact Nat.mod_lt _ (by decide)

/-- All ten addresses in one response determine both the signing site and
    every local index. The tree-number offset prevents matching a different row. -/
theorem selected_of_subset {d e : Digest} (sub : coordinates d ⊆ coordinates e) : selected d = selected e := by
  have first := covered_first (sub (first_mem d))
  have ⟨p,role⟩ := statelessAddress_injective (congrArg (fun a : RawAddress => a.val.val) first)
  have siteTree := congrArg (fun v : Position => v.index.toNat) p
  have leaf := congrArg UInt32.toNat (StatelessRole.forsTree.inj role).1
  apply Prod.ext
  · change (_ % 2^36) % 2^64 = (_ % 2^36) % 2^64 at siteTree
    change (_ % 512) % 2^32 = (_ % 512) % 2^32 at leaf
    change _ % 2^36 * 512 + _ % 512 = _ % 2^36 * 512 + _ % 512
    omega
  · have ld : (selected d).2.length = 10 := digits_length ..
    have le : (selected e).2.length = 10 := digits_length ..
    apply List.ext_getElem (ld.trans le.symm)
    intro j hj he
    let idx := j*8192 + (selected d).2[j]
    have mem : idx ∈ (selectDigest d).indices := by
      change idx ∈ (selected d).2.mapIdx (fun z v => z*8192+v)
      exact List.mem_mapIdx.mpr ⟨j,hj,rfl⟩
    have hc : forsAddress (selectDigest d).bottom 0 idx ∈ coordinates d := List.mem_map_of_mem mem
    obtain ⟨i,hi,addr⟩ := List.mem_map.mp (sub hc)
    obtain ⟨z,hz,eq⟩ := List.mem_mapIdx.mp hi
    have raw := (statelessAddress_injective (congrArg (fun a : RawAddress => a.val.val) addr)).2
    have same := congrArg UInt32.toNat (StatelessRole.forsTree.inj raw).2.2
    change i % 2^32 = idx % 2^32 at same
    change z*8192 + (selected e).2[z] = i at eq
    change z < (selected e).2.length at hz
    have bz := digit_small e hz
    have bj := digit_small d hj
    dsimp [idx] at same
    have ze : z = j := by omega
    subst z; omega

variable [HashSemantics]

/-- A unique stateless donor is sufficient even with arbitrarily many stateful
    disclosures. Equal outer bytes for different descriptors force an inner collision. -/
theorem single_donor {pk t x o} (op : opening pk x = some o)
    (w : witness pk t x o .forestCoverage)
    (unique : ∀ a ∈ records pk t, ∀ b ∈ records pk t, ∀ as bs,
      a.opening.challenge = .inr as → b.opening.challenge = .inr bs → a = b) :
    ∃ rec ∈ records pk t, ∃ a ∈ descriptorInputs pk x o, ∃ b ∈ descriptorInputs pk rec.triple rec.opening,
      a ≠ b ∧ (Binding.Hash16 a = Binding.Hash16 b ∨ selected (evalHash a) = selected (evalHash b)) := by
  have shape := w.2
  split at shape <;> try contradiction
  rename_i r as hd ch
  obtain ⟨rc,f,hc,hf,rfl⟩ := sl_descriptor op ch
  obtain ⟨rec,hr,ne,coords,co,_⟩ := forest_witness w hd ch _ (first_mem _)
  have sub : coordinates (evalHash (outer pk rc f)) ⊆ coords := by
    intro a ha
    obtain ⟨other,ho,_,cs,hcs,hm⟩ := forest_witness w hd ch a ha
    cases unique other ho rec hr _ _ hcs co
    cases hcs.symm.trans co
    exact hm
  obtain ⟨u,_,hr'⟩ := List.mem_filterMap.mp hr
  obtain ⟨_,checked,rfl⟩ := Option.map_eq_some_iff.mp hr'
  obtain ⟨rr,g,hg,fg,rfl⟩ := sl_descriptor (Option.filter_eq_some_iff.mp checked).1 co
  refine ⟨_,hr,?_⟩
  simp only [descriptorInputs,hc,hg,hf,fg]
  by_cases eq : outer pk rc f = outer pk rr g
  · have parts := List.append_inj' (List.append_cancel_right eq)
      ((evalHash (inner pk rc f)).property.trans (evalHash (inner pk rr g)).property.symm)
    have er : rc = rr := Subtype.ext (List.append_cancel_right parts.1)
    subst rr
    refine ⟨inner pk rc f,by simp,inner pk rc g,by simp,?_,Or.inl (congrArg truncate16 (Subtype.ext parts.2))⟩
    intro same
    have ef : f = g := List.append_cancel_left same
    obtain ⟨ec,_,em⟩ := Binding.frame_injective (ef ▸ hf) fg
    exact ne ⟨ec,em,hc.trans hg.symm⟩
  · exact ⟨_,by simp,_,by simp,eq,Or.inr (selected_of_subset sub)⟩

end Shrincs.Security.ForestCoverage
