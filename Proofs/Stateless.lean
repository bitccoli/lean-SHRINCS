import Scheme.Stateless
import Proofs.WotsC

namespace Shrincs

variable [HashSemantics]
namespace Merkle

omit [HashSemantics] in
/-- At each height the sibling index is forest-wide, as is the parent index. -/
theorem climb_path (leaf branch level index n) :
    climb branch level index (value leaf branch level index) (path leaf branch level index n) =
    value leaf branch (level+n) (index / 2^n) := by
  induction n generalizing level index with
  | zero => simp [climb, path]
  | succ n ih =>
    let j := index/2
    have parent : (if index % 2 = 0 then
        branch (level+1) j (value leaf branch level index)
          (value leaf branch level (if index % 2 = 0 then index+1 else index-1))
      else branch (level+1) j
          (value leaf branch level (if index % 2 = 0 then index+1 else index-1))
          (value leaf branch level index)) = value leaf branch (level+1) j := by
      rw [value]
      by_cases h : index % 2 = 0
      · simp only [h, ↓reduceIte]
        rw [show 2*j = index by dsimp [j]; omega]
      · simp only [h, ↓reduceIte]
        rw [show 2*j = index-1 by dsimp [j]; omega, show index-1+1 = index by omega]
    simp only [path, climb]
    rw [parent, ih]
    simp [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2, Nat.add_assoc, Nat.add_comm 1]

end Merkle
namespace Stateless

omit [HashSemantics] in
private theorem digits_bound {x n d : Nat} (h : d ∈ digits x 4 n) : d ≤ 15 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  have := Nat.mod_lt (x >>> (4*i)) (by decide : 0 < 2^4)
  omega

private theorem finishChains (seed sk site c ds) (hd : ∀ d ∈ ds, d ≤ 15) :
    Id.run (WotsC.endpoints (chainStep seed site) c ds (twValues seed sk site c ds)) =
    (List.range' c ds.length).map (fun i =>
      Id.run (WotsC.walk (chainStep seed site i) 0 (chainSecret seed sk site i) 15)) := by
  induction ds generalizing c with
  | nil => rfl
  | cons d ds ih =>
    have bound := hd d (by simp)
    have sum : d + WotsC.remaining d = 15 := by unfold WotsC.remaining; omega
    have split := WotsC.walk_add (chainStep seed site c) 0 d (WotsC.remaining d) (chainSecret seed sk site c)
    simp only [sum, Nat.zero_add] at split
    change _ :: Id.run (WotsC.endpoints _ (c+1) ds (twValues _ _ _ (c+1) ds)) = _ :: _
    rw [ih _ (fun i hi => hd i (by simp [hi]))]
    exact congrArg (· :: _) split.symm

theorem tw_correct (seed sk site msg) :
    twRecover seed site msg (twValues seed sk site 0 (twDigits msg)) = twPublic seed sk site := by
  have h := finishChains seed sk site 0 (twDigits msg) (by
    intro d hd
    cases List.mem_append.mp hd with
    | inl h => exact digits_bound h
    | inr h => exact digits_bound h)
  simp only [twDigits_length, ← List.range_eq_range', Id.run] at h
  unfold twRecover twPublic
  rw [h]
  rfl

theorem xmss_correct (seed sk site msg) (h : site.keypair < 512) :
    xmssRecover seed site msg (xmssSign seed sk site msg) = xmssRoot seed sk site.position := by
  unfold xmssRecover xmssSign
  have len : (twValues seed sk site 0 (twDigits msg)).length = 35 := by simp
  rw [List.take_left' len, List.drop_left' len, tw_correct]
  have fold := Merkle.climb_path (xmssLeaf seed sk site.position) (xmssBranch seed site.position)
    0 site.keypair Params.xmssHeight
  rw [show site.keypair / 2^Params.xmssHeight = 0 from Nat.div_eq_of_lt h] at fold
  exact fold

/-- Recovery of a FORS opening returns its tree root within the addressed forest. -/
theorem fors_correct (seed sk site indices) :
    forsRoots seed site indices (indices.flatMap (forsOpen seed sk site)) =
    indices.map (fun i => Merkle.value
      (fun j => forsLeafHash seed site j (forsSecret seed sk site j))
      (forsBranch seed site) Params.forsHeight (i / 2^Params.forsHeight)) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.flatMap_cons, forsOpen, List.cons_append, forsRoots, List.map_cons]
    rw [List.take_left' (Merkle.path_length ..), List.drop_left' (Merkle.path_length ..), ih]
    congr 1
    exact Merkle.climb_path (fun j => forsLeafHash seed site j (forsSecret seed sk site j))
      (forsBranch seed site) 0 i Params.forsHeight

/-- Earlier layers feed their recovered roots forward. The final valid XMSS
    opening establishes the public root for any incoming message. -/
private theorem layers_correct (seed sk msg sites last) (h : last.keypair < 512) :
    recoverLayers seed msg (signLayers seed sk msg (sites ++ [last])) (sites ++ [last]) =
      xmssRoot seed sk last.position := by
  induction sites generalizing msg with
  | nil =>
    simp only [List.nil_append, signLayers, List.append_nil, recoverLayers,
      List.take_of_length_le (Nat.le_of_eq (xmssSign_length ..))]
    exact xmss_correct _ _ _ _ h
  | cons s ss ih =>
    simp only [List.cons_append, signLayers, recoverLayers, List.take_left' (xmssSign_length ..),
      List.drop_left' (xmssSign_length ..)]
    exact ih _

theorem sign_correct (k : StatefulSecretKey) (framed : Bytes) (rand : Option Node)
    (valid : xmssRoot k.publicKey.seed k.skSeed ⟨4,0⟩ = k.publicKey.slRoot) :
    verify k.publicKey framed (sign k framed rand) = true := by
  let pk := k.publicKey
  let r := randomizer k.skPrf (rand.getD pk.seed) framed
  let sel := select pk r framed
  let openings := sel.indices.flatMap (forsOpen pk.seed k.skSeed sel.bottom)
  let msg := forsRecover pk.seed sel.bottom sel.indices openings
  let site := layerSite sel.tree sel.leaf
  change (recoverLayers pk.seed msg (signLayers pk.seed k.skSeed msg sel.sites) sel.sites).val == pk.slRoot.val
  have sites : sel.sites = (List.range 4).map site ++ [site 4] := rfl
  rw [sites, layers_correct _ _ _ _ _ (by apply Nat.mod_lt; decide)]
  have ht : sel.tree < 2^36 := Nat.mod_lt _ (by decide)
  have zeroTree : sel.tree / 512^4 = 0 := Nat.div_eq_of_lt ht
  have top : (site 4).position = ⟨4,0⟩ := by simp [site, layerSite, zeroTree]
  rw [top]
  exact beq_iff_eq.mpr (congrArg Subtype.val valid)

end Stateless
end Shrincs
