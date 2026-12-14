import Proofs.ForsIndexSeparation
import Proofs.Stateless

namespace Shrincs.Security.ROM.FirstHidden
open Stateless

/-- FORS chooses one leaf from each of the ten addressed trees. The tree
    number of each selected leaf is fixed by its position in the list. -/
theorem selected_fors_buckets (d : Digest) (f : Nat → α) :
    ((selectDigest d).indices.map fun i => f (i / 8192)) =
      (List.range 10).map f := by
  apply List.ext_getElem
  · simp [selectDigest,Stateless.digits]
  · intro j hj he
    have hsel : j < (selectDigest d).indices.length := by
      simpa [selectDigest,Stateless.digits] using hj
    simp only [List.getElem_map,List.getElem_range]
    rw [selectDigest_fors_index_bucket d j hsel]

/-- The ten inputs to an honest FORS-roots compression are fixed by its site.
    This states equality of the input nodes, before the final hash call. -/
theorem honest_fors_roots_fixed [HashSemantics]
    (seed sk : Node) (site : Site) (d : Digest) :
    Stateless.forsRoots seed site (selectDigest d).indices
      ((selectDigest d).indices.flatMap (Stateless.forsOpen seed sk site)) =
      (List.range 10).map fun j =>
        Merkle.value
          (fun i => forsLeafHash seed site i (forsSecret seed sk site i))
          (forsBranch seed site) Params.forsHeight j := by
  rw [Stateless.fors_correct]
  exact selected_fors_buckets d _

/-- Honest FORS reconstruction at one site is independent of the selected
    leaves and hence of the message digest that chose them. -/
theorem honest_fors_word_fixed [HashSemantics]
    (seed sk : Node) (site : Site) (d : Digest) :
    let indices := (selectDigest d).indices
    forsRecover seed site indices (indices.flatMap (forsOpen seed sk site)) =
      th seed site.position (.forsRoots site.keypair.toUInt32)
        (((List.range 10).map fun j =>
          Merkle.value
            (fun i => forsLeafHash seed site i (forsSecret seed sk site i))
            (forsBranch seed site) Params.forsHeight j).flatMap Subtype.val) := by
  let indices := (selectDigest d).indices
  unfold forsRecover
  dsimp only
  rw [Stateless.fors_correct]
  have roots := selected_fors_buckets d (fun j =>
    Merkle.value
      (fun i => forsLeafHash seed site i (forsSecret seed sk site i))
      (forsBranch seed site) Params.forsHeight j)
  have height : (2:Nat)^Params.forsHeight = 8192 := by decide
  rw [height]
  rw [roots]

theorem honest_fors_word_same_site [HashSemantics]
    (seed sk : Node) (site : Site) (left right : Digest) :
    forsRecover seed site (selectDigest left).indices
      ((selectDigest left).indices.flatMap (forsOpen seed sk site)) =
    forsRecover seed site (selectDigest right).indices
      ((selectDigest right).indices.flatMap (forsOpen seed sk site)) := by
  rw [honest_fors_word_fixed, honest_fors_word_fixed]

theorem honest_xmss_word_same_site [HashSemantics]
    (seed sk : Node) (site : Site) (left right : Node)
    (bounded : site.keypair < 512) :
    xmssRecover seed site left (xmssSign seed sk site left) =
      xmssRecover seed site right (xmssSign seed sk site right) := by
  rw [Stateless.xmss_correct seed sk site left bounded,
    Stateless.xmss_correct seed sk site right bounded]

/-- After signing at one XMSS site, the next layer receives that site's
    canonical root, independently of the incoming word. -/
theorem signLayers_cons_root [HashSemantics]
    (seed sk msg : Node) (site : Site) (rest : List Site)
    (bounded : site.keypair < 512) :
    signLayers seed sk msg (site::rest) =
      xmssSign seed sk site msg ++
        signLayers seed sk (xmssRoot seed sk site.position) rest := by
  simp only [signLayers]
  rw [Stateless.xmss_correct seed sk site msg bounded]

theorem layerSite_keypair_lt (tree leaf layer : Nat) :
    (layerSite tree leaf layer).keypair < 512 := by
  simp only [layerSite]
  exact Nat.mod_lt _ (by decide)

end Shrincs.Security.ROM.FirstHidden
