import Proofs.BookStatefulSite
import Proofs.CanonicalStatelessWord

namespace Shrincs.Security
open Stateless

variable [HashSemantics]
set_option exponentiation.threshold 512

private theorem raw_packed_chains
    (seed : Node) (addr : RawAddress) (reverse : Bool)
    (trees : List (Tree Node)) (k : WotsKey)
    (w : Node) (vs : List Node) :
    Call.chains k w vs ∈
      ((packed (.hash addr reverse) trees).eval seed).calls ↔
    ∃ tree ∈ trees, Call.chains k w vs ∈ (tree.eval seed).calls := by
  simp [packed,Tree.eval,ofList_calls,Op.call]

private theorem addPath_chains_only
    (seed : Node) (addr : Nat → Nat → RawAddress)
    (h i : Nat) (base : Tree Node) (auth : List Node)
    (k : WotsKey) (w : Node) (vs : List Node) :
    Call.chains k w vs ∈
      ((addPath addr h i base auth).eval seed).calls ↔
    Call.chains k w vs ∈ (base.eval seed).calls := by
  induction auth generalizing h i base with
  | nil => rfl
  | cons sibling rest ih =>
      rw [addPath,ih,raw_packed_chains]
      simp [Tree.eval]

private theorem forestTree_chains_none
    (seed : Node) (site : Site) (indices : List Nat)
    (values : List Node) (k : WotsKey)
    (w : Node) (vs : List Node) :
    ∀ tree ∈ forestTrees site indices values,
      Call.chains k w vs ∉ (tree.eval seed).calls := by
  induction indices generalizing values with
  | nil => simp [forestTrees]
  | cons i indices ih =>
      cases values with
      | nil => simp [forestTrees]
      | cons value values =>
          intro tree member
          rcases List.mem_cons.mp member with rfl | rest
          · rw [addPath_chains_only,raw_packed_chains]
            simp [Tree.eval]
          · exact ih _ tree rest

private theorem slBase_chains_none
    (seed : Node) (sel : Selection) (fors : List Node)
    (k : WotsKey) (w : Node) (vs : List Node) :
    Call.chains k w vs ∉
      ((packed (.hash (slMerkle sel.bottom.position
          (.forsRoots sel.bottom.keypair.toUInt32) (by simp)))
        (forestTrees sel.bottom sel.indices fors)).eval seed).calls := by
  rw [raw_packed_chains]
  rintro ⟨tree,member,call⟩
  exact forestTree_chains_none seed sel.bottom sel.indices fors
    k w vs tree member call

/-- Every hypertree WOTS call is either inherited from its base or belongs
    to one of the layer sites. No FORS gate introduces a WOTS call. -/
theorem hypertree_chains_site
    (seed : Node) (sites : List Site)
    (base : Tree Node) (ht : List Node)
    (k : WotsKey) (w : Node) (vs : List Node)
    (member : Call.chains k w vs ∈
      ((hypertree base ht sites).eval seed).calls) :
    Call.chains k w vs ∈ (base.eval seed).calls ∨
      ∃ site ∈ sites, k = .sl site.position site.keypair.toUInt32 := by
  induction sites generalizing base ht with
  | nil => exact Or.inl member
  | cons site rest ih =>
      let block := ht.take 44
      let leaf := chainTree
        (.sl site.position site.keypair.toUInt32) base (block.take 35)
      let root := addPath
        (fun h i => slMerkle site.position (.xmss h.toUInt32 i.toUInt32)
          (by simp)) 0 site.keypair leaf (block.drop 35)
      have lifted : Call.chains k w vs ∈
          ((hypertree root (ht.drop 44) rest).eval seed).calls := by
        simpa only [hypertree,root,leaf,block] using member
      rcases ih root (ht.drop 44) lifted with first | ⟨other,otherMem,same⟩
      · have inLeaf : Call.chains k w vs ∈ (leaf.eval seed).calls :=
          (addPath_chains_only seed _ 0 site.keypair leaf
            (block.drop 35) k w vs).mp first
        rw [chainTree_calls] at inLeaf
        rcases List.mem_cons.mp inLeaf with current | prior
        · have keyEq : k = .sl site.position site.keypair.toUInt32 := by
            cases current
            rfl
          exact Or.inr ⟨site,List.mem_cons_self,keyEq⟩
        · exact Or.inl prior
      · exact Or.inr ⟨other,List.mem_cons_of_mem _ otherMem,same⟩

theorem honest_layer_root_value
    (seed sk msg : Node) (site : Site) (base : Tree Node)
    (baseValue : (base.eval seed).value = msg)
    (bounded : site.keypair < 512) :
    let block := xmssSign seed sk site msg
    let leaf := chainTree (.sl site.position site.keypair.toUInt32)
      base (block.take 35)
    ((addPath
      (fun h i => slMerkle site.position (.xmss h.toUInt32 i.toUInt32)
        (by simp)) 0 site.keypair leaf (block.drop 35)).eval seed).value =
      xmssRoot seed sk site.position := by
  dsimp only
  rw [path_value,chain_value,baseValue]
  have step : WotsKey.step seed
      (.sl site.position site.keypair.toUInt32) = chainStep seed site := by
    funext c j v
    simp only [WotsKey.step,chainStep,Nat.toUInt32,UInt32.ofNat_toNat]
  simp only [step]
  simp only [WotsKey.address,Stateless.xmssSign,
    List.take_append_of_le_length (by simp : 35 ≤ (twValues seed sk site 0 (twDigits msg)).length),
    List.drop_append]
  exact Stateless.xmss_correct seed sk site msg bounded

inductive HonestLayerWord (seed sk : Node) :
    Node → List Site → Site → Node → Prop where
  | head (msg : Node) (site : Site) (rest : List Site) :
      HonestLayerWord seed sk msg (site::rest) site msg
  | tail (msg : Node) (first : Site) (rest : List Site)
      (site : Site) (word : Node)
      (later : HonestLayerWord seed sk
        (xmssRoot seed sk first.position) rest site word) :
      HonestLayerWord seed sk msg (first::rest) site word

/-- An honest hypertree's WOTS calls carry the exact `twValues` at each
    layer, with the layer message determined by preceding XMSS roots. -/
theorem honest_hypertree_chains
    (seed sk msg : Node) (sites : List Site)
    (base : Tree Node)
    (baseValue : (base.eval seed).value = msg)
    (bounded : ∀ site ∈ sites, site.keypair < 512)
    (k : WotsKey) (w : Node) (vs : List Node)
    (member : Call.chains k w vs ∈
      ((hypertree base (signLayers seed sk msg sites) sites).eval seed).calls) :
    Call.chains k w vs ∈ (base.eval seed).calls ∨
      ∃ site, k = .sl site.position site.keypair.toUInt32 ∧
        HonestLayerWord seed sk msg sites site w ∧
        vs = twValues seed sk site 0 (twDigits w) := by
  induction sites generalizing base msg with
  | nil => exact Or.inl member
  | cons site rest ih =>
      have siteBound := bounded site List.mem_cons_self
      let block := xmssSign seed sk site msg
      let leaf := chainTree (.sl site.position site.keypair.toUInt32)
        base (block.take 35)
      let root := addPath
        (fun h i => slMerkle site.position (.xmss h.toUInt32 i.toUInt32)
          (by simp)) 0 site.keypair leaf (block.drop 35)
      have split := ROM.FirstHidden.signLayers_cons_root
        seed sk msg site rest siteBound
      have blen : block.length = 44 := by simp [block]
      have lifted : Call.chains k w vs ∈
          ((hypertree root
            (signLayers seed sk (xmssRoot seed sk site.position) rest)
            rest).eval seed).calls := by
        simpa only [hypertree,split,List.take_left' blen,
          List.drop_left' blen,block,root,leaf] using member
      have rootValue : (root.eval seed).value =
          xmssRoot seed sk site.position :=
        honest_layer_root_value seed sk msg site base baseValue siteBound
      rcases ih (xmssRoot seed sk site.position) root rootValue
          (fun s hs => bounded s (List.mem_cons_of_mem _ hs)) lifted with
        inherited | ⟨later,keyEq,layer,values⟩
      · have inLeaf : Call.chains k w vs ∈ (leaf.eval seed).calls :=
          (addPath_chains_only seed _ 0 site.keypair leaf
            (block.drop 35) k w vs).mp inherited
        rw [chainTree_calls] at inLeaf
        rcases List.mem_cons.mp inLeaf with current | prior
        · have details := Call.chains.inj current
          obtain ⟨keyEq,wordEq,valuesEq⟩ := details
          have values : block.take 35 =
              twValues seed sk site 0 (twDigits msg) := by
            simp [block,Stateless.xmssSign]
          have wordIsMsg : w = msg := wordEq.trans baseValue
          have layer : HonestLayerWord seed sk msg
              (site::rest) site w := by
            rw [wordIsMsg]
            exact HonestLayerWord.head msg site rest
          have valuesFinal : vs =
              twValues seed sk site 0 (twDigits w) := by
            rw [wordIsMsg,valuesEq,values]
          exact Or.inr ⟨site,keyEq,layer,valuesFinal⟩
        · exact Or.inl prior
      · exact Or.inr ⟨later,keyEq,
          HonestLayerWord.tail msg site rest later w layer,values⟩

end Shrincs.Security
