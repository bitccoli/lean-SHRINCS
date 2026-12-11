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

/-- A stateless WOTS address cannot occur in a stateful opening tree. -/
theorem opening_sl_call_decoded
    {pk : StatefulPublicKey} {z : Triple} {o : Opening}
    {p : Position} {keypair : UInt32} {w : Node} {vs : List Node}
    (opened : opening pk z = some o)
    (call : Call.chains (.sl p keypair) w vs ∈
      (o.tree.eval pk.seed).calls) :
    ∃ s : Stateless.Signature,
      decodeSignature z.signature = some (.stateless s) := by
  cases dec : decodeSignature z.signature with
  | none => simp [opening,dec] at opened
  | some sig =>
      cases sig with
      | stateless s => exact ⟨s,rfl⟩
      | stateful s =>
          simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,
            Option.bind_eq_some_iff] at opened
          obtain ⟨framed,_,_,_,_,_,eq⟩ := opened
          cases eq
          let word := grindHash evalHash pk.seed s.position
            (messageHash evalHash s.randomizer pk.seed pk.sfRoot
              s.position framed) s.counter
          have base : Call.chains (.sl p keypair) w vs ∈
              ((chainTree (.sf s.position) (.input word) s.chains).eval pk.seed).calls :=
            (sfPath_chains_only pk.seed s.position
              (chainTree (.sf s.position) (.input word) s.chains)
              s.path (.sl p keypair) w vs).mp call
          rw [chainTree_calls] at base
          rcases List.mem_cons.mp base with head | tail
          · cases Call.chains.inj head |>.1
          · simp [Tree.eval] at tail

omit [HashSemantics] in
theorem sampled_book_stateless_call_honest
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Shared.Trace} {last : Shared.Table}
    (run : (ROM.game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    {p : Position} {keypair : UInt32} {w : Node} {vs : List Node}
    (logged : letI : HashSemantics := ROM.world last
      Call.chains (.sl p keypair) w vs ∈ book pk t) :
    letI : HashSemantics := ROM.world last
    ∃ framed randomness,
      let k := keyFromTape l e
      let s := Stateless.sign k framed randomness
      Call.chains (.sl p keypair) w vs ∈
        ((slTree (select k.publicKey s.r framed)
          s.fors.val s.ht.val).eval k.publicKey.seed).calls := by
  letI : HashSemantics := ROM.world last
  obtain ⟨z,issued,origin,o,checked,call⟩ :=
    ROM.FirstHidden.logged_chain_signer_origin run logged
  have keyEq := sampled_game_public_key run
  subst pk
  have opened := checked_some_opening checked
  obtain ⟨s,decoded⟩ := opening_sl_call_decoded opened call
  obtain ⟨framed,randomness,frame,honest⟩ :=
    issued_stateless_exact (keyFromTape l e) z origin s decoded
  subst s
  simp only [opening,decoded,frame,Except.toOption,bind,Option.bind,
    pure] at opened
  cases opened
  exact ⟨framed,randomness,call⟩

theorem honest_slTree_chains
    (k : StatefulSecretKey) (framed : Bytes)
    (randomness : Option Node)
    (key : WotsKey) (word : Node) (values : List Node)
    (member : let s := Stateless.sign k framed randomness
      Call.chains key word values ∈
        ((slTree (select k.publicKey s.r framed)
          s.fors.val s.ht.val).eval k.publicKey.seed).calls) :
    let seed := k.publicKey.seed
    let s := Stateless.sign k framed randomness
    let sel := select k.publicKey s.r framed
    let msg := forsRecover seed sel.bottom sel.indices s.fors.val
    ∃ site, key = .sl site.position site.keypair.toUInt32 ∧
      HonestLayerWord seed k.skSeed msg sel.sites site word ∧
      values = twValues seed k.skSeed site 0 (twDigits word) := by
  let seed := k.publicKey.seed
  let s := Stateless.sign k framed randomness
  let sel := select k.publicKey s.r framed
  let msg := forsRecover seed sel.bottom sel.indices s.fors.val
  let base := packed
    (.hash (slMerkle sel.bottom.position
      (.forsRoots sel.bottom.keypair.toUInt32) (by simp)))
    (forestTrees sel.bottom sel.indices s.fors.val)
  have baseValue : (base.eval seed).value = msg := by
    simp only [base,packed_value,forest_value]
    rfl
  have noChains : Call.chains key word values ∉
      (base.eval seed).calls :=
    slBase_chains_none seed sel s.fors.val key word values
  have sitesBound : ∀ site ∈ sel.sites, site.keypair < 512 := by
    intro site hs
    obtain ⟨layer,_,rfl⟩ := List.mem_map.mp hs
    exact ROM.FirstHidden.layerSite_keypair_lt ..
  have honest : s.ht.val = signLayers seed k.skSeed msg sel.sites := by
    rfl
  have structural : Call.chains key word values ∈
      ((hypertree base (signLayers seed k.skSeed msg sel.sites)
        sel.sites).eval seed).calls := by
    simpa only [slTree,honest,base,seed,s,sel] using member
  rcases honest_hypertree_chains seed k.skSeed msg sel.sites
      base baseValue sitesBound key word values structural with
    inBase | atSite
  · exact False.elim (noChains inBase)
  · exact atSite

omit [HashSemantics] in
theorem selection_sites_five (sel : Selection) :
    sel.sites =
      [layerSite sel.tree sel.leaf 0,
       layerSite sel.tree sel.leaf 1,
       layerSite sel.tree sel.leaf 2,
       layerSite sel.tree sel.leaf 3,
       layerSite sel.tree sel.leaf 4] := by
  rfl

theorem honestLayerWord_five (seed sk msg : Node)
    (s0 s1 s2 s3 s4 site : Site) (w : Node)
    (word : HonestLayerWord seed sk msg
      [s0,s1,s2,s3,s4] site w) :
    (site = s0 ∧ w = msg) ∨
    (site = s1 ∧ w = xmssRoot seed sk s0.position) ∨
    (site = s2 ∧ w = xmssRoot seed sk s1.position) ∨
    (site = s3 ∧ w = xmssRoot seed sk s2.position) ∨
    (site = s4 ∧ w = xmssRoot seed sk s3.position) := by
  cases word with
  | head => exact Or.inl ⟨rfl,rfl⟩
  | tail _ _ _ _ _ later =>
      cases later with
      | head => exact Or.inr (Or.inl ⟨rfl,rfl⟩)
      | tail _ _ _ _ _ later =>
          cases later with
          | head => exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
          | tail _ _ _ _ _ later =>
              cases later with
              | head => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
              | tail _ _ _ _ _ later =>
                  cases later with
                  | head => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))
                  | tail _ _ _ _ _ impossible => cases impossible

omit [HashSemantics] in
theorem layerSite_same_predecessor
    (tree₁ tree₂ leaf₁ leaf₂ layer : Nat)
    (positive : 0 < layer) (small : layer ≤ 4)
    (bound₁ : tree₁ < 2^36) (bound₂ : tree₂ < 2^36)
    (same : layerSite tree₁ leaf₁ layer =
      layerSite tree₂ leaf₂ layer) :
    (layerSite tree₁ leaf₁ (layer-1)).position =
      (layerSite tree₂ leaf₂ (layer-1)).position := by
  let d := 512^(layer-1)
  have power : 512^layer = d*512 := by
    have eq : layer = layer-1+1 := by omega
    rw [eq,Nat.pow_succ]
  have indexEq := congrArg (fun s : Site => s.position.index.toNat) same
  have keypairEq := congrArg Site.keypair same
  have q₁ : tree₁ / d < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.lt_trans bound₁ (by decide))
  have q₂ : tree₂ / d < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.lt_trans bound₂ (by decide))
  have quotient₁ : tree₁ / 512^layer < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.lt_trans bound₁ (by decide))
  have quotient₂ : tree₂ / 512^layer < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.lt_trans bound₂ (by decide))
  change (tree₁ / 512^layer).toUInt64.toNat =
    (tree₂ / 512^layer).toUInt64.toNat at indexEq
  simp only [Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt quotient₁,
    Nat.mod_eq_of_lt quotient₂] at indexEq
  simp only [layerSite,ite_eq_right (by omega : layer ≠ 0)] at keypairEq
  change tree₁ / d % 512 = tree₂ / d % 512 at keypairEq
  have qEq : tree₁ / d = tree₂ / d := by
    have divEq : (tree₁ / d) / 512 = (tree₂ / d) / 512 := by
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
      simpa only [power] using indexEq
    omega
  change Position.mk (layer-1).toUInt8 (tree₁ / d).toUInt64 =
    Position.mk (layer-1).toUInt8 (tree₂ / d).toUInt64
  rw [qEq]

omit [HashSemantics] in
theorem layerSite_equal_layer
    (tree₁ tree₂ leaf₁ leaf₂ i j : Nat)
    (small₁ : i < 5) (small₂ : j < 5)
    (same : layerSite tree₁ leaf₁ i = layerSite tree₂ leaf₂ j) :
    i = j := by
  have heightEq := congrArg (fun s : Site => s.position.height.toNat) same
  change i.toUInt8.toNat = j.toUInt8.toNat at heightEq
  simpa [UInt8.toNat_ofNat',Nat.mod_eq_of_lt
    (show i < 2^8 by omega),Nat.mod_eq_of_lt
    (show j < 2^8 by omega)] using heightEq

theorem select_has_digest (pk : StatefulPublicKey)
    (r : Node) (framed : Bytes) :
    ∃ digest, select pk r framed = selectDigest digest := by
  unfold select
  exact ⟨_,rfl⟩

theorem selected_tree_bound (pk : StatefulPublicKey)
    (r : Node) (framed : Bytes) :
    (select pk r framed).tree < 2^36 := by
  obtain ⟨digest,eq⟩ := select_has_digest pk r framed
  rw [eq]
  exact Nat.mod_lt _ (by decide)

theorem selected_leaf_bound (pk : StatefulPublicKey)
    (r : Node) (framed : Bytes) :
    (select pk r framed).leaf < 512 := by
  obtain ⟨digest,eq⟩ := select_has_digest pk r framed
  rw [eq]
  exact Nat.mod_lt _ (by decide)

theorem selected_layer0_eq_bottom (pk : StatefulPublicKey)
    (r : Node) (framed : Bytes) :
    let sel := select pk r framed
    layerSite sel.tree sel.leaf 0 = sel.bottom := by
  have bound := selected_leaf_bound pk r framed
  simp [layerSite,Selection.bottom,Nat.mod_eq_of_lt bound]

theorem selected_fors_word_same_bottom
    (seed sk : Node) (pk : StatefulPublicKey)
    (r₁ r₂ : Node) (framed₁ framed₂ : Bytes)
    (same : (select pk r₁ framed₁).bottom =
      (select pk r₂ framed₂).bottom) :
    let left := select pk r₁ framed₁
    let right := select pk r₂ framed₂
    forsRecover seed left.bottom left.indices
      (left.indices.flatMap (forsOpen seed sk left.bottom)) =
    forsRecover seed right.bottom right.indices
      (right.indices.flatMap (forsOpen seed sk right.bottom)) := by
  obtain ⟨d₁,h₁⟩ := select_has_digest pk r₁ framed₁
  obtain ⟨d₂,h₂⟩ := select_has_digest pk r₂ framed₂
  rw [h₁,h₂] at same ⊢
  dsimp only at same ⊢
  rw [← same]
  exact ROM.FirstHidden.honest_fors_word_same_site
    seed sk (selectDigest d₁).bottom d₁ d₂

theorem honestLayerWord_selected_index (seed sk msg : Node)
    (sel : Selection) (site : Site) (w : Node)
    (word : HonestLayerWord seed sk msg sel.sites site w) :
    ∃ layer, layer < 5 ∧
      site = layerSite sel.tree sel.leaf layer ∧
      ((layer = 0 ∧ w = msg) ∨
        (0 < layer ∧ w = xmssRoot seed sk
          (layerSite sel.tree sel.leaf (layer-1)).position)) := by
  rw [selection_sites_five] at word
  rcases honestLayerWord_five seed sk msg
      (layerSite sel.tree sel.leaf 0)
      (layerSite sel.tree sel.leaf 1)
      (layerSite sel.tree sel.leaf 2)
      (layerSite sel.tree sel.leaf 3)
      (layerSite sel.tree sel.leaf 4) site w word with
    ⟨siteEq,wordEq⟩ | ⟨siteEq,wordEq⟩ | ⟨siteEq,wordEq⟩ |
    ⟨siteEq,wordEq⟩ | ⟨siteEq,wordEq⟩
  · exact ⟨0,by decide,siteEq,Or.inl ⟨rfl,wordEq⟩⟩
  · exact ⟨1,by decide,siteEq,Or.inr ⟨by decide,by simpa using wordEq⟩⟩
  · exact ⟨2,by decide,siteEq,Or.inr ⟨by decide,by simpa using wordEq⟩⟩
  · exact ⟨3,by decide,siteEq,Or.inr ⟨by decide,by simpa using wordEq⟩⟩
  · exact ⟨4,by decide,siteEq,Or.inr ⟨by decide,by simpa using wordEq⟩⟩

/-- Two honestly constructed stateless layer words agree whenever their
    layer sites agree, even when their FORS leaf selections differ. -/
theorem selected_honest_words_same_site
    (seed sk : Node) (pk : StatefulPublicKey)
    (r₁ r₂ : Node) (framed₁ framed₂ : Bytes)
    (site : Site) (w₁ w₂ : Node)
    (left : let sel := select pk r₁ framed₁
      let msg := forsRecover seed sel.bottom sel.indices
        (sel.indices.flatMap (forsOpen seed sk sel.bottom))
      HonestLayerWord seed sk msg sel.sites site w₁)
    (right : let sel := select pk r₂ framed₂
      let msg := forsRecover seed sel.bottom sel.indices
        (sel.indices.flatMap (forsOpen seed sk sel.bottom))
      HonestLayerWord seed sk msg sel.sites site w₂) :
    w₁ = w₂ := by
  let sel₁ := select pk r₁ framed₁
  let sel₂ := select pk r₂ framed₂
  let msg₁ := forsRecover seed sel₁.bottom sel₁.indices
    (sel₁.indices.flatMap (forsOpen seed sk sel₁.bottom))
  let msg₂ := forsRecover seed sel₂.bottom sel₂.indices
    (sel₂.indices.flatMap (forsOpen seed sk sel₂.bottom))
  obtain ⟨i,small₁,site₁,case₁⟩ :=
    honestLayerWord_selected_index seed sk msg₁ sel₁ site w₁ left
  obtain ⟨j,small₂,site₂,case₂⟩ :=
    honestLayerWord_selected_index seed sk msg₂ sel₂ site w₂ right
  have same : layerSite sel₁.tree sel₁.leaf i =
      layerSite sel₂.tree sel₂.leaf j := site₁.symm.trans site₂
  have layerEq := layerSite_equal_layer sel₁.tree sel₂.tree
    sel₁.leaf sel₂.leaf i j small₁ small₂ same
  subst j
  by_cases zero : i = 0
  · subst i
    rcases case₁ with ⟨_,word₁⟩ | ⟨positive,_⟩
    · rcases case₂ with ⟨_,word₂⟩ | ⟨positive,_⟩
      · have sameBottom : sel₁.bottom = sel₂.bottom := by
          rw [← selected_layer0_eq_bottom pk r₁ framed₁,
            ← selected_layer0_eq_bottom pk r₂ framed₂]
          exact same
        have words := selected_fors_word_same_bottom seed sk pk
          r₁ r₂ framed₁ framed₂ sameBottom
        exact word₁.trans (words.trans word₂.symm)
      · omega
    · omega
  · have positive : 0 < i := by omega
    rcases case₁ with ⟨atZero,_⟩ | ⟨_,word₁⟩
    · contradiction
    rcases case₂ with ⟨atZero,_⟩ | ⟨_,word₂⟩
    · contradiction
    have prevEq := layerSite_same_predecessor
      sel₁.tree sel₂.tree sel₁.leaf sel₂.leaf i
      positive (by omega)
      (selected_tree_bound pk r₁ framed₁)
      (selected_tree_bound pk r₂ framed₂) same
    rw [prevEq] at word₁
    exact word₁.trans word₂.symm

omit [HashSemantics] in
theorem sl_site_key_injective
    (left right : Site)
    (leftBound : left.keypair < 512)
    (rightBound : right.keypair < 512)
    (same : WotsKey.sl left.position left.keypair.toUInt32 =
      WotsKey.sl right.position right.keypair.toUInt32) :
    left = right := by
  obtain ⟨position,keypair⟩ := WotsKey.sl.inj same
  have keypairNat := congrArg UInt32.toNat keypair
  have keypairEq : left.keypair = right.keypair := by
    simpa [Nat.mod_eq_of_lt (show left.keypair < 2^32 by omega),
      Nat.mod_eq_of_lt (show right.keypair < 2^32 by omega)]
      using keypairNat
  cases left
  cases right
  cases position
  cases keypairEq
  rfl

/-- Two calls at the same stateless WOTS key in honest signatures have the
    same word and the same chain values, even for adaptive requests. -/
theorem honest_slTree_same_site
    (k : StatefulSecretKey)
    (framed₁ framed₂ : Bytes) (randomness₁ randomness₂ : Option Node)
    (p : Position) (keypair : UInt32)
    (w₁ w₂ : Node) (vs₁ vs₂ : List Node)
    (first : let s := Stateless.sign k framed₁ randomness₁
      Call.chains (.sl p keypair) w₁ vs₁ ∈
        ((slTree (select k.publicKey s.r framed₁)
          s.fors.val s.ht.val).eval k.publicKey.seed).calls)
    (second : let s := Stateless.sign k framed₂ randomness₂
      Call.chains (.sl p keypair) w₂ vs₂ ∈
        ((slTree (select k.publicKey s.r framed₂)
          s.fors.val s.ht.val).eval k.publicKey.seed).calls) :
    (w₁,vs₁) = (w₂,vs₂) := by
  let s₁ := Stateless.sign k framed₁ randomness₁
  let s₂ := Stateless.sign k framed₂ randomness₂
  let sel₁ := select k.publicKey s₁.r framed₁
  let sel₂ := select k.publicKey s₂.r framed₂
  obtain ⟨site₁,key₁,layer₁,values₁⟩ :=
    honest_slTree_chains k framed₁ randomness₁
      (.sl p keypair) w₁ vs₁ first
  obtain ⟨site₂,key₂,layer₂,values₂⟩ :=
    honest_slTree_chains k framed₂ randomness₂
      (.sl p keypair) w₂ vs₂ second
  have bound₁ : site₁.keypair < 512 := by
    obtain ⟨layer,_,siteEq,_⟩ :=
      honestLayerWord_selected_index k.publicKey.seed k.skSeed
        (forsRecover k.publicKey.seed sel₁.bottom sel₁.indices
          s₁.fors.val) sel₁ site₁ w₁ layer₁
    rw [siteEq]
    exact ROM.FirstHidden.layerSite_keypair_lt ..
  have bound₂ : site₂.keypair < 512 := by
    obtain ⟨layer,_,siteEq,_⟩ :=
      honestLayerWord_selected_index k.publicKey.seed k.skSeed
        (forsRecover k.publicKey.seed sel₂.bottom sel₂.indices
          s₂.fors.val) sel₂ site₂ w₂ layer₂
    rw [siteEq]
    exact ROM.FirstHidden.layerSite_keypair_lt ..
  have siteEq : site₁ = site₂ :=
    sl_site_key_injective site₁ site₂ bound₁ bound₂
      (key₁.symm.trans key₂)
  subst site₂
  have wordEq : w₁ = w₂ := by
    apply selected_honest_words_same_site
      k.publicKey.seed k.skSeed k.publicKey
      s₁.r s₂.r framed₁ framed₂ site₁ w₁ w₂
    · simpa [s₁,sel₁,Stateless.sign] using layer₁
    · simpa [s₂,sel₂,Stateless.sign] using layer₂
  have valuesEq : vs₁ = vs₂ := by
    rw [values₁,values₂,wordEq]
  exact Prod.ext wordEq valuesEq

omit [HashSemantics] in
theorem sampled_book_stateless_site_deterministic
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Shared.Trace} {last : Shared.Table}
    (run : (ROM.game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    {p : Position} {keypair : UInt32}
    {w w' : Node} {vs vs' : List Node}
    (first : letI : HashSemantics := ROM.world last
      Call.chains (.sl p keypair) w vs ∈ book pk t)
    (second : letI : HashSemantics := ROM.world last
      Call.chains (.sl p keypair) w' vs' ∈ book pk t) :
    (w,vs) = (w',vs') := by
  letI : HashSemantics := ROM.world last
  obtain ⟨framed₁,randomness₁,call₁⟩ :=
    sampled_book_stateless_call_honest run first
  obtain ⟨framed₂,randomness₂,call₂⟩ :=
    sampled_book_stateless_call_honest run second
  exact honest_slTree_same_site (keyFromTape l e)
    framed₁ framed₂ randomness₁ randomness₂
    p keypair w w' vs vs' call₁ call₂

end Shrincs.Security
