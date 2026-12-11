import Proofs.UxSignResampling
import Proofs.SignCache

namespace Shrincs.Security.Work
open Shared Replay Oracle
set_option maxRecDepth 4096

/-- Refined structural signature of every raw SHA-256 input in `Oracle.generateKey`:
    - bytes `16..63` are the 48-byte zero padding of `paddedSeed`,
    - byte `73` is the compressed ADRS role tag:
      either a stateful keygen role (`16, 17, 18, 21`)
      or a stateless top-layer XMSS role (`0, 1, 2, 5`) with layer byte `64` equal to `4`. -/
def IsKeygenInputStrict (a : Bytes) : Prop :=
  (a.drop 16).take 48 = List.replicate 48 0 ∧
  ∃ tag : UInt8, a[73]? = some tag ∧
    ((tag = 16 ∨ tag = 17 ∨ tag = 18 ∨ tag = 21) ∨
     ((tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 5) ∧ a[64]? = some 4))

private theorem padded_drop16_take48 (seed : Node) (tail : Bytes) :
    ((paddedSeed seed ++ tail).drop 16).take 48 = List.replicate 48 0 := by
  unfold paddedSeed
  have h1 : (seed.val ++ (List.replicate 48 0 ++ tail)).drop 16 = List.replicate 48 0 ++ tail := by
    rw [List.drop_append]
    simp [seed.property]
  rw [List.append_assoc,h1,List.take_append]
  simp

private theorem packAddress_getElem?_0 (p : Position) (f : AddressFields) (tail : Bytes) :
    (packAddress p f ++ tail)[0]? = some p.height := by
  unfold packAddress Position.bytes
  rfl

private theorem packAddress_getElem?_9' (p : Position) (f : AddressFields) (tail : Bytes) :
    (packAddress p f ++ tail)[9]? = some f.tag := by
  have hp : p.bytes.length = 9 := by
    simp [Position.bytes,LeanSVM.Sha256.u64ToBeBytes]
  unfold packAddress
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega)]
  simp [hp]

private theorem stateful_strict (seed : Node) (p : Position) (r : StatefulRole) (tail : Bytes)
    (htag : r.fields.tag = 16 ∨ r.fields.tag = 17 ∨ r.fields.tag = 18 ∨ r.fields.tag = 21) :
    IsKeygenInputStrict (paddedSeed seed ++ addressBytes p r ++ tail) := by
  have hpad : (paddedSeed seed).length = 64 := by simp [paddedSeed,seed.property]
  refine ⟨?_,r.fields.tag,?_,Or.inl htag⟩
  · rw [List.append_assoc]; exact padded_drop16_take48 seed _
  · rw [List.append_assoc,List.getElem?_append_right (by omega)]
    unfold addressBytes
    simpa [hpad] using packAddress_getElem?_9' p r.fields tail

private theorem stateless_top_strict (seed : Node) (r : StatelessRole) (tail : Bytes)
    (htag : r.fields.tag = 0 ∨ r.fields.tag = 1 ∨ r.fields.tag = 2 ∨ r.fields.tag = 5) :
    IsKeygenInputStrict (paddedSeed seed ++ statelessAddressBytes ⟨4,0⟩ r ++ tail) := by
  have hpad : (paddedSeed seed).length = 64 := by simp [paddedSeed,seed.property]
  refine ⟨?_,r.fields.tag,?_,Or.inr ⟨htag,?_⟩⟩
  · rw [List.append_assoc]; exact padded_drop16_take48 seed _
  · rw [List.append_assoc,List.getElem?_append_right (by omega)]
    unfold statelessAddressBytes
    simpa [hpad] using packAddress_getElem?_9' ⟨4,0⟩ r.fields tail
  · rw [List.append_assoc,List.getElem?_append_right (by omega)]
    unfold statelessAddressBytes
    simpa [hpad] using packAddress_getElem?_0 ⟨4,0⟩ r.fields tail

private theorem inputs_query_map' (H : Bytes → Digest) (r : Phase) (f : Digest → α) (x : Bytes) :
    inputs H (f <$> query r x) = [x] := by
  simp [inputs,Query.audit,query,Functor.map,Query.bind]

private theorem inputs_bind_mem' {H : Bytes → Digest} {p : Query α} {f : α → Query β} {a : Bytes}
    (h : a ∈ inputs H (p >>= f)) :
    a ∈ inputs H p ∨ a ∈ inputs H (f (p.read H)) := by
  rw [inputs_bind] at h
  exact List.mem_append.mp h

private theorem inputs_mapM_mem' {H : Bytes → Digest} {xs : List α} {f : α → Query β} {a : Bytes}
    (h : a ∈ inputs H (xs.mapM f)) :
    ∃ x ∈ xs, a ∈ inputs H (f x) := by
  induction xs with
  | nil => change a ∈ [] at h; cases h
  | cons x xs ih =>
      simp only [List.mapM_cons] at h
      rcases inputs_bind_mem' h with head | rest
      · exact ⟨x,List.mem_cons_self,head⟩
      · rcases inputs_bind_mem' rest with tail | done
        · obtain ⟨y,hy,ha⟩ := ih tail
          exact ⟨y,List.mem_cons_of_mem _ hy,ha⟩
        · change a ∈ [] at done; cases done

private theorem inputs_walk_strict {H : Bytes → Digest} {step : Nat → Node → Query Node}
    {start : Nat} {v : Node} {n : Nat} {a : Bytes}
    (h : a ∈ inputs H (WotsC.walk step start v n))
    (all : ∀ i x b, b ∈ inputs H (step i x) → IsKeygenInputStrict b) :
    IsKeygenInputStrict a := by
  induction n generalizing start v with
  | zero => change a ∈ [] at h; cases h
  | succ n ih =>
      simp only [WotsC.walk] at h
      rcases inputs_bind_mem' h with head | tail
      · exact all start v a head
      · exact ih tail

private theorem inputs_tree_strict {H : Bytes → Digest}
    {leaf : Nat → Query Node} {parent : Nat → Nat → Node → Node → Query Node}
    {h i : Nat} {a : Bytes}
    (mem : a ∈ inputs H (Oracle.tree leaf parent h i))
    (hl : ∀ j b, b ∈ inputs H (leaf j) → IsKeygenInputStrict b)
    (hp : ∀ lv j l r b, b ∈ inputs H (parent lv j l r) → IsKeygenInputStrict b) :
    IsKeygenInputStrict a := by
  induction h generalizing i with
  | zero => exact hl i a mem
  | succ h ih =>
      simp only [Oracle.tree] at mem
      rcases inputs_bind_mem' mem with left | rest
      · exact ih left
      · rcases inputs_bind_mem' rest with right | top
        · exact ih right
        · exact hp (h+1) i _ _ a top

private theorem sfLeaf_strict (H : Bytes → Digest) (r : Phase)
    (k : StatefulSecretKey) (loc : Location) {a : Bytes}
    (mem : a ∈ inputs H (sfLeaf (query r) k loc)) :
    IsKeygenInputStrict a := by
  unfold sfLeaf at mem
  rcases inputs_bind_mem' mem with tips | pkCall
  · obtain ⟨c,_,hc⟩ := inputs_mapM_mem' tips
    rcases inputs_bind_mem' hc with sec | walk
    · unfold sfSecret at sec
      rw [inputs_query_map',List.mem_singleton] at sec
      subst sec
      exact stateful_strict k.publicKey.seed loc.position
        (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32) k.skSeed.val
        (by simp [StatefulRole.fields])
    · exact inputs_walk_strict walk fun j x b hb => by
        change b ∈ inputs H (truncate16 <$> query r
          (paddedSeed k.publicKey.seed ++ addressBytes loc.position (.chain c.toUInt32 j.toUInt32) ++ x.val)) at hb
        rw [inputs_query_map',List.mem_singleton] at hb
        subst hb
        exact stateful_strict k.publicKey.seed loc.position
          (.chain c.toUInt32 j.toUInt32) x.val (by simp [StatefulRole.fields])
  · rw [inputs_query_map',List.mem_singleton] at pkCall
    subst pkCall
    exact stateful_strict k.publicKey.seed loc.position .wotsPk _ (by simp [StatefulRole.fields])

private theorem fxValue_strict (H : Bytes → Digest) (r : Phase)
    (k : StatefulSecretKey) (loc : Location) (n : Nat) {a : Bytes}
    (mem : a ∈ inputs H (fxValue (query r) k loc n)) :
    IsKeygenInputStrict a := by
  induction n generalizing loc with
  | zero => exact sfLeaf_strict H r k loc mem
  | succ n ih =>
      simp only [fxValue] at mem
      split at mem
      · exact sfLeaf_strict H r k loc mem
      · rcases inputs_bind_mem' mem with left | rest
        · exact ih _ left
        · rcases inputs_bind_mem' rest with right | top
          · exact ih _ right
          · change a ∈ inputs H (truncate16 <$> query r
              (paddedSeed k.publicKey.seed ++ addressBytes loc.position .tree ++ _)) at top
            rw [inputs_query_map',List.mem_singleton] at top
            subst top
            exact stateful_strict k.publicKey.seed loc.position .tree _ (by simp [StatefulRole.fields])

private theorem slLeaf_top_strict (H : Bytes → Digest) (r : Phase)
    (seed sk : Node) (i : Nat) {a : Bytes}
    (mem : a ∈ inputs H (slLeaf (query r) seed sk ⟨4,0⟩ i)) :
    IsKeygenInputStrict a := by
  unfold slLeaf at mem
  rcases inputs_bind_mem' mem with tips | pkCall
  · obtain ⟨c,_,hc⟩ := inputs_mapM_mem' tips
    rcases inputs_bind_mem' hc with sec | walk
    · unfold slSecret tweak at sec
      rw [inputs_query_map',List.mem_singleton] at sec
      subst sec
      exact stateless_top_strict seed (.wotsPrf i.toUInt32 c.toUInt32) sk.val
        (by simp [StatelessRole.fields])
    · exact inputs_walk_strict walk fun j x b hb => by
        unfold slStep tweak at hb
        rw [inputs_query_map',List.mem_singleton] at hb
        subst hb
        exact stateless_top_strict seed (.chain i.toUInt32 c.toUInt32 j.toUInt32) x.val
          (by simp [StatelessRole.fields])
  · unfold tweak at pkCall
    rw [inputs_query_map',List.mem_singleton] at pkCall
    subst pkCall
    exact stateless_top_strict seed (.wotsPk i.toUInt32) _ (by simp [StatelessRole.fields])

/-- Every raw SHA-256 input queried by `Oracle.generateKey` satisfies `IsKeygenInputStrict`. -/
theorem generateKey_inputs_strict (H : Bytes → Digest) (sk prf seed : Node) (layout : Layout)
    {a : Bytes} (mem : a ∈ inputs H (Oracle.generateKey (query .keygen) sk prf seed layout)) :
    IsKeygenInputStrict a := by
  have hpure : ∀ {γ : Type} (v : γ), inputs H (pure v : Query γ) = [] := fun _ => rfl
  have split : inputs H (Oracle.generateKey (query .keygen) sk prf seed layout) =
      inputs H (Oracle.tree (slLeaf (query .keygen) seed sk ⟨4,0⟩)
        (slParent (query .keygen) seed ⟨4,0⟩) Params.xmssHeight 0) ++
      inputs H (fxValue (query .keygen)
        ⟨sk,prf,layout,⟨seed,(Oracle.tree (slLeaf (query .keygen) seed sk ⟨4,0⟩)
          (slParent (query .keygen) seed ⟨4,0⟩) Params.xmssHeight 0).read H,seed⟩⟩
        Fxmss.root layout.depth) := by
    simp only [Oracle.generateKey,inputs_bind,hpure,List.append_nil]
  rw [split] at mem
  rcases List.mem_append.mp mem with sl | sf
  · refine inputs_tree_strict sl (fun j b hb => slLeaf_top_strict H .keygen seed sk j hb) ?_
    intro lv j l r b hb
    unfold slParent tweak at hb
    rw [inputs_query_map',List.mem_singleton] at hb
    subst hb
    exact stateless_top_strict seed (.xmss lv.toUInt32 j.toUInt32) (l.val ++ r.val)
      (by simp [StatelessRole.fields])
  · exact fxValue_strict H .keygen _ Fxmss.root layout.depth sf

/-! ### Non-keygen disjointness of stateless signing calls -/

/-- Stateless HMAC inner input (`skPrf ++ 0^48` XOR `0x36`) is unconditionally non-keygen. -/
theorem sl_hmac_inner_not_keygen (prf : Node) (input : Bytes) :
    ¬ IsKeygenInputStrict ((prf.val ++ List.replicate 48 0).map (· ^^^ 0x36) ++ input) := by
  intro ⟨hpad,_⟩
  have h0 := congrArg (fun xs => xs[0]?) hpad
  have h1 : ((prf.val ++ List.replicate 48 0).map (· ^^^ 0x36) ++ input).drop 16 =
      List.replicate 48 (0 ^^^ 0x36) ++ input := by
    rw [List.map_append,List.append_assoc,List.drop_append]
    simp [prf.property]
  rw [h1] at h0
  simp at h0

/-- Stateless HMAC outer input (`skPrf ++ 0^48` XOR `0x5c`) is unconditionally non-keygen. -/
theorem sl_hmac_outer_not_keygen (prf : Node) (inner : Digest) :
    ¬ IsKeygenInputStrict ((prf.val ++ List.replicate 48 0).map (· ^^^ 0x5c) ++ inner.val) := by
  intro ⟨hpad,_⟩
  have h0 := congrArg (fun xs => xs[0]?) hpad
  have h1 : ((prf.val ++ List.replicate 48 0).map (· ^^^ 0x5c) ++ inner.val).drop 16 =
      List.replicate 48 (0 ^^^ 0x5c) ++ inner.val := by
    rw [List.map_append,List.append_assoc,List.drop_append]
    simp [prf.property]
  rw [h1] at h0
  simp at h0

/-- Stateless selection outer input (length 68 < 74) is unconditionally non-keygen. -/
theorem sl_selection_outer_not_keygen (r seed : Node) (inner : Digest) :
    ¬ IsKeygenInputStrict (r.val ++ seed.val ++ inner.val ++ [0,0,0,0]) := by
  intro ⟨_,tag,h73,_⟩
  have hlen : (r.val ++ seed.val ++ inner.val ++ [0,0,0,0]).length = 68 := by
    simp [r.property,seed.property,inner.property]
  rw [List.getElem?_eq_none (by omega)] at h73
  cases h73

/-- Explicit accidental-alias boundary for stateless `selection` inner input:
    it is disjoint from every keygen input whenever `pk.seed ≠ 0^128` or `pk.slRoot ≠ 0^128`. -/
theorem sl_selection_inner_not_keygen_of_nonzero (r seed slRoot : Node) (framed : Bytes)
    (nonzero : seed.val ≠ List.replicate 16 0 ∨ slRoot.val ≠ List.replicate 16 0) :
    ¬ IsKeygenInputStrict (r.val ++ seed.val ++ slRoot.val ++ framed) := by
  intro ⟨hpad,_⟩
  have hdrop : (r.val ++ seed.val ++ slRoot.val ++ framed).drop 16 =
      seed.val ++ slRoot.val ++ framed := by
    rw [List.append_assoc,List.append_assoc,List.drop_append]
    simp [r.property]
  rw [hdrop] at hpad
  have hseed : seed.val = List.replicate 16 0 := by
    have h1 := congrArg (List.take 16) hpad
    rw [List.take_take,Nat.min_eq_left (by decide : 16 ≤ 48),List.take_replicate] at h1
    rw [List.append_assoc,List.take_append] at h1
    have htake : seed.val.take 16 = seed.val := List.take_of_length_le (by simp [seed.property])
    simpa [seed.property,htake,Nat.min_eq_left (by decide : 16 ≤ 48)] using h1
  have hroot : slRoot.val = List.replicate 16 0 := by
    have h2 := congrArg (fun xs => (xs.drop 16).take 16) hpad
    have hdrop1 : (List.take 48 (seed.val ++ (slRoot.val ++ framed))).drop 16 =
        List.take 32 (slRoot.val ++ framed) := by
      rw [List.take_append,List.drop_append]
      simp [seed.property]
    rw [List.append_assoc,hdrop1,List.take_take,Nat.min_eq_left (by decide : 16 ≤ 32),
        List.take_append,List.drop_replicate,List.take_replicate] at h2
    have htake : slRoot.val.take 16 = slRoot.val := List.take_of_length_le (by simp [slRoot.property])
    simpa [slRoot.property,htake] using h2
  rcases nonzero with h | h
  · exact h hseed
  · exact h hroot

/-- Any FORS hash input (roles `.forsTree`, `.forsRoots`, `.forsPrf`, tags `3, 4, 6`)
    is unconditionally disjoint from every keygen input. -/
theorem sl_fors_role_not_keygen (seed : Node) (p : Position) (role : StatelessRole) (payload : Bytes)
    (hfors : role.fields.tag = 3 ∨ role.fields.tag = 4 ∨ role.fields.tag = 6) :
    ¬ IsKeygenInputStrict (paddedSeed seed ++ statelessAddressBytes p role ++ payload) := by
  intro ⟨_,tag,h73,htag⟩
  have hpad : (paddedSeed seed).length = 64 := by simp [paddedSeed,seed.property]
  have hactual : (paddedSeed seed ++ statelessAddressBytes p role ++ payload)[73]? =
      some role.fields.tag := by
    rw [List.append_assoc,List.getElem?_append_right (by omega)]
    unfold statelessAddressBytes
    simpa [hpad] using packAddress_getElem?_9' p role.fields payload
  rw [hactual] at h73
  cases h73
  rcases hfors with h | h | h <;> rw [h] at htag <;> simp at htag

/-- Any lower-layer XMSS hash input (`p.height ≠ 4`, roles `.chain`, `.wotsPk`, `.xmss`, `.wotsPrf`)
    is unconditionally disjoint from every keygen input. -/
theorem sl_lower_xmss_not_keygen (seed : Node) (p : Position) (role : StatelessRole) (payload : Bytes)
    (hxmss : role.fields.tag = 0 ∨ role.fields.tag = 1 ∨ role.fields.tag = 2 ∨ role.fields.tag = 5)
    (lower : p.height ≠ 4) :
    ¬ IsKeygenInputStrict (paddedSeed seed ++ statelessAddressBytes p role ++ payload) := by
  intro ⟨_,tag,h73,htag⟩
  have hpad : (paddedSeed seed).length = 64 := by simp [paddedSeed,seed.property]
  have hactual73 : (paddedSeed seed ++ statelessAddressBytes p role ++ payload)[73]? =
      some role.fields.tag := by
    rw [List.append_assoc,List.getElem?_append_right (by omega)]
    unfold statelessAddressBytes
    simpa [hpad] using packAddress_getElem?_9' p role.fields payload
  have hactual64 : (paddedSeed seed ++ statelessAddressBytes p role ++ payload)[64]? =
      some p.height := by
    rw [List.append_assoc,List.getElem?_append_right (by omega)]
    unfold statelessAddressBytes
    simpa [hpad] using packAddress_getElem?_0 p role.fields payload
  rw [hactual73] at h73
  cases h73
  rcases htag with hsf | ⟨_,h64⟩
  · rcases hxmss with h | h | h | h <;> rw [h] at hsf <;> simp at hsf
  · rw [hactual64] at h64
    exact lower (Option.some.inj h64)

/-- Internal domain separation: FORS inputs (`tag ∈ {3, 4, 6}`) and XMSS inputs
    (`tag ∈ {0, 1, 2, 5}`) are unconditionally disjoint. -/
theorem fors_xmss_inputs_disjoint (seed : Node) (p₁ p₂ : Position)
    (r₁ r₂ : StatelessRole) (pay₁ pay₂ : Bytes)
    (hfors : r₁.fields.tag = 3 ∨ r₁.fields.tag = 4 ∨ r₁.fields.tag = 6)
    (hxmss : r₂.fields.tag = 0 ∨ r₂.fields.tag = 1 ∨ r₂.fields.tag = 2 ∨ r₂.fields.tag = 5) :
    paddedSeed seed ++ statelessAddressBytes p₁ r₁ ++ pay₁ ≠
      paddedSeed seed ++ statelessAddressBytes p₂ r₂ ++ pay₂ := by
  intro eq
  have hpad : (paddedSeed seed).length = 64 := by simp [paddedSeed,seed.property]
  have h73 := congrArg (fun xs => xs[73]?) eq
  have hL : (paddedSeed seed ++ statelessAddressBytes p₁ r₁ ++ pay₁)[73]? = some r₁.fields.tag := by
    rw [List.append_assoc,List.getElem?_append_right (by omega)]
    unfold statelessAddressBytes
    simpa [hpad] using packAddress_getElem?_9' p₁ r₁.fields pay₁
  have hR : (paddedSeed seed ++ statelessAddressBytes p₂ r₂ ++ pay₂)[73]? = some r₂.fields.tag := by
    rw [List.append_assoc,List.getElem?_append_right (by omega)]
    unfold statelessAddressBytes
    simpa [hpad] using packAddress_getElem?_9' p₂ r₂.fields pay₂
  rw [hL,hR] at h73
  have htag := Option.some.inj h73
  rcases hfors with h1 | h1 | h1 <;> rcases hxmss with h2 | h2 | h2 | h2 <;> simp_all

/-- Internal domain separation: XMSS inputs at distinct layers (`p₁.height ≠ p₂.height`)
    are unconditionally disjoint. -/
theorem xmss_distinct_layers_disjoint (seed : Node) (p₁ p₂ : Position)
    (r₁ r₂ : StatelessRole) (pay₁ pay₂ : Bytes)
    (diffLayer : p₁.height ≠ p₂.height) :
    paddedSeed seed ++ statelessAddressBytes p₁ r₁ ++ pay₁ ≠
      paddedSeed seed ++ statelessAddressBytes p₂ r₂ ++ pay₂ := by
  intro eq
  have hpad : (paddedSeed seed).length = 64 := by simp [paddedSeed,seed.property]
  have h64 := congrArg (fun xs => xs[64]?) eq
  have hL : (paddedSeed seed ++ statelessAddressBytes p₁ r₁ ++ pay₁)[64]? = some p₁.height := by
    rw [List.append_assoc,List.getElem?_append_right (by omega)]
    unfold statelessAddressBytes
    simpa [hpad] using packAddress_getElem?_0 p₁ r₁.fields pay₁
  have hR : (paddedSeed seed ++ statelessAddressBytes p₂ r₂ ++ pay₂)[64]? = some p₂.height := by
    rw [List.append_assoc,List.getElem?_append_right (by omega)]
    unfold statelessAddressBytes
    simpa [hpad] using packAddress_getElem?_0 p₂ r₂.fields pay₂
  rw [hL,hR] at h64
  exact diffLayer (Option.some.inj h64)

/-! ### Intentional Keygen Cache Replays: Layer-4 XMSS Signing -/

private theorem same_read_inputs_phase_tree (H : Bytes → Digest)
    {leaf₁ leaf₂ : Nat → Query Node} {par₁ par₂ : Nat → Nat → Node → Node → Query Node}
    (hl : ∀ i, (leaf₁ i).read H = (leaf₂ i).read H ∧ inputs H (leaf₁ i) = inputs H (leaf₂ i))
    (hp : ∀ h i l r, (par₁ h i l r).read H = (par₂ h i l r).read H ∧
      inputs H (par₁ h i l r) = inputs H (par₂ h i l r))
    (h i : Nat) :
    (Oracle.tree leaf₁ par₁ h i).read H = (Oracle.tree leaf₂ par₂ h i).read H ∧
    inputs H (Oracle.tree leaf₁ par₁ h i) = inputs H (Oracle.tree leaf₂ par₂ h i) := by
  induction h generalizing i with
  | zero => exact hl i
  | succ h ih =>
      obtain ⟨rL,iL⟩ := ih (2*i)
      obtain ⟨rR,iR⟩ := ih (2*i+1)
      obtain ⟨rP,iP⟩ := hp (h+1) i ((Oracle.tree leaf₂ par₂ h (2*i)).read H)
        ((Oracle.tree leaf₂ par₂ h (2*i+1)).read H)
      simp only [Oracle.tree,read_bind,inputs_bind,rL,rR,iL,iR,rP,iP,and_self]

private theorem tree_contains_subtree (H : Bytes → Digest)
    (leaf : Nat → Query Node) (parent : Nat → Nat → Node → Node → Query Node)
    (h i : Nat) :
    inputs H (Oracle.tree leaf parent h (2*i)) ⊆ inputs H (Oracle.tree leaf parent (h+1) i) ∧
    inputs H (Oracle.tree leaf parent h (2*i+1)) ⊆ inputs H (Oracle.tree leaf parent (h+1) i) := by
  simp only [Oracle.tree,inputs_bind]
  exact ⟨List.subset_append_left ..,
    List.Subset.trans (List.subset_append_left ..) (List.subset_append_right ..)⟩

private theorem path_reuses_tree (H : Bytes → Digest)
    (leaf : Nat → Query Node) (parent : Nat → Nat → Node → Node → Query Node)
    (lv i n : Nat) :
    inputs H (Oracle.path leaf parent lv i n) ⊆
      inputs H (Oracle.tree leaf parent (lv + n) (i / 2^n)) := by
  induction n generalizing lv i with
  | zero =>
      intro a ha
      change a ∈ [] at ha
      cases ha
  | succ n ih =>
      simp only [Oracle.path,inputs_bind]
      have hpure : ∀ v : List Node, inputs H (pure v : Query (List Node)) = [] := fun _ => rfl
      simp only [hpure,List.append_nil]
      have hsub1 : inputs H (Oracle.tree leaf parent lv (if i % 2 = 0 then i + 1 else i - 1)) ⊆
          inputs H (Oracle.tree leaf parent (lv + 1) (i / 2)) := by
        have ⟨hL,hR⟩ := tree_contains_subtree H leaf parent lv (i / 2)
        by_cases heven : i % 2 = 0
        · simp only [heven,ite_true]
          have : i + 1 = 2 * (i / 2) + 1 := by omega
          rwa [this]
        · simp only [heven,ite_false]
          have : i - 1 = 2 * (i / 2) := by omega
          rwa [this]
      have hup : ∀ (m j : Nat), inputs H (Oracle.tree leaf parent (lv + 1) j) ⊆
          inputs H (Oracle.tree leaf parent (lv + 1 + m) (j / 2^m)) := by
        intro m
        induction m with
        | zero => intro j; simp [List.Subset.refl]
        | succ m ihm =>
            intro j
            have h1 := ihm j
            have ⟨hL,hR⟩ := tree_contains_subtree H leaf parent (lv + 1 + m) ((j / 2^m) / 2)
            have hstep : inputs H (Oracle.tree leaf parent (lv + 1 + m) (j / 2^m)) ⊆
                inputs H (Oracle.tree leaf parent (lv + 1 + m + 1) ((j / 2^m) / 2)) := by
              by_cases he : (j / 2^m) % 2 = 0
              · have : 2 * ((j / 2^m) / 2) = j / 2^m := by omega
                rwa [this] at hL
              · have : 2 * ((j / 2^m) / 2) + 1 = j / 2^m := by omega
                rwa [this] at hR
            have hdiv : (j / 2^m) / 2 = j / 2^(m+1) := by
              rw [Nat.div_div_eq_div_mul,Nat.pow_succ]
            have hadd : lv + 1 + m + 1 = lv + 1 + (m + 1) := by omega
            rw [hdiv,hadd] at hstep
            exact List.Subset.trans h1 hstep
      have hleft : inputs H (Oracle.tree leaf parent lv (if i % 2 = 0 then i + 1 else i - 1)) ⊆
          inputs H (Oracle.tree leaf parent (lv + (n + 1)) (i / 2^(n + 1))) := by
        have h2 := List.Subset.trans hsub1 (hup n (i / 2))
        have hdiv : (i / 2) / 2^n = i / 2^(n+1) := by
          rw [Nat.div_div_eq_div_mul,Nat.mul_comm,← Nat.pow_succ]
        have hadd : lv + 1 + n = lv + (n + 1) := by omega
        rwa [hdiv,hadd] at h2
      have hright : inputs H (Oracle.path leaf parent (lv + 1) (i / 2) n) ⊆
          inputs H (Oracle.tree leaf parent (lv + (n + 1)) (i / 2^(n + 1))) := by
        have h3 := ih (lv + 1) (i / 2)
        have hdiv : (i / 2) / 2^n = i / 2^(n+1) := by
          rw [Nat.div_div_eq_div_mul,Nat.mul_comm,← Nat.pow_succ]
        have hadd : lv + 1 + n = lv + (n + 1) := by omega
        rwa [hdiv,hadd] at h3
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact hleft h
      · exact hright h

private theorem slLeaf_phase_eq (H : Bytes → Digest) (r q : Phase)
    (seed sk : Node) (p : Position) (i : Nat) :
    (slLeaf (query r) seed sk p i).read H = (slLeaf (query q) seed sk p i).read H ∧
    inputs H (slLeaf (query r) seed sk p i) = inputs H (slLeaf (query q) seed sk p i) := by
  have hwalk : ∀ c start v n,
      (WotsC.walk (slStep (query r) seed ⟨p,i⟩ c) start v n).read H =
      (WotsC.walk (slStep (query q) seed ⟨p,i⟩ c) start v n).read H ∧
      inputs H (WotsC.walk (slStep (query r) seed ⟨p,i⟩ c) start v n) =
      inputs H (WotsC.walk (slStep (query q) seed ⟨p,i⟩ c) start v n) := by
    intro c start v n
    induction n generalizing start v with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
        have hs : (slStep (query r) seed ⟨p,i⟩ c start v).read H =
            (slStep (query q) seed ⟨p,i⟩ c start v).read H ∧
            inputs H (slStep (query r) seed ⟨p,i⟩ c start v) =
            inputs H (slStep (query q) seed ⟨p,i⟩ c start v) := ⟨rfl,rfl⟩
        simp only [WotsC.walk,read_bind,inputs_bind,hs.1,hs.2,(ih _ _).1,(ih _ _).2,and_self]
  have hmapM : ∀ xs : List Nat,
      (xs.mapM fun c => slSecret (query r) seed sk ⟨p,i⟩ c >>= fun v =>
        WotsC.walk (slStep (query r) seed ⟨p,i⟩ c) 0 v 15).read H =
      (xs.mapM fun c => slSecret (query q) seed sk ⟨p,i⟩ c >>= fun v =>
        WotsC.walk (slStep (query q) seed ⟨p,i⟩ c) 0 v 15).read H ∧
      inputs H (xs.mapM fun c => slSecret (query r) seed sk ⟨p,i⟩ c >>= fun v =>
        WotsC.walk (slStep (query r) seed ⟨p,i⟩ c) 0 v 15) =
      inputs H (xs.mapM fun c => slSecret (query q) seed sk ⟨p,i⟩ c >>= fun v =>
        WotsC.walk (slStep (query q) seed ⟨p,i⟩ c) 0 v 15) := by
    intro xs
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons c cs ih =>
        have hsec : (slSecret (query r) seed sk ⟨p,i⟩ c).read H =
            (slSecret (query q) seed sk ⟨p,i⟩ c).read H ∧
            inputs H (slSecret (query r) seed sk ⟨p,i⟩ c) =
            inputs H (slSecret (query q) seed sk ⟨p,i⟩ c) := ⟨rfl,rfl⟩
        have hw := hwalk c 0 ((slSecret (query q) seed sk ⟨p,i⟩ c).read H) 15
        simp only [List.mapM_cons,read_bind,inputs_bind,hsec.1,hsec.2,hw.1,hw.2,ih.1,ih.2,and_self]
  unfold slLeaf
  have hm := hmapM (List.range 35)
  refine ⟨?_,?_⟩
  · simp only [read_bind,hm.1]; rfl
  · simp only [inputs_bind,hm.1,hm.2,tweak,inputs_query_map']

/-- **Intentional keygen cache replay (Layer-4 XMSS authentication path):**
    For any leaf `keypair < 512`, every raw SHA-256 input in the Layer-4 XMSS
    authentication path (`Oracle.path` at `⟨4, 0⟩`) is an intentional replay of
    an input already queried by `Oracle.generateKey`. -/
theorem sl_top_xmss_path_reuses_keygen (H : Bytes → Digest)
    (sk prf seed : Node) (layout : Layout) (keypair : Nat) (lt : keypair < 512) :
    inputs H (Oracle.path (slLeaf (query .signing) seed sk ⟨4,0⟩)
      (slParent (query .signing) seed ⟨4,0⟩) 0 keypair Params.xmssHeight) ⊆
      inputs H (Oracle.generateKey (query .keygen) sk prf seed layout) := by
  have hp := path_reuses_tree H (slLeaf (query .signing) seed sk ⟨4,0⟩)
    (slParent (query .signing) seed ⟨4,0⟩) 0 keypair Params.xmssHeight
  have hdiv : keypair / 2^Params.xmssHeight = 0 := Nat.div_eq_of_lt (by simpa [Params.xmssHeight] using lt)
  rw [Nat.zero_add,hdiv] at hp
  have hsame := same_read_inputs_phase_tree H
    (par₁ := slParent (query .signing) seed ⟨4,0⟩)
    (par₂ := slParent (query .keygen) seed ⟨4,0⟩)
    (fun i => slLeaf_phase_eq H .signing .keygen seed sk ⟨4,0⟩ i)
    (fun _ _ _ _ => ⟨rfl,rfl⟩)
    Params.xmssHeight 0
  rw [hsame.2] at hp
  have hkg : inputs H (Oracle.tree (slLeaf (query .keygen) seed sk ⟨4,0⟩)
      (slParent (query .keygen) seed ⟨4,0⟩) Params.xmssHeight 0) ⊆
      inputs H (Oracle.generateKey (query .keygen) sk prf seed layout) := by
    have hpure : ∀ {γ : Type} (v : γ), inputs H (pure v : Query γ) = [] := fun _ => rfl
    simp only [Oracle.generateKey,inputs_bind,hpure,List.append_nil]
    exact List.subset_append_left ..
  exact List.Subset.trans hp hkg

end Shrincs.Security.Work
