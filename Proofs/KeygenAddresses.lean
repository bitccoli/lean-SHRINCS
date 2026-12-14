import Proofs.PrivateDraws
import Proofs.SampledReduction
import Proofs.Address

namespace Shrincs.Security.Work
open Shared Replay Oracle
set_option maxRecDepth 4096

def inputAddress (input : Bytes) := (input.drop 64).take 22

theorem padded_address (seed : Node) (p : Position) (r : StatefulRole) (tail : Bytes) :
    inputAddress (paddedSeed seed ++ addressBytes p r ++ tail) = addressBytes p r := by
  have padded : (paddedSeed seed).length = 64 := by simp [paddedSeed,seed.property]
  have addr : (addressBytes p r).length = 22 := by
    rfl
  rw [List.append_assoc]
  simp only [inputAddress,List.drop_left' padded,List.take_left' addr]

def addresses (H : Bytes → Digest) (p : Query α) :=
  (p.audit H).2.map (inputAddress ∘ Entry.input)

@[simp] theorem addresses_bind (H : Bytes → Digest) (p : Query α) (f : α → Query β) :
    addresses H (p >>= f) = addresses H p ++ addresses H (f (p.read H)) := by
  simp [addresses,audit_bind]

@[simp] theorem addresses_pure (H : Bytes → Digest) (a : α) :
    addresses H (pure a : Query α) = [] := rfl

@[simp] theorem addresses_map (H : Bytes → Digest) (p : Query α) (f : α → β) :
    addresses H (f <$> p) = addresses H p := by
  change addresses H (p >>= fun a => pure (f a)) = _
  rw [addresses_bind,addresses_pure,List.append_nil]

private theorem mapM_addresses (H : Bytes → Digest) (items : List α) (f : α → Query β)
    (tags : α → List Bytes) (fixed : ∀ a, addresses H (f a) = tags a) :
    addresses H (items.mapM f) = items.flatMap tags := by
  induction items with
  | nil => rfl
  | cons a rest ih => simp [List.mapM_cons,fixed,ih]

private theorem walk_addresses (H : Bytes → Digest) (step : Nat → Node → Query Node)
    (tag : Nat → Bytes) (fixed : ∀ i x, addresses H (step i x) = [tag i])
    (start n : Nat) (x : Node) :
    addresses H (WotsC.walk step start x n) =
      (List.range' start n).map tag := by
  induction n generalizing start x with
  | zero => rfl
  | succ n ih => simp [WotsC.walk,fixed,ih,List.range'_succ]

private def leafRoles (shape depth : UInt8) (c : Nat) : List StatefulRole :=
  .prf shape depth c.toUInt32 :: ((List.range 15).map fun j => .chain c.toUInt32 j.toUInt32)

def wotsAddresses (k : StatefulSecretKey) (p : Position) : List Bytes :=
  (List.range 32).flatMap (fun c => (leafRoles k.layout.shape.tag k.layout.depth.toUInt8 c).map (addressBytes p)) ++
    [addressBytes p .wotsPk]

theorem leaf_addresses (H : Bytes → Digest) (r : Phase) (k : StatefulSecretKey) (loc : Location) :
    addresses H (sfLeaf (query r) k loc) = wotsAddresses k loc.position := by
  let seed := k.publicKey.seed
  let p := loc.position
  have fixed (c : Nat) :
      addresses H (sfSecret (query r) k p c >>= fun x =>
        WotsC.walk (sfStep (query r) seed p c) 0 x 15) =
        (leafRoles k.layout.shape.tag k.layout.depth.toUInt8 c).map (addressBytes p) := by
    rw [addresses_bind]
    have firstAddress : addresses H (sfSecret (query r) k p c) =
        [addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32)] := by
      simp only [sfSecret,addresses_map]
      exact congrArg (· :: []) (padded_address ..)
    rw [firstAddress,walk_addresses H _ (fun j => addressBytes p (.chain c.toUInt32 j.toUInt32))]
    · rfl
    · intro i x
      change [inputAddress (paddedSeed seed ++ addressBytes p (.chain c.toUInt32 i.toUInt32) ++ x.val)] = _
      rw [padded_address]
  simp only [sfLeaf,wotsAddresses,addresses_bind,addresses_map]
  rw [mapM_addresses H _ _ _ fixed]
  change _ ++ [inputAddress (paddedSeed seed ++ addressBytes p .wotsPk ++ _)] = _
  rw [padded_address]

private theorem flat_nodup {α β : Type} {items : List α} {f : α → List β}
    (unique : items.Nodup) (children : ∀ a ∈ items, (f a).Nodup)
    (apart : ∀ a ∈ items, ∀ b ∈ items, a ≠ b → ∀ y ∈ f a, y ∉ f b) :
    (items.flatMap f).Nodup := by
  induction items with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.nodup_cons.mp unique
    simp only [List.flatMap_cons,List.nodup_append]
    refine ⟨children _ List.mem_cons_self,
      ih tail (fun x hx => children _ (List.mem_cons_of_mem _ hx))
        (fun x hx y hy => apart _ (List.mem_cons_of_mem _ hx) _ (List.mem_cons_of_mem _ hy)),?_⟩
    intro y hy z hz eq
    subst z
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hz
    exact apart a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
      (fun eq => head (eq.symm ▸ hb)) y hy h

private theorem uint32_small {a b : Nat} (ha : a < 32) (hb : b < 32)
    (h : a.toUInt32 = b.toUInt32) : a = b := by
  have eq := congrArg UInt32.toNat h
  simpa [Nat.mod_eq_of_lt (show a < 2^32 by omega),
    Nat.mod_eq_of_lt (show b < 2^32 by omega)] using eq

private theorem chainCoord {shape depth : UInt8} {c : Nat} {r : StatefulRole}
    (h : r ∈ leafRoles shape depth c) :
    (∃ s, r = .chain c.toUInt32 s) ∨ r = .prf shape depth c.toUInt32 := by
  rcases List.mem_cons.mp h with eq | hm
  · exact Or.inr eq
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact Or.inl ⟨_,rfl⟩

theorem wots_addresses_unique (k : StatefulSecretKey) (p : Position) :
    (wotsAddresses k p).Nodup := by
  unfold wotsAddresses
  rw [List.nodup_append]
  refine ⟨flat_nodup List.nodup_range ?_ ?_,by simp,?_⟩
  · intro c _
    apply List.pairwise_map.mpr
    have distinctRoles : (leafRoles k.layout.shape.tag k.layout.depth.toUInt8 c).Nodup := by
      unfold leafRoles
      rw [List.nodup_cons]
      refine ⟨?_,?_⟩
      · intro h
        obtain ⟨j,_,bad⟩ := List.mem_map.mp h
        cases bad
      · apply List.pairwise_map.mpr
        exact (List.nodup_range (n := 15)).imp_of_mem (fun {a b} ha hb ne eq =>
          ne (uint32_small (by have := List.mem_range.mp ha; omega) (by have := List.mem_range.mp hb; omega)
            (StatefulRole.chain.inj eq).2))
    exact distinctRoles.imp (fun ne eq => ne (statefulAddress_injective eq).2)
  · intro a ha b hb ne word left right
    obtain ⟨ra,hra,eqA⟩ := List.mem_map.mp left
    obtain ⟨rb,hrb,eqB⟩ := List.mem_map.mp right
    have eq := (statefulAddress_injective (eqA.trans eqB.symm)).2
    subst rb
    rcases chainCoord hra with ⟨s,hs⟩ | hp <;>
      rcases chainCoord hrb with ⟨t,ht⟩ | hq
    · exact ne (uint32_small (List.mem_range.mp ha) (List.mem_range.mp hb)
        (StatefulRole.chain.inj (hs.symm.trans ht)).1)
    · cases hs.symm.trans hq
    · cases hp.symm.trans ht
    · exact ne (uint32_small (List.mem_range.mp ha) (List.mem_range.mp hb)
        (StatefulRole.prf.inj (hp.symm.trans hq)).2.2)
  · intro word mem value singleton same
    subst value
    obtain ⟨c,_,role⟩ := List.mem_flatMap.mp mem
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp role
    have bad := (statefulAddress_injective (eq.trans (List.mem_singleton.mp singleton))).2
    subst r
    rcases chainCoord hr with ⟨s,hs⟩ | hp <;> contradiction

private def sites (shape : TreeShape) (p : Location) : Nat → List (Location × Bool)
  | 0 => [(p,true)]
  | n+1 => if shape = .ux ∧ p.index = 1 then [(p,true)]
    else sites shape (Fxmss.child p 0) n ++ sites shape (Fxmss.child p 1) n ++ [(p,false)]

private def siteAddresses (k : StatefulSecretKey) (s : Location × Bool) :=
  if s.2 then wotsAddresses k s.1.position else [addressBytes s.1.position .tree]

theorem tree_addresses (H : Bytes → Digest) (r : Phase) (k : StatefulSecretKey) (p : Location) (n : Nat) :
    addresses H (fxValue (query r) k p n) =
      (sites k.layout.shape p n).flatMap (siteAddresses k) := by
  induction n generalizing p with
  | zero => simp [fxValue,sites,siteAddresses,leaf_addresses]
  | succ n ih =>
    simp only [fxValue,sites]
    split
    · simp [leaf_addresses,siteAddresses]
    · have parent (x y : Node) :
          addresses H (parentHash (query r) k.publicKey.seed p.position x y) =
            [addressBytes p.position .tree] := by
        change [inputAddress (paddedSeed k.publicKey.seed ++ addressBytes p.position .tree ++ (x.val ++ y.val))] = _
        rw [padded_address]
      simp [ih,parent,siteAddresses,List.append_assoc]

private theorem site_position (k : StatefulSecretKey) {s : Location × Bool} {a : Bytes}
    (mem : a ∈ siteAddresses k s) : ∃ r, a = addressBytes s.1.position r := by
  unfold siteAddresses at mem
  split at mem
  · unfold wotsAddresses at mem
    rcases List.mem_append.mp mem with hm | hp
    · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hm
      obtain ⟨r,_,hr⟩ := List.mem_map.mp hc
      exact ⟨r,hr.symm⟩
    · exact ⟨.wotsPk,List.mem_singleton.mp hp⟩
  · exact ⟨.tree,List.mem_singleton.mp mem⟩

private theorem uxSites_positions :
    ((sites .ux Fxmss.root 8).map (fun s => (s.1.position.height.toNat,s.1.position.index.toNat))).Nodup := by
  decide +kernel

/-- Every hash invocation in the actual depth-eight UXMSS key tree has a
    unique compressed address, uniformly in the hash results and secret seed. -/
theorem ux_tree_unique (H : Bytes → Digest) (r : Phase) (k : StatefulSecretKey)
    (shape : k.layout.shape = .ux) :
    (addresses H (fxValue (query r) k Fxmss.root 8)).Nodup := by
  rw [tree_addresses,shape]
  let ss := sites .ux Fxmss.root 8
  let coordinates := fun (s : Location × Bool) => (s.1.position.height.toNat,s.1.position.index.toNat)
  have distinct : (ss.map coordinates).Nodup := uxSites_positions
  have nodup : ss.Nodup := (List.pairwise_map.mp distinct).imp (fun ne eq => ne (congrArg coordinates eq))
  have inj : ∀ a ∈ ss, ∀ b ∈ ss, a ≠ b → a.1.position ≠ b.1.position := by
    intro a ha b hb ne eq
    have small (s : Location × Bool) (h : s ∈ ss) : s.1.depth ≤ 255 ∧ s.1.index < 2^64 := by
      have verified : (ss.all (fun s => s.1.depth ≤ 255 && s.1.index < 2^64)) = true := by decide +kernel
      exact by simpa using List.all_eq_true.mp verified s h
    have encode (p : Location) (d : p.depth ≤ 255) (i : p.index < 2^64) : p.position.location = p := by
      obtain ⟨depth,index⟩ := p
      dsimp only at d i
      have smallHeight : 255-depth < 2^8 := by omega
      simp only [Location.position,Position.location,UInt8.toNat_ofNat',UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt smallHeight,Nat.mod_eq_of_lt i]
      congr 1
      omega
    have loc (s : Location × Bool) (h : s ∈ ss) : s.1.position.location = s.1 :=
      encode s.1 (small s h).1 (small s h).2
    have same := congrArg Position.location eq
    rw [loc a ha,loc b hb] at same
    have leaf (s : Location × Bool) (hs : s ∈ ss) :
        s.2 = ((s.1.depth == 8) || (s.1.index == 1)) := by
      have verified : ss.all (fun s => s.2 == ((s.1.depth == 8) || (s.1.index == 1))) = true := by decide +kernel
      exact beq_iff_eq.mp (List.all_eq_true.mp verified s hs)
    exact ne (Prod.ext same (by rw [leaf a ha,leaf b hb,same]))
  apply flat_nodup nodup
  · intro a _
    unfold siteAddresses
    split
    · exact wots_addresses_unique ..
    · simp
  · intro a ha b hb ne word ma mb
    obtain ⟨x,hx⟩ := site_position k ma
    obtain ⟨y,hy⟩ := site_position k mb
    exact inj a ha b hb ne ((statefulAddress_injective (hx.symm.trans hy)).1)

/-- For complete samples of the UXMSS tree, no digest is reused via a
    cache hit when the initial table is empty. -/
theorem ux_tree_no_repeat (k : StatefulSecretKey) (shape : k.layout.shape = .ux)
    {ds out tr last} (h : (fxValue (query .keygen) k Fxmss.root 8).sample ⟨[],ds⟩ = some (out,tr,last)) :
    (tr.map Entry.input).Nodup := by
  have tags := ux_tree_unique (ROM.world last).digest .keygen k shape
  unfold addresses at tags
  rw [ROM.sampled_audit h] at tags
  rw [← List.map_map] at tags
  exact (List.pairwise_map.mp tags).imp (fun ne eq => ne (congrArg inputAddress eq))

/-- The complete depth-eight BXMSS tree has distinct leaf and parent sites. -/
private theorem bxSites_positions :
    ((sites .bx Fxmss.root 8).map
      (fun s => (s.1.position.height.toNat,s.1.position.index.toNat))).Nodup := by
  decide +kernel

theorem bx_tree_unique (H : Bytes → Digest) (r : Phase) (k : StatefulSecretKey)
    (shape : k.layout.shape = .bx) :
    (addresses H (fxValue (query r) k Fxmss.root 8)).Nodup := by
  rw [tree_addresses,shape]
  let ss := sites .bx Fxmss.root 8
  let coordinates := fun (s : Location × Bool) =>
    (s.1.position.height.toNat,s.1.position.index.toNat)
  have distinct : (ss.map coordinates).Nodup := bxSites_positions
  have nodup : ss.Nodup :=
    (List.pairwise_map.mp distinct).imp
      (fun ne eq => ne (congrArg coordinates eq))
  have inj : ∀ a ∈ ss, ∀ b ∈ ss, a ≠ b →
      a.1.position ≠ b.1.position := by
    intro a ha b hb ne eq
    have small (s : Location × Bool) (h : s ∈ ss) :
        s.1.depth ≤ 255 ∧ s.1.index < 2^64 := by
      have verified :
          (ss.all (fun s => s.1.depth ≤ 255 && s.1.index < 2^64)) = true := by
        decide +kernel
      exact by simpa using List.all_eq_true.mp verified s h
    have encode (p : Location) (d : p.depth ≤ 255)
        (i : p.index < 2^64) : p.position.location = p := by
      obtain ⟨depth,index⟩ := p
      dsimp only at d i
      have smallHeight : 255-depth < 2^8 := by omega
      simp only [Location.position,Position.location,
        UInt8.toNat_ofNat',UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt smallHeight,Nat.mod_eq_of_lt i]
      congr 1
      omega
    have loc (s : Location × Bool) (h : s ∈ ss) :
        s.1.position.location = s.1 :=
      encode s.1 (small s h).1 (small s h).2
    have same := congrArg Position.location eq
    rw [loc a ha,loc b hb] at same
    have leaf (s : Location × Bool) (hs : s ∈ ss) :
        s.2 = (s.1.depth == 8) := by
      have verified : ss.all (fun s => s.2 == (s.1.depth == 8)) = true := by
        decide +kernel
      exact beq_iff_eq.mp (List.all_eq_true.mp verified s hs)
    exact ne (Prod.ext same (by rw [leaf a ha,leaf b hb,same]))
  apply flat_nodup nodup
  · intro a _
    unfold siteAddresses
    split
    · exact wots_addresses_unique ..
    · simp
  · intro a ha b hb ne word ma mb
    obtain ⟨x,hx⟩ := site_position k ma
    obtain ⟨y,hy⟩ := site_position k mb
    exact inj a ha b hb ne
      ((statefulAddress_injective (hx.symm.trans hy)).1)


private theorem sl_padded (seed : Node) (p : Position) (r : StatelessRole) (tail : Bytes) :
    inputAddress (paddedSeed seed ++ statelessAddressBytes p r ++ tail) = statelessAddressBytes p r := by
  have padded : (paddedSeed seed).length = 64 := by simp [paddedSeed,seed.property]
  have addr : (statelessAddressBytes p r).length = 22 := rfl
  rw [List.append_assoc]
  simp only [inputAddress,List.drop_left' padded,List.take_left' addr]

private def topRoles (i c : Nat) : List StatelessRole :=
  .wotsPrf i.toUInt32 c.toUInt32 ::
    ((List.range 15).map fun j => .chain i.toUInt32 c.toUInt32 j.toUInt32)

private def topLeafAddresses (p : Position) (i : Nat) :=
  (List.range 35).flatMap (fun c => (topRoles i c).map (statelessAddressBytes p)) ++
    [statelessAddressBytes p (.wotsPk i.toUInt32)]

private theorem top_leaf_addresses (H : Bytes → Digest) (phase : Phase) (seed sk : Node)
    (p : Position) (i : Nat) :
    addresses H (slLeaf (query phase) seed sk p i) = topLeafAddresses p i := by
  let s : Stateless.Site := ⟨p,i⟩
  have fixed (c : Nat) :
      addresses H (slSecret (query phase) seed sk s c >>= fun x =>
        WotsC.walk (slStep (query phase) seed s c) 0 x 15) =
        (topRoles i c).map (statelessAddressBytes p) := by
    rw [addresses_bind]
    have head : addresses H (slSecret (query phase) seed sk s c) =
        [statelessAddressBytes p (.wotsPrf i.toUInt32 c.toUInt32)] := by
      simp only [slSecret,tweak,addresses_map]
      exact congrArg (· :: []) (sl_padded ..)
    rw [head,walk_addresses H _ (fun j => statelessAddressBytes p (.chain i.toUInt32 c.toUInt32 j.toUInt32))]
    · rfl
    · intro j x
      change [inputAddress (paddedSeed seed ++ statelessAddressBytes p (.chain i.toUInt32 c.toUInt32 j.toUInt32) ++ x.val)] = _
      rw [sl_padded]
  simp only [slLeaf,tweak,topLeafAddresses,addresses_bind,addresses_map]
  rw [mapM_addresses H _ _ _ fixed]
  change _ ++ [inputAddress (paddedSeed seed ++ statelessAddressBytes p (.wotsPk i.toUInt32) ++ _)] = _
  rw [sl_padded]

private def topSites : Nat → Nat → List (Nat × Nat)
  | 0,i => [(0,i)]
  | h+1,i => topSites h (2*i) ++ topSites h (2*i+1) ++ [(h+1,i)]

private def topSiteAddresses (p : Position) (x : Nat × Nat) :=
  if x.1 = 0 then topLeafAddresses p x.2
  else [statelessAddressBytes p (.xmss x.1.toUInt32 x.2.toUInt32)]

private theorem top_tree_addresses (H : Bytes → Digest) (phase : Phase) (seed sk : Node)
    (p : Position) (h i : Nat) :
    addresses H (Oracle.tree (slLeaf (query phase) seed sk p) (slParent (query phase) seed p) h i) =
      (topSites h i).flatMap (topSiteAddresses p) := by
  induction h generalizing i with
  | zero => simp [Oracle.tree,top_leaf_addresses,topSites,topSiteAddresses]
  | succ h ih =>
    have parent (x y : Node) :
        addresses H (slParent (query phase) seed p (h+1) i x y) =
          [statelessAddressBytes p (.xmss (h+1).toUInt32 i.toUInt32)] := by
      simp only [slParent,tweak,addresses_map]
      exact congrArg (· :: []) (sl_padded ..)
    simp [Oracle.tree,topSites,ih,parent,topSiteAddresses,List.append_assoc]

private theorem topRole_info {i c : Nat} {r : StatelessRole} (h : r ∈ topRoles i c) :
    (∃ j, r = .chain i.toUInt32 c.toUInt32 j) ∨ r = .wotsPrf i.toUInt32 c.toUInt32 := by
  rcases List.mem_cons.mp h with eq | hm
  · exact Or.inr eq
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact Or.inl ⟨_,rfl⟩

private theorem slWord_inj {a b : Nat} (ha : a < 512) (hb : b < 512)
    (h : a.toUInt32 = b.toUInt32) : a = b := by
  have eq := congrArg UInt32.toNat h
  simpa [Nat.mod_eq_of_lt (show a < 2^32 by omega),
    Nat.mod_eq_of_lt (show b < 2^32 by omega)] using eq

private theorem topLeaf_unique (p : Position) (i : Nat) : (topLeafAddresses p i).Nodup := by
  unfold topLeafAddresses
  rw [List.nodup_append]
  refine ⟨flat_nodup List.nodup_range ?_ ?_,by simp,?_⟩
  · intro c _
    apply List.pairwise_map.mpr
    have distinct : (topRoles i c).Nodup := by
      unfold topRoles
      rw [List.nodup_cons]
      refine ⟨?_,?_⟩
      · intro h
        obtain ⟨j,_,bad⟩ := List.mem_map.mp h
        cases bad
      · apply List.pairwise_map.mpr
        exact (List.nodup_range (n := 15)).imp_of_mem (fun {a b} ha hb ne eq =>
          ne (slWord_inj (by have := List.mem_range.mp ha; omega) (by have := List.mem_range.mp hb; omega)
            (StatelessRole.chain.inj eq).2.2))
    exact distinct.imp (fun ne eq => ne (statelessAddress_injective eq).2)
  · intro a ha b hb ne word left right
    obtain ⟨ra,hra,eqA⟩ := List.mem_map.mp left
    obtain ⟨rb,hrb,eqB⟩ := List.mem_map.mp right
    have ea : a < 512 := by have := List.mem_range.mp ha; omega
    have eb : b < 512 := by have := List.mem_range.mp hb; omega
    have eq := (statelessAddress_injective (eqA.trans eqB.symm)).2
    subst rb
    rcases topRole_info hra with ⟨s,hs⟩ | hp <;>
      rcases topRole_info hrb with ⟨t,ht⟩ | hq
    · exact ne (slWord_inj ea eb (StatelessRole.chain.inj (hs.symm.trans ht)).2.1)
    · cases hs.symm.trans hq
    · cases hp.symm.trans ht
    · exact ne (slWord_inj ea eb (StatelessRole.wotsPrf.inj (hp.symm.trans hq)).2)
  · intro word mem value singleton same
    subst value
    obtain ⟨c,_,role⟩ := List.mem_flatMap.mp mem
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp role
    have bad := (statelessAddress_injective (eq.trans (List.mem_singleton.mp singleton))).2
    subst r
    rcases topRole_info hr with ⟨s,hs⟩ | hp <;> contradiction

private def topCode (x : Nat × Nat) := (2*x.2+1)*2^x.1

private theorem top_interval {h i : Nat} {x : Nat × Nat} (mem : x ∈ topSites h i) :
    i*2^(h+1) < topCode x ∧ topCode x < (i+1)*2^(h+1) := by
  induction h generalizing i with
  | zero =>
    simp only [topSites,List.mem_singleton] at mem
    subst x
    simp only [topCode,Nat.reduceAdd,Nat.reducePow,Nat.mul_one]
    omega
  | succ h ih =>
    simp only [topSites,List.mem_append,List.mem_singleton] at mem
    rw [Nat.pow_succ _ (h+1)]
    have split (i : Nat) : (i*2)*2^(h+1) = i*(2^(h+1)*2) := by ac_rfl
    rcases mem with (hl | hr) | eq
    · have ⟨lo,hi⟩ := ih hl
      rw [Nat.mul_comm 2 i,split] at lo
      rw [Nat.mul_comm 2 i,Nat.add_mul] at hi
      rw [split] at hi
      exact ⟨lo,by rw [Nat.add_mul]; omega⟩
    · have ⟨lo,hi⟩ := ih hr
      rw [Nat.mul_comm 2 i,Nat.add_mul,split] at lo
      have eq : 2*i+1+1 = (i+1)*2 := by omega
      rw [eq,split] at hi
      exact ⟨by omega,hi⟩
    · subst x
      simp only [topCode]
      rw [Nat.mul_comm 2 i,Nat.add_mul,split,Nat.one_mul]
      constructor
      · have : 0 < 2^(h+1) := Nat.pow_pos (by decide)
        omega
      · rw [Nat.add_mul]
        have : 0 < 2^(h+1) := Nat.pow_pos (by decide)
        omega

private theorem topSites_unique (h i) : (topSites h i).Nodup := by
  induction h generalizing i with
  | zero => simp [topSites]
  | succ h ih =>
    simp only [topSites,List.nodup_append]
    refine ⟨⟨ih _,ih _,?_⟩,by simp,?_⟩
    · intro x hx y hy eq
      subst y
      have a := (top_interval hx).2
      have b := (top_interval hy).1
      omega
    · intro x hx y hy eq
      simp only [List.mem_singleton] at hy
      subst y
      subst x
      rcases List.mem_append.mp hx with hl | hr
      · have hh := (top_interval hl).2
        change (2*i+1)*2^(h+1) < _ at hh
        exact (Nat.lt_irrefl _ hh)
      · have hh := (top_interval hr).1
        change _ < (2*i+1)*2^(h+1) at hh
        exact (Nat.lt_irrefl _ hh)


private theorem top_height {h i : Nat} {x : Nat × Nat} (mem : x ∈ topSites h i) : x.1 ≤ h := by
  induction h generalizing i with
  | zero => simp [topSites] at mem; simp [mem]
  | succ h ih =>
    simp only [topSites,List.mem_append,List.mem_singleton] at mem
    rcases mem with (a | b) | rfl
    · exact Nat.le_trans (ih a) (Nat.le_succ _)
    · exact Nat.le_trans (ih b) (Nat.le_succ _)
    · exact Nat.le_refl _

private def roleSite : StatelessRole → Option (Nat × Nat)
  | .chain i .. | .wotsPrf i _ | .wotsPk i => some (0,i.toNat)
  | .xmss h i => some (h.toNat,i.toNat)
  | _ => none

private theorem top_site_origin (p : Position) {x : Nat × Nat} {a : Bytes}
    (smallH : x.1 < 512) (smallI : x.2 < 512)
    (mem : a ∈ topSiteAddresses p x) :
    ∃ r, a = statelessAddressBytes p r ∧ roleSite r = some x := by
  have hi : x.2.toUInt32.toNat = x.2 := by simp [Nat.mod_eq_of_lt (show x.2 < 2^32 by omega)]
  have hh : x.1.toUInt32.toNat = x.1 := by simp [Nat.mod_eq_of_lt (show x.1 < 2^32 by omega)]
  have prod' (h : x.1 = 0) : (0,x.2) = x := Prod.ext h.symm rfl
  unfold topSiteAddresses at mem
  split at mem
  · rename_i leaf
    unfold topLeafAddresses at mem
    rcases List.mem_append.mp mem with hm | hp
    · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hm
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp hc
      refine ⟨r,eq.symm,?_⟩
      rcases topRole_info hr with ⟨j,rfl⟩ | rfl <;> simp only [roleSite,hi,prod' leaf]
    · exact ⟨.wotsPk x.2.toUInt32,List.mem_singleton.mp hp,by simp only [roleSite,hi,prod' leaf]⟩
  · exact ⟨.xmss x.1.toUInt32 x.2.toUInt32,List.mem_singleton.mp mem,by simp only [roleSite,hh,hi]⟩

private theorem top_small (x : Nat × Nat) (mem : x ∈ topSites 9 0) : x.1 < 512 ∧ x.2 < 512 := by
  refine ⟨Nat.lt_of_le_of_lt (top_height mem) (by decide),?_⟩
  have code := (top_interval mem).2
  have first : 2*x.2+1 ≤ topCode x := by
    unfold topCode
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  omega

/-- No repeated address in the depth-nine XMSS tree used for the stateless
    root, including all WOTS-TW chains and compressed leaf keys. -/
theorem top_tree_unique (H : Bytes → Digest) (phase : Phase) (seed sk : Node) (p : Position) :
    (addresses H (Oracle.tree (slLeaf (query phase) seed sk p) (slParent (query phase) seed p) 9 0)).Nodup := by
  rw [top_tree_addresses]
  apply flat_nodup (topSites_unique ..)
  · intro x _
    unfold topSiteAddresses
    split
    · exact topLeaf_unique ..
    · simp
  · intro x hx y hy ne a ha hb
    obtain ⟨rx,ax,cx⟩ := top_site_origin p (top_small x hx).1 (top_small x hx).2 ha
    obtain ⟨ry,ay,cy⟩ := top_site_origin p (top_small y hy).1 (top_small y hy).2 hb
    have same := (statelessAddress_injective (ax.symm.trans ay)).2
    rw [same,cy] at cx
    exact ne (Option.some.inj cx).symm

/-- Both trees in the pinned UXMSS depth-eight key generator use distinct
    compressed addresses. The top XMSS and FXMSS address type domains are
    disjoint, so a public address selects at most one private keygen call. -/
theorem ux_keygen_addresses_unique (H : Bytes → Digest) (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8) :
    addresses H (Oracle.generateKey (query .keygen) sk prf seed layout) |>.Nodup := by
  let gen := Oracle.generateKey (query .keygen) sk prf seed layout
  let p : Position := ⟨4,0⟩
  let sl := Oracle.tree (slLeaf (query .keygen) seed sk p) (slParent (query .keygen) seed p) 9 0
  let k : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.read H,seed⟩⟩
  have h : addresses H gen = addresses H sl ++ addresses H (fxValue (query .keygen) k Fxmss.root 8) := by
    simp only [gen,Oracle.generateKey,addresses_bind,addresses_pure,List.append_nil,depth]
    rfl
  rw [h,List.nodup_append]
  refine ⟨top_tree_unique ..,ux_tree_unique H _ k shape,?_⟩
  rw [top_tree_addresses,tree_addresses]
  intro x hx y hy eq
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hx
  obtain ⟨b,_,hn⟩ := List.mem_flatMap.mp hy
  obtain ⟨rx,ax,_⟩ := top_site_origin p (top_small a ha).1 (top_small a ha).2 hm
  obtain ⟨ry,ay⟩ := site_position k hn
  have same := ay.symm.trans (eq.symm.trans ax)
  exact address_domains_disjoint _ _ _ _ same

/-- Distinct UXMSS keygen addresses imply distinct complete SHA inputs. -/
theorem ux_keygen_unique (H : Bytes → Digest) (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8) :
    ((Oracle.generateKey (query .keygen) sk prf seed layout).audit H).2.map Entry.input |>.Nodup := by
  have distinct := ux_keygen_addresses_unique H sk prf seed layout shape depth
  change (List.map (inputAddress ∘ Entry.input)
    ((Oracle.generateKey (query .keygen) sk prf seed layout).audit H).2).Nodup at distinct
  rw [← List.map_map] at distinct
  exact (List.pairwise_map.mp distinct).imp (fun ne eq => ne (congrArg inputAddress eq))

/-- The pinned depth-eight BXMSS key generator has no repeated compressed
    address, including across the stateless and stateful trees. -/
theorem bx_keygen_addresses_unique (H : Bytes → Digest) (sk prf seed : Node)
    (layout : Layout) (shape : layout.shape = .bx)
    (depth : layout.depth = 8) :
    addresses H (Oracle.generateKey (query .keygen) sk prf seed layout) |>.Nodup := by
  let gen := Oracle.generateKey (query .keygen) sk prf seed layout
  let p : Position := ⟨4,0⟩
  let sl := Oracle.tree (slLeaf (query .keygen) seed sk p)
    (slParent (query .keygen) seed p) 9 0
  let k : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.read H,seed⟩⟩
  have h : addresses H gen = addresses H sl ++
      addresses H (fxValue (query .keygen) k Fxmss.root 8) := by
    simp only [gen,Oracle.generateKey,addresses_bind,addresses_pure,
      List.append_nil,depth]
    rfl
  rw [h,List.nodup_append]
  refine ⟨top_tree_unique ..,bx_tree_unique H _ k shape,?_⟩
  rw [top_tree_addresses,tree_addresses]
  intro x hx y hy eq
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hx
  obtain ⟨b,_,hn⟩ := List.mem_flatMap.mp hy
  obtain ⟨rx,ax,_⟩ := top_site_origin p
    (top_small a ha).1 (top_small a ha).2 hm
  obtain ⟨ry,ay⟩ := site_position k hn
  have same := ay.symm.trans (eq.symm.trans ax)
  exact address_domains_disjoint _ _ _ _ same

/-- Distinct BXMSS keygen addresses imply distinct complete SHA inputs. -/
theorem bx_keygen_unique (H : Bytes → Digest) (sk prf seed : Node)
    (layout : Layout) (shape : layout.shape = .bx)
    (depth : layout.depth = 8) :
    ((Oracle.generateKey (query .keygen) sk prf seed layout).audit H).2.map
      Entry.input |>.Nodup := by
  have distinct := bx_keygen_addresses_unique H sk prf seed layout shape depth
  change (List.map (inputAddress ∘ Entry.input)
    ((Oracle.generateKey (query .keygen) sk prf seed layout).audit H).2).Nodup at distinct
  rw [← List.map_map] at distinct
  exact (List.pairwise_map.mp distinct).imp
    (fun ne eq => ne (congrArg inputAddress eq))

/-- A unique address identifies one row of an audited hash trace. -/
theorem address_selects_unique_row {tr : Trace}
    (distinct : (tr.map (inputAddress ∘ Entry.input)).Nodup)
    {first second : Entry} (firstRow : first ∈ tr)
    (secondRow : second ∈ tr)
    (same : inputAddress first.input = inputAddress second.input) :
    first = second := by
  induction tr with
  | nil => cases firstRow
  | cons head tail ih =>
      obtain ⟨away,tailDistinct⟩ := List.nodup_cons.mp distinct
      rcases List.mem_cons.mp firstRow with rfl | inFirstTail
      · rcases List.mem_cons.mp secondRow with rfl | inSecondTail
        · rfl
        · change inputAddress first.input ∉ _ at away
          rw [same] at away
          exact False.elim (away (List.mem_map_of_mem inSecondTail))
      · rcases List.mem_cons.mp secondRow with rfl | inSecondTail
        · change inputAddress second.input ∉ _ at away
          rw [← same] at away
          exact False.elim (away (List.mem_map_of_mem inFirstTail))
        · exact ih tailDistinct inFirstTail inSecondTail

/-- A public address matches at most one UXMSS key-generation row. -/
theorem ux_keygen_address_selects_row (H : Bytes → Digest)
    (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    {first second : Entry}
    (firstRow : first ∈ ((Oracle.generateKey (query .keygen)
      sk prf seed layout).audit H).2)
    (secondRow : second ∈ ((Oracle.generateKey (query .keygen)
      sk prf seed layout).audit H).2)
    (same : inputAddress first.input = inputAddress second.input) :
    first = second := by
  exact address_selects_unique_row
    (ux_keygen_addresses_unique H sk prf seed layout shape depth)
    firstRow secondRow same

/-- A public address matches at most one BXMSS key-generation row. -/
theorem bx_keygen_address_selects_row (H : Bytes → Digest)
    (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .bx) (depth : layout.depth = 8)
    {first second : Entry}
    (firstRow : first ∈ ((Oracle.generateKey (query .keygen)
      sk prf seed layout).audit H).2)
    (secondRow : second ∈ ((Oracle.generateKey (query .keygen)
      sk prf seed layout).audit H).2)
    (same : inputAddress first.input = inputAddress second.input) :
    first = second := by
  exact address_selects_unique_row
    (bx_keygen_addresses_unique H sk prf seed layout shape depth)
    firstRow secondRow same

/-- The address at each key-generation draw index is independent of all hash
    replies. The two root subtrees may have different raw inputs across oracle
    worlds, but their typed addresses occur in the same order. -/
theorem keygen_addresses_fixed (H G : Bytes → Digest)
    (sk prf seed : Node) (layout : Layout) :
    addresses H (Oracle.generateKey (query .keygen) sk prf seed layout) =
      addresses G (Oracle.generateKey (query .keygen) sk prf seed layout) := by
  let gen := Oracle.generateKey (query .keygen) sk prf seed layout
  let p : Position := ⟨4,0⟩
  let sl := Oracle.tree (slLeaf (query .keygen) seed sk p)
    (slParent (query .keygen) seed p) 9 0
  let kH : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.read H,seed⟩⟩
  let kG : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.read G,seed⟩⟩
  have splitH : addresses H gen =
      addresses H sl ++
        addresses H (fxValue (query .keygen) kH Fxmss.root layout.depth) := by
    simp only [gen,Oracle.generateKey,addresses_bind,addresses_pure,List.append_nil]
    rfl
  have splitG : addresses G gen =
      addresses G sl ++
        addresses G (fxValue (query .keygen) kG Fxmss.root layout.depth) := by
    simp only [gen,Oracle.generateKey,addresses_bind,addresses_pure,List.append_nil]
    rfl
  rw [splitH,splitG,top_tree_addresses,top_tree_addresses,
    tree_addresses,tree_addresses]
  have sitesSame : ∀ site,
      siteAddresses kH site = siteAddresses kG site := by
    intro site
    simp [siteAddresses,wotsAddresses,kH,kG]
  have tailSame := congrArg
    (fun f => (sites layout.shape Fxmss.root layout.depth).flatMap f)
    (funext sitesSame)
  exact (congrArg
    (fun xs => (topSites 9 0).flatMap (topSiteAddresses p) ++ xs)
    tailSame)

/-- Two sampled key generations with the same inputs align every draw index
    to the same compressed address, even when their digest tapes differ. -/
theorem sampled_keygen_addresses_fixed (sk prf seed : Node)
    (layout : Layout) {ds₁ ds₂ : List Digest}
    {key₁ key₂ : StatefulSecretKey} {tr₁ tr₂ : Trace}
    {last₁ last₂ : Table}
    (left : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds₁⟩ = some (key₁,tr₁,last₁))
    (right : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds₂⟩ = some (key₂,tr₂,last₂)) :
    tr₁.map (inputAddress ∘ Entry.input) =
      tr₂.map (inputAddress ∘ Entry.input) := by
  have fixed := keygen_addresses_fixed
    (ROM.world last₁).digest (ROM.world last₂).digest sk prf seed layout
  simp only [addresses] at fixed
  rw [ROM.sampled_audit left,ROM.sampled_audit right] at fixed
  exact fixed

/-- The keygen address sequence also ignores both secret seed words. This
    is the cross-key address alignment needed by secret-seed resampling. -/
theorem keygen_addresses_fixed_secrets (H G : Bytes → Digest)
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout) :
    addresses H (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout) =
      addresses G (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout) := by
  let p : Position := ⟨4,0⟩
  let slH := Oracle.tree (slLeaf (query .keygen) seed sk₁ p)
    (slParent (query .keygen) seed p) 9 0
  let slG := Oracle.tree (slLeaf (query .keygen) seed sk₂ p)
    (slParent (query .keygen) seed p) 9 0
  let kH : StatefulSecretKey :=
    ⟨sk₁,prf₁,layout,⟨seed,slH.read H,seed⟩⟩
  let kG : StatefulSecretKey :=
    ⟨sk₂,prf₂,layout,⟨seed,slG.read G,seed⟩⟩
  have splitH :
      addresses H (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout) =
        addresses H slH ++
          addresses H (fxValue (query .keygen) kH Fxmss.root layout.depth) := by
    simp only [Oracle.generateKey,addresses_bind,addresses_pure,List.append_nil]
    rfl
  have splitG :
      addresses G (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout) =
        addresses G slG ++
          addresses G (fxValue (query .keygen) kG Fxmss.root layout.depth) := by
    simp only [Oracle.generateKey,addresses_bind,addresses_pure,List.append_nil]
    rfl
  rw [splitH,splitG,top_tree_addresses,top_tree_addresses,
    tree_addresses,tree_addresses]
  have sitesSame : ∀ site,
      siteAddresses kH site = siteAddresses kG site := by
    intro site
    simp [siteAddresses,wotsAddresses,kH,kG]
  have tailSame := congrArg
    (fun f => (sites layout.shape Fxmss.root layout.depth).flatMap f)
    (funext sitesSame)
  exact (congrArg
    (fun xs => (topSites 9 0).flatMap (topSiteAddresses p) ++ xs)
    tailSame)

theorem sampled_keygen_addresses_fixed_secrets
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    {ds₁ ds₂ : List Digest}
    {key₁ key₂ : StatefulSecretKey} {tr₁ tr₂ : Trace}
    {last₁ last₂ : Table}
    (left : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds₁⟩ = some (key₁,tr₁,last₁))
    (right : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds₂⟩ = some (key₂,tr₂,last₂)) :
    tr₁.map (inputAddress ∘ Entry.input) =
      tr₂.map (inputAddress ∘ Entry.input) := by
  have fixed := keygen_addresses_fixed_secrets
    (ROM.world last₁).digest (ROM.world last₂).digest
    sk₁ sk₂ prf₁ prf₂ seed layout
  simp only [addresses] at fixed
  rw [ROM.sampled_audit left,ROM.sampled_audit right] at fixed
  exact fixed


private theorem sum_lengths (xs : List α) (k : Nat) : (xs.map (fun _ => k)).sum = xs.length*k := by
  induction xs with
  | nil => simp
  | cons _ xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

private theorem sf_leaf_size (k : StatefulSecretKey) (p : Position) :
    (wotsAddresses k p).length = 513 := by
  simp [wotsAddresses,List.length_flatMap,leafRoles,sum_lengths]

private theorem sl_leaf_size (p : Position) (i : Nat) : (topLeafAddresses p i).length = 561 := by
  simp [topLeafAddresses,List.length_flatMap,topRoles,sum_lengths]

private theorem top_size (p : Position) (h i : Nat) :
    ((topSites h i).flatMap (topSiteAddresses p)).length + 1 = 2^h * 562 := by
  induction h generalizing i with
  | zero => simp [topSites,topSiteAddresses,sl_leaf_size]
  | succ h ih =>
    have left := ih (2*i)
    have right := ih (2*i+1)
    simp only [topSites,List.flatMap_append,List.length_append,List.flatMap_cons,List.flatMap_nil,
      topSiteAddresses,Nat.succ_ne_zero,ite_false,List.length_singleton,List.length_nil,Nat.pow_succ]
    rw [Nat.mul_right_comm _ 2 562]
    omega

private theorem ux_size (k : StatefulSecretKey) (p : Location) (h : Nat) (idx : p.index = 0) :
    ((sites .ux p h).flatMap (siteAddresses k)).length = 513+h*514 := by
  induction h generalizing p with
  | zero => simp [sites,siteAddresses,sf_leaf_size]
  | succ h ih =>
    have left := ih (Fxmss.child p 0) (by simp [Fxmss.child,idx])
    cases h with
    | zero =>
      simp [sites,siteAddresses,Fxmss.child,idx,sf_leaf_size]
    | succ h =>
      rw [sites]
      simp only [idx,Nat.zero_ne_one,and_false,ite_false,List.flatMap_append,List.length_append,
        List.flatMap_cons,List.flatMap_nil,siteAddresses,Bool.false_eq_true,ite_false,
        List.length_singleton,List.length_nil]
      rw [left]
      have right : ((sites .ux (Fxmss.child p 1) (h+1)).flatMap (siteAddresses k)).length = 513 := by
        simp [sites,Fxmss.child,idx,siteAddresses,sf_leaf_size]
      rw [right]
      omega

private theorem bx_size (k : StatefulSecretKey) (p : Location) (h : Nat) :
    ((sites .bx p h).flatMap (siteAddresses k)).length + 1 = 2^h * 514 := by
  induction h generalizing p with
  | zero => simp [sites,siteAddresses,sf_leaf_size]
  | succ h ih =>
    have left := ih (Fxmss.child p 0)
    have right := ih (Fxmss.child p 1)
    simp only [sites,show TreeShape.bx ≠ .ux by decide,
      false_and,ite_false,List.flatMap_append,List.length_append,
      List.flatMap_cons,List.flatMap_nil,siteAddresses,
      Bool.false_eq_true,ite_false,List.length_singleton,
      List.length_nil,Nat.pow_succ] at left right ⊢
    omega

abbrev bxKeygenDraws : Nat := 419326

theorem bx_keygen_audit_length (H : Bytes → Digest)
    (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .bx) (depth : layout.depth = 8) :
    ((Oracle.generateKey (query .keygen) sk prf seed layout).audit H).2.length =
      bxKeygenDraws := by
  let gen := Oracle.generateKey (query .keygen) sk prf seed layout
  let p : Position := ⟨4,0⟩
  let sl := Oracle.tree (slLeaf (query .keygen) seed sk p)
    (slParent (query .keygen) seed p) 9 0
  let k : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.read H,seed⟩⟩
  have h : addresses H gen = addresses H sl ++
      addresses H (fxValue (query .keygen) k Fxmss.root 8) := by
    simp only [gen,Oracle.generateKey,addresses_bind,addresses_pure,
      List.append_nil,depth]
    rfl
  change (gen.audit H).2.length = _
  rw [← show (addresses H gen).length = (gen.audit H).2.length by simp [addresses],
    h,List.length_append]
  rw [top_tree_addresses,tree_addresses,shape]
  have a := top_size p 9 0
  have b := bx_size k Fxmss.root 8
  change _ = 419326
  omega

theorem bx_keygen_tape (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .bx) (depth : layout.depth = 8)
    (ds : List Digest) (length : bxKeygenDraws ≤ ds.length) :
    ∃ k tr rest last,
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[],ds⟩ =
        some (k,tr,last) ∧ tr.length = bxKeygenDraws ∧
        last.fresh = rest ∧ tr.map Entry.output = ds.take bxKeygenDraws :=
  audit_fresh_tape _ _ (fun H =>
    ⟨bx_keygen_audit_length H sk prf seed layout shape depth,
     bx_keygen_unique H sk prf seed layout shape depth⟩) ds length

abbrev uxKeygenDraws : Nat := 292368

theorem ux_keygen_audit_length (H : Bytes → Digest) (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8) :
    ((Oracle.generateKey (query .keygen) sk prf seed layout).audit H).2.length = uxKeygenDraws := by
  let gen := Oracle.generateKey (query .keygen) sk prf seed layout
  let p : Position := ⟨4,0⟩
  let sl := Oracle.tree (slLeaf (query .keygen) seed sk p) (slParent (query .keygen) seed p) 9 0
  let k : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.read H,seed⟩⟩
  have h : addresses H gen = addresses H sl ++ addresses H (fxValue (query .keygen) k Fxmss.root 8) := by
    simp only [gen,Oracle.generateKey,addresses_bind,addresses_pure,List.append_nil,depth]
    rfl
  change (gen.audit H).2.length = _
  rw [← show (addresses H gen).length = (gen.audit H).2.length by simp [addresses],h,List.length_append]
  rw [top_tree_addresses,tree_addresses,shape,ux_size _ _ _ rfl]
  have a := top_size p 9 0
  change _ = 292368
  omega

/-- Every sufficiently long tape supplies exactly 292,368 fresh SHA-256
    draws to the pinned UXMSS depth-eight key generator, including the
    stateless root. This requires no assumptions about its hash outputs. -/
theorem ux_keygen_tape (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    (ds : List Digest) (length : uxKeygenDraws ≤ ds.length) :
    ∃ k tr rest last, (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[],ds⟩ =
        some (k,tr,last) ∧ tr.length = uxKeygenDraws ∧ last.fresh = rest ∧
      tr.map Entry.output = ds.take uxKeygenDraws :=
  audit_fresh_tape _ _ (fun H =>
    ⟨ux_keygen_audit_length H sk prf seed layout shape depth,
     ux_keygen_unique H sk prf seed layout shape depth⟩) ds length


private theorem last_from_bind (H : Bytes → Digest) (p : Query α) (f : α → Query Node)
    (last : ∀ x, (((f x).audit H).2.getLast?.map fun e => truncate16 e.output) = some ((f x).read H)) :
    (((p >>= f).audit H).2.getLast?.map fun e => truncate16 e.output) =
      some ((p >>= f).read H) := by
  rw [audit_bind,read_bind,List.getLast?_append]
  have tail := last (p.read H)
  cases h : ((f (p.read H)).audit H).2.getLast? with
  | none => simp [h] at tail
  | some e => simpa [h] using tail

private theorem top_last (H : Bytes → Digest) (seed sk : Node) (p : Position) :
    let sl := Oracle.tree (slLeaf (query .keygen) seed sk p) (slParent (query .keygen) seed p) 9 0
    ((sl.audit H).2.getLast?.map fun e => truncate16 e.output) = some (sl.read H) := by
  change _ = _
  unfold Oracle.tree
  apply last_from_bind
  intro x
  apply last_from_bind
  intro y
  rfl

private theorem ux_last (H : Bytes → Digest) (k : StatefulSecretKey) :
    let t := fxValue (query .keygen) k Fxmss.root 8
    ((t.audit H).2.getLast?.map fun e => truncate16 e.output) = some (t.read H) := by
  dsimp only
  rw [fxValue]
  simp only [Fxmss.root,Nat.zero_ne_one,and_false,ite_false]
  apply last_from_bind
  intro x
  apply last_from_bind
  intro y
  rfl

attribute [local irreducible] Oracle.tree fxValue

/-- The public UXMSS roots are precisely the truncations of two fixed, distinct
    ideal tape coordinates. Combined with ux_keygen_tape this holds for every
    sufficiently long uniform tape, before public or signing queries. -/
theorem ux_roots_from_tape (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    (ds : List Digest) (length : uxKeygenDraws ≤ ds.length) :
    ∃ k tr last, (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[],ds⟩ =
        some (k,tr,last) ∧
      (ds[287742]?.map truncate16) = some k.publicKey.slRoot ∧
      (ds[292367]?.map truncate16) = some k.publicKey.sfRoot := by
  obtain ⟨k,tr,_,last,run,len,_,labels⟩ := ux_keygen_tape sk prf seed layout shape depth ds length
  let H := (ROM.world last).digest
  let p : Position := ⟨4,0⟩
  let sl := Oracle.tree (slLeaf (query .keygen) seed sk p) (slParent (query .keygen) seed p) 9 0
  let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.read H,seed⟩⟩
  let sf := fxValue (query .keygen) base Fxmss.root 8
  have au := ROM.sampled_audit run
  have value := congrArg Prod.fst au
  have trace := congrArg Prod.snd au
  change ((Oracle.generateKey (query .keygen) sk prf seed layout).audit H).1 = _ at value
  change ((Oracle.generateKey (query .keygen) sk prf seed layout).audit H).2 = _ at trace
  rw [audit_read] at value
  simp only [Oracle.generateKey,read_bind,read_pure,depth] at value
  simp only [Oracle.generateKey,audit_bind,depth] at trace
  change (sl.audit H).2 ++ ((sf.audit H).2 ++ []) = tr at trace
  rw [List.append_nil] at trace
  have ls : (sl.audit H).2.length = 287743 := by
    have size := top_size p 9 0
    rw [← top_tree_addresses H .keygen seed sk] at size
    simp only [addresses,List.length_map] at size
    change (sl.audit H).2.length + 1 = 287744 at size
    omega
  have fs : (sf.audit H).2.length = 4625 := by
    have sz := ux_size base Fxmss.root 8 rfl
    rw [← shape,← tree_addresses H .keygen] at sz
    simp only [addresses,List.length_map] at sz
    exact sz
  have getSL := top_last H seed sk p
  have getSF := ux_last H base
  change ((sl.audit H).2.getLast?.map fun e => truncate16 e.output) = some (sl.read H) at getSL
  change ((sf.audit H).2.getLast?.map fun e => truncate16 e.output) = some (sf.read H) at getSF
  rw [List.getLast?_eq_getElem?,ls] at getSL
  rw [List.getLast?_eq_getElem?,fs] at getSF
  change { base with publicKey := ⟨seed,sl.read H,sf.read H⟩ } = k at value
  have slRoot : sl.read H = k.publicKey.slRoot := congrArg (·.publicKey.slRoot) value
  have sfRoot : sf.read H = k.publicKey.sfRoot := congrArg (·.publicKey.sfRoot) value
  refine ⟨k,tr,last,run,?_ ,?_⟩
  · have byte : (ds.take uxKeygenDraws)[287742]? = ds[287742]? := by rw [List.getElem?_take]; rfl
    rw [← byte,← labels,← trace,List.map_append,List.getElem?_append_left (by simp [ls] : 287742 < _),
      List.getElem?_map,Option.map_map]
    change _ = some k.publicKey.slRoot
    exact getSL.trans (congrArg some slRoot)
  · have byte : (ds.take uxKeygenDraws)[292367]? = ds[292367]? := by rw [List.getElem?_take]; rfl
    rw [← byte,← labels,← trace,List.map_append,List.getElem?_append_right
      (by simp [ls] : ((sl.audit H).2.map Entry.output).length ≤ 292367),List.length_map,ls,
      List.getElem?_map,Option.map_map]
    change _ = some k.publicKey.sfRoot
    exact getSF.trans (congrArg some sfRoot)


/-- The ideal key generator's public key is a function only of the public seed
    and the two fixed tape coordinates. The remainder of the tape and the two
    secret seed words can still be varied after fixing this initial view. -/
def uxTapePublic (seed : Node) (ds : List Digest) : Option StatefulPublicKey := do
  let left ← ds[287742]?
  let right ← ds[292367]?
  return ⟨seed,truncate16 left,truncate16 right⟩

theorem ux_keygen_public {sk prf seed : Node} {layout : Layout}
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    {ds : List Digest} (length : uxKeygenDraws ≤ ds.length) {k tr last}
    (run : (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[],ds⟩ = some (k,tr,last)) :
    uxTapePublic seed ds = some k.publicKey := by
  obtain ⟨ko,_,_,runs,left,right⟩ := ux_roots_from_tape sk prf seed layout shape depth ds length
  rw [run] at runs
  cases runs
  have au := congrArg Prod.fst (ROM.sampled_audit run)
  rw [audit_read] at au
  change (Oracle.generateKey (query .keygen) sk prf seed layout).read (ROM.world last).digest = k at au
  have pub : k.publicKey.seed = seed := by
    rw [← au]
    simp only [Oracle.generateKey,read_bind,read_pure]
  unfold uxTapePublic
  cases hl : ds[287742]? with
  | none => simp [hl] at left
  | some dl =>
    cases hr : ds[292367]? with
    | none => simp [hr] at right
    | some dr =>
      simp only [hl,hr,Option.map_some,Option.some.injEq] at left right
      cases hk : k.publicKey with
      | mk s l r => simp_all

/-- Reusing a fixed public tape view leaves the initial public key unchanged
    for arbitrary secret seed words. Both inputs are actual lazy-table runs. -/
theorem ux_public_same {sk₁ sk₂ prf₁ prf₂ seed : Node} {l : Layout}
    (shape : l.shape = .ux) (depth : l.depth = 8)
    {d₁ d₂ : List Digest} (len₁ : uxKeygenDraws ≤ d₁.length) (len₂ : uxKeygenDraws ≤ d₂.length)
    (left : d₁[287742]? = d₂[287742]?) (right : d₁[292367]? = d₂[292367]?)
    {k₁ k₂ t₁ t₂ h₁ h₂}
    (p₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed l).sample ⟨[],d₁⟩ = some (k₁,t₁,h₁))
    (p₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed l).sample ⟨[],d₂⟩ = some (k₂,t₂,h₂)) :
    k₁.publicKey = k₂.publicKey := by
  have a := ux_keygen_public shape depth len₁ p₁
  have b := ux_keygen_public shape depth len₂ p₂
  unfold uxTapePublic at a b
  rw [left,right,b] at a
  exact (Option.some.inj a).symm

/-- The depth-eight BXMSS public roots also occupy two fixed tape slots,
    independently of the secret seed words and all preceding hash outputs. -/
theorem bx_roots_from_tape (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .bx) (depth : layout.depth = 8)
    (ds : List Digest) (length : bxKeygenDraws ≤ ds.length) :
    ∃ k tr last, (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[],ds⟩ =
        some (k,tr,last) ∧
      (ds[287742]?.map truncate16) = some k.publicKey.slRoot ∧
      (ds[419325]?.map truncate16) = some k.publicKey.sfRoot := by
  obtain ⟨k,tr,_,last,run,len,_,labels⟩ :=
    bx_keygen_tape sk prf seed layout shape depth ds length
  let H := (ROM.world last).digest
  let p : Position := ⟨4,0⟩
  let sl := Oracle.tree (slLeaf (query .keygen) seed sk p)
    (slParent (query .keygen) seed p) 9 0
  let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.read H,seed⟩⟩
  let sf := fxValue (query .keygen) base Fxmss.root 8
  have au := ROM.sampled_audit run
  have value := congrArg Prod.fst au
  have trace := congrArg Prod.snd au
  change ((Oracle.generateKey (query .keygen) sk prf seed layout).audit H).1 = _ at value
  change ((Oracle.generateKey (query .keygen) sk prf seed layout).audit H).2 = _ at trace
  rw [audit_read] at value
  simp only [Oracle.generateKey,read_bind,read_pure,depth] at value
  simp only [Oracle.generateKey,audit_bind,depth] at trace
  change (sl.audit H).2 ++ ((sf.audit H).2 ++ []) = tr at trace
  rw [List.append_nil] at trace
  have ls : (sl.audit H).2.length = 287743 := by
    have size := top_size p 9 0
    rw [← top_tree_addresses H .keygen seed sk] at size
    simp only [addresses,List.length_map] at size
    change (sl.audit H).2.length + 1 = 287744 at size
    omega
  have fs : (sf.audit H).2.length = 131583 := by
    have sz := bx_size base Fxmss.root 8
    rw [← shape,← tree_addresses H .keygen] at sz
    simp only [addresses,List.length_map] at sz
    change (sf.audit H).2.length + 1 = 131584 at sz
    omega
  have getSL := top_last H seed sk p
  have getSF := ux_last H base
  change ((sl.audit H).2.getLast?.map fun e => truncate16 e.output) =
    some (sl.read H) at getSL
  change ((sf.audit H).2.getLast?.map fun e => truncate16 e.output) =
    some (sf.read H) at getSF
  rw [List.getLast?_eq_getElem?,ls] at getSL
  rw [List.getLast?_eq_getElem?,fs] at getSF
  change { base with publicKey := ⟨seed,sl.read H,sf.read H⟩ } = k at value
  have slRoot : sl.read H = k.publicKey.slRoot :=
    congrArg (·.publicKey.slRoot) value
  have sfRoot : sf.read H = k.publicKey.sfRoot :=
    congrArg (·.publicKey.sfRoot) value
  refine ⟨k,tr,last,run,?_,?_⟩
  · have byte : (ds.take bxKeygenDraws)[287742]? = ds[287742]? := by
      rw [List.getElem?_take]; rfl
    rw [← byte,← labels,← trace,List.map_append,
      List.getElem?_append_left (by simp [ls] : 287742 < _),
      List.getElem?_map,Option.map_map]
    change _ = some k.publicKey.slRoot
    exact getSL.trans (congrArg some slRoot)
  · have byte : (ds.take bxKeygenDraws)[419325]? = ds[419325]? := by
      rw [List.getElem?_take]; rfl
    rw [← byte,← labels,← trace,List.map_append,
      List.getElem?_append_right
        (by simp [ls] : ((sl.audit H).2.map Entry.output).length ≤ 419325),
      List.length_map,ls,List.getElem?_map,Option.map_map]
    change _ = some k.publicKey.sfRoot
    exact getSF.trans (congrArg some sfRoot)

def bxTapePublic (seed : Node) (ds : List Digest) : Option StatefulPublicKey := do
  let left ← ds[287742]?
  let right ← ds[419325]?
  return ⟨seed,truncate16 left,truncate16 right⟩

theorem bx_keygen_public {sk prf seed : Node} {layout : Layout}
    (shape : layout.shape = .bx) (depth : layout.depth = 8)
    {ds : List Digest} (length : bxKeygenDraws ≤ ds.length) {k tr last}
    (run : (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[],ds⟩ =
      some (k,tr,last)) :
    bxTapePublic seed ds = some k.publicKey := by
  obtain ⟨ko,_,_,runs,left,right⟩ :=
    bx_roots_from_tape sk prf seed layout shape depth ds length
  rw [run] at runs
  cases runs
  have au := congrArg Prod.fst (ROM.sampled_audit run)
  rw [audit_read] at au
  change (Oracle.generateKey (query .keygen) sk prf seed layout).read
    (ROM.world last).digest = k at au
  have pub : k.publicKey.seed = seed := by
    rw [← au]
    simp only [Oracle.generateKey,read_bind,read_pure]
  unfold bxTapePublic
  cases hl : ds[287742]? with
  | none => simp [hl] at left
  | some dl =>
    cases hr : ds[419325]? with
    | none => simp [hr] at right
    | some dr =>
      simp only [hl,hr,Option.map_some,Option.some.injEq] at left right
      cases hk : k.publicKey with
      | mk s l r => simp_all

theorem bx_public_same {sk₁ sk₂ prf₁ prf₂ seed : Node} {l : Layout}
    (shape : l.shape = .bx) (depth : l.depth = 8)
    {d₁ d₂ : List Digest}
    (len₁ : bxKeygenDraws ≤ d₁.length) (len₂ : bxKeygenDraws ≤ d₂.length)
    (left : d₁[287742]? = d₂[287742]?)
    (right : d₁[419325]? = d₂[419325]?)
    {k₁ k₂ t₁ t₂ h₁ h₂}
    (p₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed l).sample
      ⟨[],d₁⟩ = some (k₁,t₁,h₁))
    (p₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed l).sample
      ⟨[],d₂⟩ = some (k₂,t₂,h₂)) :
    k₁.publicKey = k₂.publicKey := by
  have a := bx_keygen_public shape depth len₁ p₁
  have b := bx_keygen_public shape depth len₂ p₂
  unfold bxTapePublic at a b
  rw [left,right,b] at a
  exact (Option.some.inj a).symm


abbrev topTreeDraws : Nat := 287743

theorem top_tree_audit_length (H : Bytes → Digest) (seed sk : Node) (p : Position) :
    ((Oracle.tree (slLeaf (query .keygen) seed sk p)
      (slParent (query .keygen) seed p) 9 0).audit H).2.length = topTreeDraws := by
  let sl := Oracle.tree (slLeaf (query .keygen) seed sk p) (slParent (query .keygen) seed p) 9 0
  have size := top_size p 9 0
  rw [← top_tree_addresses H .keygen seed sk p 9 0] at size
  simp only [addresses, List.length_map] at size
  change (sl.audit H).2.length + 1 = 287744 at size
  exact show (sl.audit H).2.length = 287743 by omega

theorem top_tree_unique_inputs (H : Bytes → Digest) (seed sk : Node) (p : Position) :
    ((Oracle.tree (slLeaf (query .keygen) seed sk p)
      (slParent (query .keygen) seed p) 9 0).audit H).2.map Entry.input |>.Nodup := by
  have distinct := top_tree_unique H .keygen seed sk p
  change (List.map (inputAddress ∘ Entry.input)
    ((Oracle.tree (slLeaf (query .keygen) seed sk p)
      (slParent (query .keygen) seed p) 9 0).audit H).2).Nodup at distinct
  rw [← List.map_map] at distinct
  exact (List.pairwise_map.mp distinct).imp (fun ne eq => ne (congrArg inputAddress eq))

theorem top_tree_tape_and_root (seed sk : Node) (p : Position)
    (ds : List Digest) (length : topTreeDraws ≤ ds.length) :
    ∃ root tr last,
      (Oracle.tree (slLeaf (query .keygen) seed sk p)
        (slParent (query .keygen) seed p) 9 0).sample ⟨[], ds⟩ = some (root, tr, last) ∧
      tr.length = topTreeDraws ∧
      last.fresh = ds.drop topTreeDraws ∧
      tr.map Entry.output = ds.take topTreeDraws ∧
      (ds[287742]?.map truncate16) = some root := by
  let sl := Oracle.tree (slLeaf (query .keygen) seed sk p) (slParent (query .keygen) seed p) 9 0
  obtain ⟨root, tr, rest, last, run, len, _, labels⟩ :=
    audit_fresh_tape sl topTreeDraws (fun H =>
      ⟨top_tree_audit_length H seed sk p, top_tree_unique_inputs H seed sk p⟩) ds length
  obtain ⟨_, _, last2, run2, hf⟩ :=
    audit_fresh_tape_suffix sl topTreeDraws (fun H =>
      ⟨top_tree_audit_length H seed sk p, top_tree_unique_inputs H seed sk p⟩) ds length
  rw [run] at run2
  cases run2
  let H := (ROM.world last).digest
  have au := ROM.sampled_audit run
  have value : sl.read H = root := by
    have v := congrArg Prod.fst au
    rw [audit_read] at v
    exact v
  have trace : (sl.audit H).2 = tr := congrArg Prod.snd au
  have getSL := top_last H seed sk p
  change ((sl.audit H).2.getLast?.map fun e => truncate16 e.output) = some (sl.read H) at getSL
  rw [List.getLast?_eq_getElem?, trace, len, value] at getSL
  have byte : (ds.take topTreeDraws)[287742]? = ds[287742]? := by
    rw [List.getElem?_take]; rfl
  refine ⟨root, tr, last, run, len, hf, labels, ?_⟩
  rw [← byte, ← labels, List.getElem?_map, Option.map_map]
  exact getSL

end Shrincs.Security.Work
