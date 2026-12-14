import Proofs.PublishedNodeReleased

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay DigestSpace

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-! ### 1. Extra private-row invariants for `prior_hit_not_released_earlier` -/

def ExtraPrivSpec (k : StatefulSecretKey) (evalHash : Bytes → Digest) (a : Bytes) : Prop :=
  (∀ (p : Position) (c : UInt32) (v : Node),
    a ≠ paddedSeed k.publicKey.seed ++ addressBytes p (.chain c 15) ++ v.val) ∧
  (∀ (p : Position) (kp c : UInt32) (v : Node),
    a ≠ paddedSeed k.publicKey.seed ++ statelessAddressBytes p (.chain kp c 15) ++ v.val) ∧
  (∀ (p : Position) (l r : Node),
    a = paddedSeed k.publicKey.seed ++ addressBytes p .tree ++ (l.val ++ r.val) →
    ∃ loc : Location, loc.depth < k.layout.depth ∧ loc.index < 2 ^ loc.depth ∧
      p = loc.position ∧
      r = (Oracle.fxValue (query .keygen) k (Fxmss.child loc 1) (k.layout.depth - (loc.depth + 1))).read evalHash) ∧
  (∀ (loc : Location) (payload : Bytes), loc.depth ≤ k.layout.depth → loc.index < 2 ^ loc.depth →
    payload.length = 512 →
    a = paddedSeed k.publicKey.seed ++ addressBytes loc.position .wotsPk ++ payload →
    payload = ((List.range 32).map (fun c =>
      (Oracle.sfSecret (query .keygen) k loc.position c >>= fun v =>
        WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed loc.position c) 0 v 15).read evalHash)).flatMap Subtype.val) ∧
  (∀ (p : Position) (m : Digest) (j : UInt16),
    a = grindInput k.publicKey.seed p m j →
    (∃ (r : Node) (inner : Digest), m = evalHash (r.val ++ k.publicKey.seed.val ++ inner.val ++ p.bytes)) ∧
    (∀ (c : UInt16) (ds : List Nat),
      WotsC.grind (@WotsC.digitsAt ⟨evalHash⟩ k.publicKey.seed p m) 0 65536 = some (c, ds) →
      j.toNat ≤ c.toNat))

private theorem extraPriv_empty (k : StatefulSecretKey) (evalHash : Bytes → Digest) {a : Bytes}
    (h1 : ∀ (p : Position) (c : UInt32) (v : Node),
      a ≠ paddedSeed k.publicKey.seed ++ addressBytes p (.chain c 15) ++ v.val)
    (h2 : ∀ (p : Position) (kp c : UInt32) (v : Node),
      a ≠ paddedSeed k.publicKey.seed ++ statelessAddressBytes p (.chain kp c 15) ++ v.val)
    (h3 : ∀ (p : Position) (l r : Node),
      a ≠ paddedSeed k.publicKey.seed ++ addressBytes p .tree ++ (l.val ++ r.val))
    (h4 : ∀ (loc : Location) (payload : Bytes), loc.depth ≤ k.layout.depth → loc.index < 2 ^ loc.depth →
      payload.length = 512 →
      a ≠ paddedSeed k.publicKey.seed ++ addressBytes loc.position .wotsPk ++ payload)
    (h5 : ∀ (p : Position) (m : Digest) (j : UInt16),
      a ≠ grindInput k.publicKey.seed p m j) :
    ExtraPrivSpec k evalHash a :=
  ⟨h1, h2, fun p l r eq => False.elim (h3 p l r eq),
   fun loc pl hd hi hlen eq => False.elim (h4 loc pl hd hi hlen eq),
   fun p m j eq => False.elim (h5 p m j eq)⟩

private theorem grindInput_len (seed : Node) (p : Position) (m : Digest) (j : UInt16) :
    (grindInput seed p m j).length = 116 := by
  have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  have ha : (addressBytes p .grind).length = 22 := rfl
  unfold grindInput
  simp [hp, ha, m.property]

private theorem extraPriv_of_padded_tag (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    {a addr payload : Bytes} (ha : a = paddedSeed k.publicKey.seed ++ addr ++ payload)
    (hlenAddr : addr.length = 22)
    (htagSfChain : addr[9]? ≠ some (StatefulRole.chain 0 0).fields.tag)
    (htagSlChain : addr[9]? ≠ some (StatelessRole.chain 0 0 0).fields.tag)
    (htagTree : addr[9]? ≠ some StatefulRole.tree.fields.tag)
    (htagWots : addr[9]? ≠ some StatefulRole.wotsPk.fields.tag)
    (hlenNe30 : payload.length ≠ 30) :
    ExtraPrivSpec k evalHash a := by
  refine extraPriv_empty k evalHash ?_ ?_ ?_ ?_ ?_
  · intro p c v eq
    exact addr_tag_ne_of_padded hlenAddr rfl
      (by simpa [addressBytes, packAddress_tag, StatefulRole.fields] using htagSfChain) (ha.symm.trans eq)
  · intro p kp c v eq
    exact addr_tag_ne_of_padded hlenAddr rfl
      (by simpa [statelessAddressBytes, packAddress_tag, StatelessRole.fields] using htagSlChain) (ha.symm.trans eq)
  · intro p l r eq
    exact addr_tag_ne_of_padded hlenAddr rfl
      (by simpa [addressBytes, packAddress_tag, StatefulRole.fields] using htagTree) (ha.symm.trans eq)
  · intro loc pl _ _ _ eq
    exact addr_tag_ne_of_padded hlenAddr rfl
      (by simpa [addressBytes, packAddress_tag, StatefulRole.fields] using htagWots) (ha.symm.trans eq)
  · intro p m j eq
    have := congrArg List.length (ha.symm.trans eq)
    rw [grindInput_len] at this
    have hp : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
    simp [hp, hlenAddr] at this
    omega

private theorem extraPriv_of_rSeed (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) {r : Node} {tail a : Bytes}
    (ha : a = r.val ++ k.publicKey.seed.val ++ tail) :
    ExtraPrivSpec k evalHash a := by
  refine extraPriv_empty k evalHash ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ eq; exact ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using ha.symm.trans eq)
  · intro _ _ _ _ eq; exact ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using ha.symm.trans eq)
  · intro _ _ _ eq; exact ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using ha.symm.trans eq)
  · intro _ _ _ _ _ eq; exact ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using ha.symm.trans eq)
  · intro p m j eq; unfold grindInput at eq
    exact ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using ha.symm.trans eq)

private theorem hmac_extraPriv_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (role : Phase) (key : Node) (padByte : UInt8)
    (hpad : padByte = 0 ∨ padByte = 255) (msg : Bytes) :
    AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
      (Oracle.hmac (query role) (key.val ++ List.replicate 48 padByte) msg) := by
  have hcheck : ∀ (xorByte : UInt8) (tail : Bytes), xorByte = 0x36 ∨ xorByte = 0x5c →
      ExtraPrivSpec k evalHash (((key.val ++ List.replicate 48 padByte).map (· ^^^ xorByte)) ++ tail) := by
    intro xorByte tail hxor
    have hne0 : padByte ^^^ xorByte ≠ 0 := by rcases hpad with rfl | rfl <;> rcases hxor with rfl | rfl <;> decide
    refine extraPriv_empty k evalHash ?_ ?_ ?_ ?_ ?_
    · intro _ _ _ eq; exact ne_hmacPad_of_paddedSeed (seed := k.publicKey.seed) (prf := key) hne0 tail _ (by simpa [List.append_assoc] using eq)
    · intro _ _ _ _ eq; exact ne_hmacPad_of_paddedSeed (seed := k.publicKey.seed) (prf := key) hne0 tail _ (by simpa [List.append_assoc] using eq)
    · intro _ _ _ eq; exact ne_hmacPad_of_paddedSeed (seed := k.publicKey.seed) (prf := key) hne0 tail _ (by simpa [List.append_assoc] using eq)
    · intro _ _ _ _ _ eq; exact ne_hmacPad_of_paddedSeed (seed := k.publicKey.seed) (prf := key) hne0 tail _ (by simpa [List.append_assoc] using eq)
    · intro p m j eq; unfold grindInput at eq
      exact ne_hmacPad_of_paddedSeed (seed := k.publicKey.seed) (prf := key) hne0 tail _ (by simpa [List.append_assoc] using eq)
  unfold Oracle.hmac
  apply auditRowPred_bind
  · exact ⟨fun _ => hcheck 0x36 _ (Or.inl rfl), trivial⟩
  · exact ⟨fun _ => hcheck 0x5c _ (Or.inr rfl), trivial⟩

theorem auditRowPred_walk_lt {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {step : Nat → Node → Query Node}
    (hstep : ∀ j v, j < 15 → AuditRowPred evalHash P (step j v)) :
    ∀ (start : Nat) (v : Node) (steps : Nat), start + steps ≤ 15 →
      AuditRowPred evalHash P (WotsC.walk step start v steps)
  | _, _, 0, _ => trivial
  | start, v, n + 1, hle => by
      simp only [WotsC.walk]
      exact auditRowPred_bind (hstep start v (by omega))
        (auditRowPred_walk_lt hstep (start + 1) _ n (by omega))

theorem auditRowPred_mapM_local {α β : Type} {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {f : α → Query β} (hf : ∀ x, AuditRowPred evalHash P (f x)) :
    ∀ xs : List α, AuditRowPred evalHash P (xs.mapM f)
  | [] => trivial
  | x :: xs => by
      simp only [List.mapM_cons]
      exact auditRowPred_bind (hf x) (auditRowPred_bind (auditRowPred_mapM_local hf xs) trivial)

theorem auditRowPred_chains_le {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {sec : Nat → Query Node} {step : Nat → Nat → Node → Query Node}
    (hsec : ∀ c, AuditRowPred evalHash P (sec c))
    (hstep : ∀ c j v, j < 15 → AuditRowPred evalHash P (step c j v)) :
    ∀ (c : Nat) (ds : List Nat), (∀ d ∈ ds, d ≤ 15) →
      AuditRowPred evalHash P (Oracle.chains sec step c ds)
  | _, [], _ => trivial
  | c, d :: ds, hds => by
      simp only [Oracle.chains]
      exact auditRowPred_bind (hsec c)
        (auditRowPred_bind (auditRowPred_walk_lt (hstep c) 0 _ d (by have := hds d List.mem_cons_self; omega))
          (auditRowPred_bind (auditRowPred_chains_le hsec hstep (c + 1) ds (fun x hx => hds x (List.mem_cons_of_mem _ hx))) trivial))

theorem auditRowPred_endpoints_le {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {step : Nat → Nat → Node → Query Node}
    (hstep : ∀ c j v, j < 15 → AuditRowPred evalHash P (step c j v)) :
    ∀ (c : Nat) (ds : List Nat) (vs : List Node), (∀ d ∈ ds, d ≤ 15) →
      AuditRowPred evalHash P (WotsC.endpoints step c ds vs)
  | _, [], _, _ => trivial
  | _, _ :: _, [], _ => trivial
  | c, d :: ds, v :: vs, hds => by
      simp only [WotsC.endpoints]
      have hd : d ≤ 15 := hds d List.mem_cons_self
      exact auditRowPred_bind (auditRowPred_walk_lt (hstep c) d v (15 - d) (by omega))
        (auditRowPred_bind (auditRowPred_endpoints_le hstep (c + 1) ds vs (fun x hx => hds x (List.mem_cons_of_mem _ hx))) trivial)

theorem auditRowPred_tree_local {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {leaf : Nat → Query Node} {par : Nat → Nat → Node → Node → Query Node}
    (hleaf : ∀ i, AuditRowPred evalHash P (leaf i))
    (hpar : ∀ h i l r, AuditRowPred evalHash P (par h i l r)) :
    ∀ (h i : Nat), AuditRowPred evalHash P (Oracle.tree leaf par h i)
  | 0, i => hleaf i
  | h + 1, i =>
      auditRowPred_bind (auditRowPred_tree_local hleaf hpar h (2 * i))
        (auditRowPred_bind (auditRowPred_tree_local hleaf hpar h (2 * i + 1)) (hpar (h + 1) i _ _))

theorem auditRowPred_path_local {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {leaf : Nat → Query Node} {par : Nat → Nat → Node → Node → Query Node}
    (hleaf : ∀ i, AuditRowPred evalHash P (leaf i))
    (hpar : ∀ h i l r, AuditRowPred evalHash P (par h i l r)) :
    ∀ (n level i : Nat), AuditRowPred evalHash P (Oracle.path leaf par level i n)
  | 0, _, _ => trivial
  | n + 1, level, i =>
      auditRowPred_bind (auditRowPred_tree_local hleaf hpar level _)
        (auditRowPred_bind (auditRowPred_path_local hleaf hpar n (level + 1) (i / 2)) trivial)

theorem auditRowPred_climb_local {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {par : Nat → Nat → Node → Node → Query Node}
    (hpar : ∀ h i l r, AuditRowPred evalHash P (par h i l r)) :
    ∀ (xs : List Node) (h i : Nat) (v : Node), AuditRowPred evalHash P (Oracle.climb par h i v xs)
  | [], _, _, _ => trivial
  | x :: xs, h, i, v => by
      simp only [Oracle.climb]
      split
      · exact auditRowPred_bind (hpar (h + 1) (i / 2) v x) (auditRowPred_climb_local hpar xs (h + 1) (i / 2) _)
      · exact auditRowPred_bind (hpar (h + 1) (i / 2) x v) (auditRowPred_climb_local hpar xs (h + 1) (i / 2) _)

private theorem sfStep_extraPriv_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (role : Phase) (p : Position) (c j : Nat) (hj : j < 15) (v : Node) :
    AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
      (Oracle.sfStep (query role) k.publicKey.seed p c j v) := by
  unfold Oracle.sfStep chainHash
  refine ⟨fun _ => extraPriv_empty k evalHash ?_ ?_ ?_ ?_ ?_, trivial⟩
  · intro p' c' v' eq
    obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
    have ⟨_, hrole⟩ := statefulAddress_injective ha
    have hstep := (StatefulRole.chain.inj hrole).2
    have hnat := congrArg UInt32.toNat hstep
    have h15 : (15 : UInt32).toNat = 15 := rfl
    simp only [UInt32.toNat_ofNat', h15] at hnat
    rw [Nat.mod_eq_of_lt (by omega)] at hnat
    omega
  · intro p' kp' c' v' eq
    exact addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]) eq
  · intro p' l r eq
    exact addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields]) eq
  · intro loc pl _ _ _ eq
    exact addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields]) eq
  · intro p' m j' eq
    have := congrArg List.length eq
    rw [grindInput_len] at this
    have hp : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
    have ha : (addressBytes p (.chain c.toUInt32 j.toUInt32)).length = 22 := rfl
    simp [hp, ha, v.property] at this

private theorem slStep_extraPriv_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (role : Phase) (s : Stateless.Site) (c j : Nat) (hj : j < 15) (v : Node) :
    AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
      (Oracle.slStep (query role) k.publicKey.seed s c j v) := by
  unfold Oracle.slStep Oracle.tweak
  refine ⟨fun _ => extraPriv_empty k evalHash ?_ ?_ ?_ ?_ ?_, trivial⟩
  · intro p' c' v' eq
    exact addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq
  · intro p' kp' c' v' eq
    obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
    have ⟨_, hrole⟩ := statelessAddress_injective ha
    have hstep := (StatelessRole.chain.inj hrole).2.2
    have hnat := congrArg UInt32.toNat hstep
    have h15 : (15 : UInt32).toNat = 15 := rfl
    simp only [UInt32.toNat_ofNat', h15] at hnat
    rw [Nat.mod_eq_of_lt (by omega)] at hnat
    omega
  · intro p' l r eq
    exact addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq
  · intro loc pl _ _ _ eq
    exact addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq
  · intro p' m j' eq
    have := congrArg List.length eq
    rw [grindInput_len] at this
    have hp : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
    have ha : (statelessAddressBytes s.position (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32)).length = 22 := rfl
    simp [hp, ha, v.property] at this

private theorem location_eq_of_position_eq {l1 l2 : Location}
    (hd1 : l1.depth ≤ 63) (hd2 : l2.depth ≤ 63)
    (hi1 : l1.index < 2 ^ l1.depth) (hi2 : l2.index < 2 ^ l2.depth)
    (hpos : l1.position = l2.position) : l1 = l2 := by
  have hh := congrArg Position.height hpos
  have hi := congrArg Position.index hpos
  simp only [Location.position] at hh hi
  have hdEq : l1.depth = l2.depth := by
    have := congrArg UInt8.toNat hh
    simp only [UInt8.toNat_ofNat'] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hiLt1 : l1.index < 2 ^ 64 := Nat.lt_of_lt_of_le hi1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hiLt2 : l2.index < 2 ^ 64 := Nat.lt_of_lt_of_le hi2 (Nat.pow_le_pow_right (by omega) (by omega))
  have hiEq : l1.index = l2.index := by
    have := congrArg UInt64.toNat hi
    simp only [UInt64.toNat_ofNat'] at this
    rw [Nat.mod_eq_of_lt hiLt1, Nat.mod_eq_of_lt hiLt2] at this
    exact this
  cases l1; cases l2; simp only at hdEq hiEq; subst hdEq; subst hiEq; rfl

private theorem sfLeaf_extraPriv_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hle63 : k.layout.depth ≤ 63) (role : Phase) (loc : Location)
    (hd : loc.depth ≤ k.layout.depth) (hi : loc.index < 2 ^ loc.depth) :
    AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
      (Oracle.sfLeaf (query role) k loc) := by
  unfold Oracle.sfLeaf
  apply auditRowPred_bind
  · apply auditRowPred_mapM_local
    intro c
    apply auditRowPred_bind
    · unfold Oracle.sfSecret
      exact ⟨fun _ => extraPriv_of_padded_tag k evalHash rfl rfl
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields])
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
        (by simp [k.skSeed.property]), trivial⟩
    · exact auditRowPred_walk_lt (fun j v hj => sfStep_extraPriv_spec k evalHash role loc.position c j hj v) 0 _ 15 (by omega)
  · refine ⟨fun _ => ⟨
      fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields]) eq,
      fun _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]) eq,
      fun _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields]) eq),
      fun loc' pl hd' hi' _ eq => ?_,
      fun _ _ _ eq => False.elim (by
        have := congrArg List.length eq
        rw [grindInput_len] at this
        have hp : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
        have ha : (addressBytes loc.position .wotsPk).length = 22 := rfl
        have hlenL : (((List.mapM (fun c => Oracle.sfSecret (query role) k loc.position c >>= fun v =>
            WotsC.walk (Oracle.sfStep (query role) k.publicKey.seed loc.position c) 0 v 15) (List.range 32)).read evalHash).flatMap Subtype.val).length = 512 := by
          have hml : ∀ (xs : List Nat),
              ((xs.mapM (fun c => Oracle.sfSecret (query role) k loc.position c >>= fun v =>
                WotsC.walk (Oracle.sfStep (query role) k.publicKey.seed loc.position c) 0 v 15)).read evalHash).length = xs.length := by
            intro xs; induction xs with
            | nil => rfl
            | cons x rest ih =>
                simp only [List.mapM_cons, Shared.read_bind, Shared.read_pure, List.length_cons, ih]
          have hfm : ∀ (ns : List Node), (ns.flatMap Subtype.val).length = ns.length * 16 := by
            intro ns; induction ns with
            | nil => rfl
            | cons n rest ih =>
                rw [List.flatMap_cons, List.length_append, n.property, ih, List.length_cons]; omega
          rw [hfm, hml, List.length_range]
        simp only [List.length_append, hp, ha, hlenL] at this; omega)⟩, trivial⟩
    obtain ⟨ha, hpl⟩ := addr_eq_extract rfl rfl eq
    have hpos := (statefulAddress_injective ha).1
    have hlocEq : loc = loc' := location_eq_of_position_eq (by omega) (by omega) hi hi' hpos
    subst hlocEq
    rw [← hpl]
    have hmapEq : ∀ (xs : List Nat),
        (xs.mapM (fun c => Oracle.sfSecret (query role) k loc.position c >>= fun v =>
          WotsC.walk (Oracle.sfStep (query role) k.publicKey.seed loc.position c) 0 v 15)).read evalHash =
        xs.map (fun c => (Oracle.sfSecret (query .keygen) k loc.position c >>= fun v =>
          WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed loc.position c) 0 v 15).read evalHash) := by
      intro xs; induction xs with
      | nil => rfl
      | cons c cs ih =>
          have hw : ∀ (st : Nat) (v : Node) (n : Nat),
              (WotsC.walk (Oracle.sfStep (query role) k.publicKey.seed loc.position c) st v n).read evalHash =
              (WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed loc.position c) st v n).read evalHash := by
            intro st v n; induction n generalizing st v with
            | zero => rfl
            | succ m ihm =>
                simp only [WotsC.walk, Oracle.sfStep, chainHash, Shared.read_bind, Shared.read_map, Shared.read_query]
                exact ihm _ _
          have hh : (Oracle.sfSecret (query role) k loc.position c >>= fun v =>
              WotsC.walk (Oracle.sfStep (query role) k.publicKey.seed loc.position c) 0 v 15).read evalHash =
            (Oracle.sfSecret (query .keygen) k loc.position c >>= fun v =>
              WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed loc.position c) 0 v 15).read evalHash := by
            simp only [Oracle.sfSecret, Shared.read_bind, Shared.read_map, Shared.read_query, hw]
          simp only [List.mapM_cons, List.map_cons, Shared.read_bind, Shared.read_pure, hh, ih]
    rw [hmapEq]

private theorem fxValue_phase_indep_local (evalHash : Bytes → Digest) (r1 r2 : Phase) (k : StatefulSecretKey) :
    ∀ (n : Nat) (loc : Location),
      (Oracle.fxValue (query r1) k loc n).read evalHash =
      (Oracle.fxValue (query r2) k loc n).read evalHash
  | 0, loc => by
      have hmap : ∀ (xs : List Nat),
          (xs.mapM (fun c => Oracle.sfSecret (query r1) k loc.position c >>= fun v =>
            WotsC.walk (Oracle.sfStep (query r1) k.publicKey.seed loc.position c) 0 v 15)).read evalHash =
          (xs.mapM (fun c => Oracle.sfSecret (query r2) k loc.position c >>= fun v =>
            WotsC.walk (Oracle.sfStep (query r2) k.publicKey.seed loc.position c) 0 v 15)).read evalHash := by
        intro xs; induction xs with
        | nil => rfl
        | cons c cs ih =>
            have hw : ∀ (st : Nat) (v : Node) (n : Nat),
                (WotsC.walk (Oracle.sfStep (query r1) k.publicKey.seed loc.position c) st v n).read evalHash =
                (WotsC.walk (Oracle.sfStep (query r2) k.publicKey.seed loc.position c) st v n).read evalHash := by
              intro st v n; induction n generalizing st v with
              | zero => rfl
              | succ m ihm =>
                simp only [WotsC.walk, Oracle.sfStep, chainHash, Shared.read_bind, Shared.read_map, Shared.read_query]
                exact ihm _ _
            have hh : (Oracle.sfSecret (query r1) k loc.position c >>= fun v =>
                WotsC.walk (Oracle.sfStep (query r1) k.publicKey.seed loc.position c) 0 v 15).read evalHash =
              (Oracle.sfSecret (query r2) k loc.position c >>= fun v =>
                WotsC.walk (Oracle.sfStep (query r2) k.publicKey.seed loc.position c) 0 v 15).read evalHash := by
              simp only [Oracle.sfSecret, Shared.read_bind, Shared.read_map, Shared.read_query, hw]
            simp only [List.mapM_cons, Shared.read_bind, Shared.read_pure, hh, ih]
      simp only [Oracle.fxValue, Oracle.sfLeaf, Shared.read_bind, Shared.read_map, Shared.read_query, hmap]
  | m + 1, loc => by
      simp only [Oracle.fxValue]; split
      · exact fxValue_phase_indep_local evalHash r1 r2 k 0 loc
      · simp only [parentHash, Shared.read_bind]
        rw [fxValue_phase_indep_local evalHash r1 r2 k m (Fxmss.child loc 0),
          fxValue_phase_indep_local evalHash r1 r2 k m (Fxmss.child loc 1)]
        rfl

private theorem fxValue_extraPriv_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hle63 : k.layout.depth ≤ 63) (role : Phase) :
    ∀ (n : Nat) (loc : Location), loc.depth + n = k.layout.depth → loc.index < 2 ^ loc.depth →
      AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
        (Oracle.fxValue (query role) k loc n)
  | 0, loc, hsum, hi => sfLeaf_extraPriv_spec k evalHash hle63 role loc (by omega) hi
  | m + 1, loc, hsum, hi => by
      simp only [Oracle.fxValue]; split
      · exact sfLeaf_extraPriv_spec k evalHash hle63 role loc (by omega) hi
      · have h0lt : (Fxmss.child loc 0).index < 2 ^ (Fxmss.child loc 0).depth := by
          simp only [Fxmss.child, Nat.pow_succ]; omega
        have h1lt : (Fxmss.child loc 1).index < 2 ^ (Fxmss.child loc 1).depth := by
          simp only [Fxmss.child, Nat.pow_succ]; omega
        apply auditRowPred_bind (fxValue_extraPriv_spec k evalHash hle63 role m (Fxmss.child loc 0) (by simp [Fxmss.child]; omega) h0lt)
        apply auditRowPred_bind (fxValue_extraPriv_spec k evalHash hle63 role m (Fxmss.child loc 1) (by simp [Fxmss.child]; omega) h1lt)
        unfold parentHash
        refine ⟨fun _ => ⟨
          fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields]) eq,
          fun _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]) eq,
          fun p' l r eq => ?_,
          fun _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields]) eq),
          fun _ _ _ eq => False.elim (by
            have := congrArg List.length eq
            rw [grindInput_len] at this
            have hp : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
            have ha : (addressBytes loc.position .tree).length = 22 := rfl
            have h0L : ((Oracle.fxValue (query role) k (Fxmss.child loc 0) m).read evalHash).val.length = 16 :=
              ((Oracle.fxValue (query role) k (Fxmss.child loc 0) m).read evalHash).property
            have h1L : ((Oracle.fxValue (query role) k (Fxmss.child loc 1) m).read evalHash).val.length = 16 :=
              ((Oracle.fxValue (query role) k (Fxmss.child loc 1) m).read evalHash).property
            simp [hp, ha, h0L, h1L] at this)⟩, trivial⟩
        obtain ⟨ha, hpl⟩ := addr_eq_extract rfl rfl eq
        have hpos := (statefulAddress_injective ha).1
        have h16r := congrArg (List.drop 16) hpl
        rw [List.drop_left' ((Oracle.fxValue (query role) k (Fxmss.child loc 0) m).read evalHash).property,
          List.drop_left' l.property] at h16r
        have hr : (Oracle.fxValue (query role) k (Fxmss.child loc 1) m).read evalHash = r := Subtype.ext h16r
        have hm : m = k.layout.depth - (loc.depth + 1) := by omega
        subst hm
        refine ⟨loc, by omega, hi, hpos.symm, ?_⟩
        rw [← hr]
        exact fxValue_phase_indep_local evalHash role .keygen k (k.layout.depth - (loc.depth + 1)) (Fxmss.child loc 1)

private theorem fxOpening_extraPriv_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hle63 : k.layout.depth ≤ 63) (loc : Location) :
    ∀ (n : Nat) (cur : Location), cur.depth + n = k.layout.depth → cur.index < 2 ^ cur.depth →
      AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
        (Oracle.fxOpening (query .signing) k loc cur n)
  | 0, _, _, _ => trivial
  | m + 1, cur, hsum, hidx => by
      simp only [Oracle.fxOpening]; split
      · trivial
      · have hclt : ∀ b : Bool, (Fxmss.child cur b.toNat).index < 2 ^ (Fxmss.child cur b.toNat).depth := by
          intro b; cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Fxmss.child, Nat.pow_succ] <;> omega
        apply auditRowPred_bind (fxOpening_extraPriv_spec k evalHash hle63 loc m _ (by simp [Fxmss.child]; omega) (hclt _))
        cases (Oracle.fxOpening (query .signing) k loc
            (Fxmss.child cur (loc.index.testBit (loc.depth - (cur.depth + 1))).toNat) m).read evalHash with
        | none => trivial
        | some _ =>
            apply auditRowPred_bind (fxValue_extraPriv_spec k evalHash hle63 .signing m _ (by simp [Fxmss.child]; omega) (hclt _))
            trivial

private theorem grind_row_le_winner {k : StatefulSecretKey} {evalHash : Bytes → Digest}
    (p : Position) (dig : Digest)
    (hdig : ∃ (r : Node) (inner : Digest), dig = evalHash (r.val ++ k.publicKey.seed.val ++ inner.val ++ p.bytes)) :
    ∀ (n start : Nat),
      (∀ c ds, WotsC.grind (@WotsC.digitsAt ⟨evalHash⟩ k.publicKey.seed p dig) 0 65536 = some (c, ds) →
        start ≤ c.toNat) →
      AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
        (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) k.publicKey.seed p dig j) start n)
  | 0, _, _ => trivial
  | m + 1, start, hle => by
      simp only [Oracle.grind]
      apply auditRowPred_bind
      · unfold grindHash
        refine ⟨fun _ => ⟨
          fun p' c' v' eq => by
            have := congrArg List.length eq; rw [grindInput_len] at this
            have hp : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
            have ha : (addressBytes p' (.chain c' 15)).length = 22 := rfl
            simp [hp, ha, v'.property] at this,
          fun p' kp' c' v' eq => by
            have := congrArg List.length eq; rw [grindInput_len] at this
            have hp : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
            have ha : (statelessAddressBytes p' (.chain kp' c' 15)).length = 22 := rfl
            simp [hp, ha, v'.property] at this,
          fun p' l' r' eq => False.elim (by
            have := congrArg List.length eq; rw [grindInput_len] at this
            have hp : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
            have ha : (addressBytes p' .tree).length = 22 := rfl
            simp [hp, ha, l'.property, r'.property] at this),
          fun loc' pl' _ _ hlen eq => False.elim (by
            have := congrArg List.length eq; rw [grindInput_len] at this
            have hp : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
            have ha : (addressBytes loc'.position .wotsPk).length = 22 := rfl
            simp [hp, ha, hlen] at this),
          fun p' m' j' eq => ?_⟩, trivial⟩
        have h106 := congrArg (List.drop 106) eq
        unfold grindInput at h106 eq
        have hlen106 : (paddedSeed k.publicKey.seed ++ (addressBytes p .grind).take 10 ++ dig.val).length = 106 := by
          have hp : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
          have ha : (addressBytes p .grind).length = 22 := rfl
          simp [hp, ha, dig.property]
        have hlen106' : (paddedSeed k.publicKey.seed ++ (addressBytes p' .grind).take 10 ++ m'.val).length = 106 := by
          have hp : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
          have ha : (addressBytes p' .grind).length = 22 := rfl
          simp [hp, ha, m'.property]
        have h74 := congrArg (fun xs => (xs.drop 74).take 32) eq
        have hmEq : dig = m' := by
          have hpre : (paddedSeed k.publicKey.seed ++ (addressBytes p .grind).take 10).length = 74 := by
            have hp : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
            have ha : (addressBytes p .grind).length = 22 := rfl
            simp [hp, ha]
          have hpre' : (paddedSeed k.publicKey.seed ++ (addressBytes p' .grind).take 10).length = 74 := by
            have hp : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
            have ha : (addressBytes p' .grind).length = 22 := rfl
            simp [hp, ha]
          simp only [List.append_assoc] at h74
          rw [← List.append_assoc (paddedSeed k.publicKey.seed), ← List.append_assoc (paddedSeed k.publicKey.seed),
            List.drop_left' hpre, List.drop_left' hpre', List.take_left' dig.property, List.take_left' m'.property] at h74
          exact Subtype.ext h74
        have hpEq : p = p' := by
          have h64 := congrArg (fun xs => (xs.drop 64).take 9) eq
          have hpLen : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
          simp only [List.append_assoc] at h64
          rw [List.drop_left' hpLen, List.drop_left' hpLen] at h64
          have htake9 : ∀ (q : Position) (tail : Bytes), ((addressBytes q .grind).take 10 ++ tail).take 9 = q.bytes := by
            intro q tail
            have hqb : q.bytes.length = 9 := by simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes]
            have h10 : ((addressBytes q .grind).take 10).take 9 = q.bytes := by
              rw [List.take_take]; simp only [Nat.min_eq_left (by omega : 9 ≤ 10)]
              unfold addressBytes packAddress
              simp only [List.append_assoc]
              exact List.take_left' hqb
            rw [List.take_append_of_le_length (by have : (addressBytes q .grind).length = 22 := rfl; simp [this])]
            exact h10
          rw [htake9 p, htake9 p'] at h64
          exact position_inj p p' h64
        subst hmEq; subst hpEq
        have hjEq : start.toUInt16 = j' := by
          rw [List.append_assoc (paddedSeed k.publicKey.seed ++ (addressBytes p .grind).take 10 ++ dig.val),
            List.append_assoc (paddedSeed k.publicKey.seed ++ (addressBytes p .grind).take 10 ++ dig.val),
            List.drop_left' hlen106, List.drop_left' hlen106'] at h106
          have h2 := congrArg (List.drop 8) h106
          rw [List.drop_left' (by simp), List.drop_left' (by simp)] at h2
          simp only [List.cons.injEq, and_true] at h2
          simp only [← UInt8.toNat_inj, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
            show (8 : UInt16).toNat = 8 from rfl, Nat.shiftRight_eq_div_pow, show 2 ^ (8 % 16) = 256 from rfl] at h2
          have := start.toUInt16.toNat_lt
          have := j'.toNat_lt
          apply UInt16.toNat_inj.mp
          omega
        rw [← hjEq]
        refine ⟨hdig, fun c' ds' hgr =>
          Nat.le_trans (by simp only [UInt16.toNat_ofNat']; exact Nat.mod_le _ _) (hle c' ds' hgr)⟩
      · cases hres : (wotsDigits <$> grindHash (query .signing) k.publicKey.seed p dig start.toUInt16).read evalHash with
        | some _ => trivial
        | none =>
            apply grind_row_le_winner p dig hdig m (start + 1)
            intro c ds hgr
            have hsc := hle c ds hgr
            by_cases heq : start = c.toNat
            · exfalso
              have hval := WotsC.grind_sound hgr
              have hdig : (@WotsC.digitsAt ⟨evalHash⟩ k.publicKey.seed p dig) start.toUInt16 = none := hres
              rw [heq] at hdig
              have hc : c.toNat.toUInt16 = c := by simp
              rw [hc, hval] at hdig
              cases hdig
            · omega

theorem oracle_grind_read_eq (evalHash : Bytes → Digest) (seed : Node) (p : Position) (dig : Digest) :
    ∀ (fuel start : Nat),
      (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) seed p dig j) start fuel).read evalHash =
      WotsC.grind (@WotsC.digitsAt ⟨evalHash⟩ seed p dig) start fuel
  | 0, _ => rfl
  | m + 1, start => by
      simp only [Oracle.grind, WotsC.grind, Shared.read_bind]
      have h1 : (wotsDigits <$> grindHash (query .signing) seed p dig start.toUInt16).read evalHash =
          @WotsC.digitsAt ⟨evalHash⟩ seed p dig start.toUInt16 := rfl
      rw [h1]
      cases @WotsC.digitsAt ⟨evalHash⟩ seed p dig start.toUInt16 with
      | none => exact oracle_grind_read_eq evalHash seed p dig m (start + 1)
      | some _ => simp [Shared.read_pure]

attribute [local irreducible] Oracle.grind WotsC.grind Oracle.fxOpening Oracle.fxValue Oracle.sfLeaf Oracle.chains Oracle.hmac Oracle.sfSecret Oracle.sfStep WotsC.walk in
private theorem sfSign_extraPriv_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (hle63 : k.layout.depth ≤ 63) (loc : Location) (f : Bytes) :
    AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
      (Oracle.sfSign (query .signing) k loc f) := by
  letI : HashSemantics := ⟨evalHash⟩
  unfold Oracle.sfSign
  apply auditRowPred_bind (hmac_extraPriv_spec k evalHash .signing k.skPrf 255 (Or.inr rfl) _)
  let r := (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
    (k.publicKey.seed.val ++ loc.position.bytes ++ f)).read evalHash
  apply auditRowPred_bind
  · unfold messageHash
    apply auditRowPred_bind
    · exact ⟨fun _ => extraPriv_of_rSeed k evalHash hgood (r := r) (tail := k.publicKey.sfRoot.val ++ loc.position.bytes ++ f) (by simp [r, List.append_assoc]), trivial⟩
    · exact ⟨fun _ => extraPriv_of_rSeed k evalHash hgood (r := r) (tail := (evalHash (r.val ++ k.publicKey.seed.val ++ k.publicKey.sfRoot.val ++ loc.position.bytes ++ f)).val ++ loc.position.bytes) (by simp [r, List.append_assoc, Shared.read_query]), trivial⟩
  · let dig := (messageHash (query .signing) r k.publicKey.seed k.publicKey.sfRoot loc.position f).read evalHash
    have hdig : ∃ (r' : Node) (inner' : Digest), dig = evalHash (r'.val ++ k.publicKey.seed.val ++ inner'.val ++ loc.position.bytes) :=
      ⟨r, evalHash (r.val ++ k.publicKey.seed.val ++ k.publicKey.sfRoot.val ++ loc.position.bytes ++ f),
        by simp [dig, messageHash, Shared.read_bind, Shared.read_query, List.append_assoc]⟩
    apply auditRowPred_bind (grind_row_le_winner loc.position dig hdig 65536 0 (fun _ _ _ => Nat.zero_le _))
    cases hg : (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) k.publicKey.seed loc.position dig j) 0 65536).read evalHash with
    | none => trivial
    | some pair =>
        rcases pair with ⟨c, ds⟩
        have hdsLe : ∀ d ∈ ds, d ≤ 15 := by
          have hgr : WotsC.grind (@WotsC.digitsAt ⟨evalHash⟩ k.publicKey.seed loc.position dig) 0 65536 = some (c, ds) := by
            rw [← oracle_grind_read_eq evalHash k.publicKey.seed loc.position dig 65536 0]; exact hg
          exact (WotsC.digit_facts (WotsC.grind_sound hgr)).2.2
        apply auditRowPred_bind (fxOpening_extraPriv_spec k evalHash hle63 loc k.layout.depth Fxmss.root (by simp [Fxmss.root]) (by simp [Fxmss.root]))
        cases (Oracle.fxOpening (query .signing) k loc Fxmss.root k.layout.depth).read evalHash with
        | none => trivial
        | some _ =>
            apply auditRowPred_bind
            · apply auditRowPred_chains_le _ (fun ch j v hj => sfStep_extraPriv_spec k evalHash .signing loc.position ch j hj v) 0 ds hdsLe
              intro ch; unfold Oracle.sfSecret
              exact ⟨fun _ => extraPriv_of_padded_tag k evalHash rfl rfl
                (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
                (by simp [addressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields])
                (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
                (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
                (by simp [k.skSeed.property]), trivial⟩
            · trivial

private theorem slLeaf_extraPriv_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (role : Phase) (p : Position) (kp : Nat) :
    AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
      (Oracle.slLeaf (query role) k.publicKey.seed k.skSeed p kp) := by
  unfold Oracle.slLeaf
  apply auditRowPred_bind
  · apply auditRowPred_mapM_local
    intro c
    apply auditRowPred_bind
    · unfold Oracle.slSecret Oracle.tweak
      exact ⟨fun _ => extraPriv_of_padded_tag k evalHash rfl rfl
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
        (by simp [k.skSeed.property]), trivial⟩
    · exact auditRowPred_walk_lt (fun j v hj => slStep_extraPriv_spec k evalHash role ⟨p, kp⟩ c j hj v) 0 _ 15 (by omega)
  · unfold Oracle.tweak
    exact ⟨fun _ => extraPriv_of_padded_tag k evalHash rfl rfl
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
      (by
        have hml : ∀ (xs : List Nat),
            ((xs.mapM (fun c => Oracle.slSecret (query role) k.publicKey.seed k.skSeed ⟨p, kp⟩ c >>= fun v =>
              WotsC.walk (Oracle.slStep (query role) k.publicKey.seed ⟨p, kp⟩ c) 0 v 15)).read evalHash).length = xs.length := by
          intro xs; induction xs with
          | nil => rfl
          | cons _ _ ih => simp only [List.mapM_cons, Shared.read_bind, Shared.read_pure, List.length_cons, ih]
        have hfm : ∀ (ns : List Node), (ns.flatMap Subtype.val).length = ns.length * 16 := by
          intro ns; induction ns with
          | nil => rfl
          | cons n _ ih => rw [List.flatMap_cons, List.length_append, n.property, ih, List.length_cons]; omega
        rw [hfm, hml, List.length_range]; decide), trivial⟩

private theorem slParent_extraPriv_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (role : Phase) (p : Position) (h j : Nat) (l r : Node) :
    AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
      (Oracle.slParent (query role) k.publicKey.seed p h j l r) := by
  unfold Oracle.slParent Oracle.tweak
  exact ⟨fun _ => extraPriv_of_padded_tag k evalHash rfl rfl
    (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
    (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
    (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
    (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
    (by simp [l.property, r.property]), trivial⟩

private theorem fors_extraPriv_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (bot : Stateless.Site) :
    (∀ idx, AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
      (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed bot idx)) ∧
    (∀ sel flat, sel.bottom = bot → AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
      (Oracle.recoverForest (query .signing) k.publicKey.seed sel flat)) := by
  have hfmMod : ∀ (ns : List Node), (ns.flatMap Subtype.val).length % 16 = 0 := by
    intro ns; induction ns with
    | nil => simp
    | cons n _ ih => rw [List.flatMap_cons, List.length_append, n.property]; omega
  have hleaf : ∀ j, AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
      (forsLeafQ .signing k.publicKey.seed k.skSeed bot j) := by
    intro j; unfold forsLeafQ Oracle.forsHash Oracle.tweak
    apply auditRowPred_bind
    · exact ⟨fun _ => extraPriv_of_padded_tag k evalHash rfl rfl
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
        (by simp [k.skSeed.property]), trivial⟩
    · exact ⟨fun _ => extraPriv_of_padded_tag k evalHash rfl rfl
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
        (by intro h
            have hp : ((truncate16 <$> query .signing (paddedSeed k.publicKey.seed ++ statelessAddressBytes bot.position (StatelessRole.forsPrf bot.keypair.toUInt32 j.toUInt32) ++ k.skSeed.val)).read evalHash).val.length = 16 :=
              ((truncate16 <$> query .signing (paddedSeed k.publicKey.seed ++ statelessAddressBytes bot.position (StatelessRole.forsPrf bot.keypair.toUInt32 j.toUInt32) ++ k.skSeed.val)).read evalHash).property
            omega), trivial⟩
  have hpar : ∀ h i l r', AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
      (Oracle.forsParent (query .signing) k.publicKey.seed bot h i l r') := by
    intro h i l r'; unfold Oracle.forsParent Oracle.forsHash Oracle.tweak
    exact ⟨fun _ => extraPriv_of_padded_tag k evalHash rfl rfl
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
      (by simp [l.property, r'.property]), trivial⟩
  refine ⟨fun idx => ?_, fun sel flat hbot => ?_⟩
  · unfold Oracle.forsOpen
    apply auditRowPred_bind
    · unfold Oracle.tweak
      exact ⟨fun _ => extraPriv_of_padded_tag k evalHash rfl rfl
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
        (by simp [k.skSeed.property]), trivial⟩
    · apply auditRowPred_bind (auditRowPred_path_local hleaf hpar Params.forsHeight 0 idx)
      trivial
  · subst hbot
    unfold Oracle.recoverForest
    have hfor : ∀ is sig, AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
        (Oracle.forest (query .signing) k.publicKey.seed sel.bottom is sig) := by
      intro is; induction is with
      | nil => intro sig; cases sig <;> trivial
      | cons i is ih =>
          intro sig; cases sig with
          | nil => trivial
          | cons v vs =>
              simp only [Oracle.forest]
              apply auditRowPred_bind
              · unfold Oracle.forsHash Oracle.tweak
                exact ⟨fun _ => extraPriv_of_padded_tag k evalHash rfl rfl
                  (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
                  (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
                  (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
                  (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
                  (by simp [v.property]), trivial⟩
              · apply auditRowPred_bind (auditRowPred_climb_local hpar _ 0 i _)
                apply auditRowPred_bind (ih _); trivial
    apply auditRowPred_bind (hfor sel.indices flat)
    unfold Oracle.tweak
    exact ⟨fun _ => extraPriv_of_padded_tag k evalHash rfl rfl
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
      (by intro h; exact absurd (h ▸ hfmMod _) (by decide)), trivial⟩

attribute [local irreducible] Oracle.tree Oracle.slLeaf Oracle.forsParent Oracle.slParent Oracle.xmss Oracle.climb Oracle.forest Oracle.forsOpen Oracle.recoverForest Oracle.signLayers Oracle.hmac Oracle.slSecret Oracle.slStep Oracle.chains Oracle.path Oracle.tweak WotsC.walk WotsC.endpoints in
private theorem slSign_extraPriv_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (f : Bytes) (rand : Option Node) :
    AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
      (Oracle.slSign (query .signing) k f rand) := by
  unfold Oracle.slSign
  apply auditRowPred_bind (hmac_extraPriv_spec k evalHash .signing k.skPrf 0 (Or.inl rfl) _)
  let r := (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 0)
    ((rand.getD k.publicKey.seed).val ++ f)).read evalHash
  apply auditRowPred_bind
  · unfold Oracle.selection
    apply auditRowPred_bind
    · exact ⟨fun _ => extraPriv_of_rSeed k evalHash hgood (r := r) (tail := k.publicKey.slRoot.val ++ f) (by simp [r, List.append_assoc]), trivial⟩
    · exact ⟨fun _ => extraPriv_of_rSeed k evalHash hgood (r := r) (tail := (evalHash (r.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ f)).val ++ [0, 0, 0, 0]) (by simp [r, List.append_assoc, Shared.read_query]), trivial⟩
  · let sel := (Oracle.selection (query .signing) k.publicKey r f).read evalHash
    have hfmMod : ∀ (ns : List Node), (ns.flatMap Subtype.val).length % 16 = 0 := by
      intro ns; induction ns with
      | nil => simp
      | cons n _ ih => rw [List.flatMap_cons, List.length_append, n.property]; omega
    apply auditRowPred_bind (auditRowPred_mapM_local (fors_extraPriv_spec k evalHash sel.bottom).1 sel.indices)
    apply auditRowPred_bind ((fors_extraPriv_spec k evalHash sel.bottom).2 sel _ rfl)
    have hdigLe : ∀ (x n : Nat), ∀ d ∈ Stateless.digits x 4 n, d ≤ 15 := by
      intro x n d hd
      simp only [Stateless.digits, List.mem_map] at hd
      rcases hd with ⟨i, _, rfl⟩
      omega
    have hlayers : ∀ sites msg, AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
        (Oracle.signLayers (query .signing) k.publicKey.seed k.skSeed msg sites) := by
      intro sites; induction sites with
      | nil => intro _; simp only [Oracle.signLayers]; trivial
      | cons s ss ih =>
          intro msg; simp only [Oracle.signLayers]
          have htwLe : ∀ d ∈ Stateless.twDigits msg, d ≤ 15 := fun d hd => by
            unfold Stateless.twDigits at hd
            rcases List.mem_append.mp hd with h1 | h2
            · exact hdigLe _ 32 d h1
            · exact hdigLe _ 3 d h2
          apply auditRowPred_bind
          · apply auditRowPred_chains_le _ (fun ch j v hj => slStep_extraPriv_spec k evalHash .signing s ch j hj v) 0 _ htwLe
            intro ch; unfold Oracle.slSecret Oracle.tweak
            exact ⟨fun _ => extraPriv_of_padded_tag k evalHash rfl rfl
              (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
              (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
              (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
              (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
              (by simp [k.skSeed.property]), trivial⟩
          · apply auditRowPred_bind (auditRowPred_path_local (slLeaf_extraPriv_spec k evalHash .signing s.position)
                (slParent_extraPriv_spec k evalHash .signing s.position) Params.xmssHeight 0 s.keypair)
            apply auditRowPred_bind
            · unfold Oracle.xmss
              apply auditRowPred_bind (auditRowPred_endpoints_le (fun ch j v hj => slStep_extraPriv_spec k evalHash .signing s ch j hj v) 0 _ _ htwLe)
              apply auditRowPred_bind
              · unfold Oracle.tweak
                exact ⟨fun _ => extraPriv_of_padded_tag k evalHash rfl rfl
                  (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
                  (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
                  (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
                  (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields])
                  (by intro h; exact absurd (h ▸ hfmMod _) (by decide)), trivial⟩
              · exact auditRowPred_climb_local (slParent_extraPriv_spec k evalHash .signing s.position) _ 0 s.keypair _
            · apply auditRowPred_bind (ih _); trivial
    apply auditRowPred_bind (hlayers sel.sites _); trivial

attribute [local irreducible] Oracle.tree Oracle.fxValue Oracle.slLeaf Oracle.slParent Oracle.forsParent Oracle.xmss Oracle.recoverForest Oracle.signLayers Oracle.forsOpen Oracle.slSign Oracle.sfSign Oracle.selection Oracle.hmac Oracle.tweak Oracle.chains Oracle.path Oracle.climb Oracle.forest WotsC.walk WotsC.endpoints in
private theorem interact_extraPriv_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (hle63 : k.layout.depth ≤ 63) (b : Budget) :
    ∀ (fuel : Nat) (t : Transcript) (prog : Program),
      AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash) (interact k b fuel t prog)
  | 0, _, _ => trivial
  | n + 1, t, .finish x => by
      simp only [interact]
      exact auditRowPred_bind (auditRowPred_of_ordOnly (ordOnly_verify x.message x.signature x.context k.publicKey.bytes)) trivial
  | n + 1, t, .hash bs next => by
      simp only [interact]; split
      · trivial
      · exact ⟨fun h => by simp [ordinary] at h, interact_extraPriv_spec k evalHash hgood hle63 b n _ _⟩
  | n + 1, t, .sign req next => by
      simp only [interact]
      have hsign : ∀ (qopt : Option UInt64), AuditRowPred evalHash (fun _ => ExtraPrivSpec k evalHash)
          (Oracle.sign (query .signing) req.message req.context k qopt req.randomness) := by
        intro qopt; unfold Oracle.sign; split
        · exact trivial
        · cases qopt.bind (fun q => k.layout.select q.toNat) with
          | some loc =>
              cases boundMessage req.context k.publicKey.slRoot req.message with
              | error _ => trivial
              | ok f => exact sfSign_extraPriv_spec k evalHash hgood hle63 loc f
          | none =>
              cases boundMessage req.context k.publicKey.sfRoot req.message with
              | error _ => trivial
              | ok f =>
                  apply auditRowPred_bind (slSign_extraPriv_spec k evalHash hgood f req.randomness)
                  trivial
      rcases req.reserve with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
      · trivial
      · exact auditRowPred_bind (hsign _) (interact_extraPriv_spec k evalHash hgood hle63 b n _ _)
      · trivial
      · exact auditRowPred_bind (hsign _) (interact_extraPriv_spec k evalHash hgood hle63 b n _ _)

attribute [local irreducible] Oracle.tree Oracle.fxValue Oracle.slLeaf Oracle.slParent Oracle.forsParent Oracle.xmss Oracle.recoverForest Oracle.signLayers Oracle.forsOpen Oracle.slSign Oracle.sfSign Oracle.selection Oracle.hmac Oracle.tweak Oracle.chains Oracle.path Oracle.climb Oracle.forest WotsC.walk WotsC.endpoints in
theorem game_extraPriv_spec {l : Layout} (hdepth : l.depth = 8) {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    (hgood : goodSeedConst pk.seed) :
    letI : HashSemantics := world last
    ∀ row ∈ tr, ordinary row.phase = false → ExtraPrivSpec (keyFromTape l e) evalHash row.input := by
  have hpk0 := sampled_game_public_key run
  letI : HashSemantics := world last
  have hpk : pk = (keyFromTape l e).publicKey := hpk0
  have hgoodK : goodSeedConst (keyFromTape l e).publicKey.seed := hpk ▸ hgood
  have haudit := audit_of_sample run evalHash (fun row hrow => by
    change (last.answers.lookup row.input).getD _ = row.output
    rw [(sample_lookup run).1 row hrow]; rfl)
  have hgame : AuditRowPred evalHash (fun _ => ExtraPrivSpec (keyFromTape l e) evalHash) (game l b A e r) := by
    unfold game
    have hlay : (keyFromTape l e).layout = l := by unfold keyFromTape Shrincs.generateKey; rfl
    apply auditRowPred_bind
    · have hseed : (keyFromTape l e).publicKey.seed = ⟨beBytes 16 e.val, beBytes_length 16 e.val⟩ := by
        unfold keyFromTape Shrincs.generateKey; rfl
      have hsk : (keyFromTape l e).skSeed = ⟨beBytes 16 (e.val / 2 ^ 256), beBytes_length 16 _⟩ := by
        unfold keyFromTape Shrincs.generateKey; rfl
      unfold Oracle.generateKey
      apply auditRowPred_bind
      · have hsl := auditRowPred_tree_local (slLeaf_extraPriv_spec (keyFromTape l e) evalHash .keygen ⟨4, 0⟩)
            (slParent_extraPriv_spec (keyFromTape l e) evalHash .keygen ⟨4, 0⟩) Params.xmssHeight 0
        rwa [hseed, hsk] at hsl
      · apply auditRowPred_bind
        · have hfxIndep : ∀ (k1 k2 : StatefulSecretKey), k1.skSeed = k2.skSeed → k1.layout = k2.layout →
              k1.publicKey.seed = k2.publicKey.seed → ∀ m loc,
              Oracle.fxValue (query .keygen) k1 loc m = Oracle.fxValue (query .keygen) k2 loc m := by
            intro k1 k2 h1 h2 h3 m; induction m with
            | zero =>
                intro loc; simp only [Oracle.fxValue, Oracle.sfLeaf, Oracle.sfSecret, Oracle.sfStep, chainHash, h1, h2, h3]
            | succ m' ih =>
                intro loc; simp only [Oracle.fxValue, h2]; split
                · simp only [Oracle.sfLeaf, Oracle.sfSecret, Oracle.sfStep, chainHash, h1, h2, h3]
                · simp only [parentHash, h3, ih]
          rw [hfxIndep _ (keyFromTape l e) hsk.symm hlay.symm hseed.symm l.depth Fxmss.root]
          exact fxValue_extraPriv_spec (keyFromTape l e) evalHash (by rw [hlay]; omega) .keygen l.depth Fxmss.root
            (by rw [hlay]; simp [Fxmss.root]) (by simp [Fxmss.root])
        · trivial
    · have hkeyEq : (Oracle.generateKey (query .keygen)
          ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) (e.val / 2 ^ 256))
          ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) (e.val / 2 ^ 128))
          ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) e.val) l).read evalHash = keyFromTape l e := by
        unfold keyFromTape; rw [read_generateKey, Oracle.generateKey_sha256]
      rw [hkeyEq]
      apply auditRowPred_bind
      · exact interact_extraPriv_spec (keyFromTape l e) evalHash hgoodK (by rw [hlay]; omega) b
          (b.stateful + b.stateless + b.hash + 1) {} (A r (keyFromTape l e).publicKey.bytes)
      · exact auditRowPred_of_ordOnly (ordOnly_finish _ _)
  intro row hrow hpriv
  have haudit2 : tr = ((game l b A e r).audit evalHash).2 := congrArg Prod.snd haudit.symm
  rw [haudit2] at hrow
  exact auditRowPred_mem hgame row hrow hpriv

/-! ### 2. HMAC injectivity, `publicGrind` exclusion, and `HonestEdge` eliminators -/

theorem hmac_eq_imp_msg_eq
    {p : Query α} {ds : List Digest} {v : α} {tr : Trace} {last : Table}
    (htd : tapeTruncDistinct ds = true)
    (hnz : (⟨List.replicate 16 0, by decide⟩ : Node) ∉ ds.map truncate16)
    (run : p.sample ⟨[], ds⟩ = some (v, tr, last))
    (key : Node) (padByte : UInt8) (msg1 msg2 : Bytes)
    (hinMem : ∃ row ∈ tr, row.input = ((key.val ++ List.replicate 48 padByte).map (· ^^^ 0x36)) ++ msg1)
    (houtMem : ∃ row ∈ tr, row.input =
      ((key.val ++ List.replicate 48 padByte).map (· ^^^ 0x5c)) ++
        ((world last).digest (((key.val ++ List.replicate 48 padByte).map (· ^^^ 0x36)) ++ msg1)).val)
    (heq : (Oracle.hmac (query .signing) (key.val ++ List.replicate 48 padByte) msg2).read (world last).digest =
           (Oracle.hmac (query .signing) (key.val ++ List.replicate 48 padByte) msg1).read (world last).digest) :
    msg2 = msg1 := by
  let evalH := (world last).digest
  obtain ⟨outRow, houtRow, houtIn⟩ := houtMem
  obtain ⟨inRow, hinRow, hinIn⟩ := hinMem
  have houtDs : outRow.output ∈ ds := sample_outputs_mem_ds run outRow houtRow
  have hinDs : inRow.output ∈ ds := sample_outputs_mem_ds run inRow hinRow
  have houtOut : evalH outRow.input = outRow.output := by
    change (last.answers.lookup outRow.input).getD _ = outRow.output
    rw [(sample_lookup run).1 outRow houtRow]; rfl
  have hinOut : evalH inRow.input = inRow.output := by
    change (last.answers.lookup inRow.input).getD _ = inRow.output
    rw [(sample_lookup run).1 inRow hinRow]; rfl
  have houterEq : ((key.val ++ List.replicate 48 padByte).map (· ^^^ 0x5c)) ++
        (evalH (((key.val ++ List.replicate 48 padByte).map (· ^^^ 0x36)) ++ msg2)).val = outRow.input := by
    apply trunc_world_eq_imp_input_eq htd hnz run houtRow houtDs
    have h1 : (Oracle.hmac (query .signing) (key.val ++ List.replicate 48 padByte) msg1).read evalH =
        truncate16 outRow.output := by
      simp only [Oracle.hmac, Shared.read_bind, Shared.read_map, Shared.read_query]
      rw [← houtIn, houtOut]
    have h2 : (Oracle.hmac (query .signing) (key.val ++ List.replicate 48 padByte) msg2).read evalH =
        truncate16 (evalH (((key.val ++ List.replicate 48 padByte).map (· ^^^ 0x5c)) ++
          (evalH (((key.val ++ List.replicate 48 padByte).map (· ^^^ 0x36)) ++ msg2)).val)) := by
      simp only [Oracle.hmac, Shared.read_bind, Shared.read_map, Shared.read_query]
    rw [← h2, ← h1]; exact heq
  rw [houtIn] at houterEq
  have hinnerVal : (evalH (((key.val ++ List.replicate 48 padByte).map (· ^^^ 0x36)) ++ msg2)).val =
      (evalH (((key.val ++ List.replicate 48 padByte).map (· ^^^ 0x36)) ++ msg1)).val :=
    List.append_cancel_left houterEq
  have hinnerEq : ((key.val ++ List.replicate 48 padByte).map (· ^^^ 0x36)) ++ msg2 = inRow.input := by
    apply trunc_world_eq_imp_input_eq htd hnz run hinRow hinDs
    apply Subtype.ext
    change ((evalH (((key.val ++ List.replicate 48 padByte).map (· ^^^ 0x36)) ++ msg2)).val).take 16 =
      inRow.output.val.take 16
    rw [hinnerVal, ← hinIn, hinOut]
  rw [hinIn] at hinnerEq
  exact List.append_cancel_left hinnerEq

private theorem grind_inputs_contains_le_local [HashSemantics]
    (role : Phase) (seed : Node) (p : Position) (m : Digest) :
    ∀ (start fuel : Nat) (c : UInt16) (ds : List Nat),
      (Oracle.grind (fun j => wotsDigits <$> grindHash (query role) seed p m j) start fuel).read evalHash = some (c, ds) →
      start + fuel ≤ 65536 →
      ∀ j, start ≤ j → j ≤ c.toNat →
        grindInput seed p m j.toUInt16 ∈
          inputs evalHash (Oracle.grind (fun j => wotsDigits <$> grindHash (query role) seed p m j) start fuel)
  | _, 0, _, _, h, _, _, _, _ => by simp [Oracle.grind, Shared.read_pure] at h
  | start, fuel + 1, c, ds, h, hle, j, hj1, hj2 => by
      simp only [Oracle.grind, inputs_bind, Shared.read_bind] at h ⊢
      cases hstep : (wotsDigits <$> grindHash (query role) seed p m start.toUInt16).read evalHash with
      | some ds' =>
          rw [hstep] at h
          simp only [Shared.read_pure, Option.some.injEq, Prod.mk.injEq] at h
          have hc : start.toUInt16 = c := h.1
          have hst : start = c.toNat := by
            rw [← hc]; simp only [UInt16.toNat_ofNat']; exact (Nat.mod_eq_of_lt (by omega)).symm
          have hjEq : j = start := by omega
          subst hjEq
          apply List.mem_append_left
          simp [grindHash, Functor.map, inputs, Query.bind, Query.audit, query]
      | none =>
          rw [hstep] at h
          by_cases hjEq : j = start
          · subst hjEq
            apply List.mem_append_left
            simp [grindHash, Functor.map, inputs, Query.bind, Query.audit, query]
          · apply List.mem_append_right
            exact grind_inputs_contains_le_local role seed p m (start + 1) fuel c ds h (by omega) j (by omega) hj2

theorem joint_stop_not_released_earlier_grind
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    {stopPast : Trace} {role : Phase} {a : Bytes}
    (stopDisj :
      letI : HashSemantics := world last
      jointStopped (released pk (bitcoinSchedule l b A e r)) (game l b A e r) ⟨[], ds⟩ [] =
        .hiddenHit stopPast role a ∨
      jointStopped (released pk (bitcoinSchedule l b A e r)) (game l b A e r) ⟨[], ds⟩ [] =
        .prequeryReuse stopPast role a)
    {pubBefore : Trace} {pubEntry : Entry} {pubAfter : Trace}
    (hpubSplit : tr = pubBefore ++ [pubEntry] ++ pubAfter)
    (_hpubOrd : ordinary pubEntry.phase = true)
    (hpubInput : pubEntry.input = a)
    (hpubFresh : ∀ row ∈ pubBefore, ordinary row.phase = true → row.input ≠ a)
    (ev : Nat × Reply)
    (hevMem : letI : HashSemantics := world last; ev ∈ bitcoinSchedule l b A e r)
    (hevClk : ev.1 ≤ pubBefore.length) (z : Triple) (hsigned : signed ev = some z) :
    letI : HashSemantics := world last
    publicGrind pk z a = false := by
  have hpkEq0 := sampled_game_public_key run
  letI : HashSemantics := world last
  have hpkEq : pk = (keyFromTape l e).publicKey := hpkEq0
  cases hpg : publicGrind pk z a with
  | false => rfl
  | true =>
      exfalso
      rcases stopDisj with hit | reuse
      · have hno := joint_hidden_no_prior_public (released pk (bitcoinSchedule l b A e r)) hit
        obtain ⟨before, row, after, split, pastEq, rRole, rIn⟩ :=
          joint_stop_sample_row (released pk (bitcoinSchedule l b A e r)) run (Or.inl hit)
        have hlenLe : pubBefore.length ≤ before.length := by
          exact Classical.byContradiction fun hlt => by
            have hlt' : before.length < pubBefore.length := Nat.lt_of_not_le hlt
            have hget : tr[before.length]'(by rw [split]; simp) = row := by simp [split]
            have hget2 : tr[before.length]'(by rw [hpubSplit]; simp; omega) = pubBefore[before.length]'hlt' := by
              simp [hpubSplit, List.getElem_append_left, hlt']
            have hmem : row ∈ pubBefore := by rw [← hget, hget2]; exact List.getElem_mem _
            exact hpubFresh row hmem (by rw [rRole]; exact hno.1) rIn
        have hlenEq : stopPast.length = before.length := by rw [pastEq]; simp
        have hrel : released pk (bitcoinSchedule l b A e r) stopPast a = true :=
          (released_iff pk (bitcoinSchedule l b A e r) stopPast a).mpr
            ⟨ev, hevMem, by omega, z, hsigned, Or.inr hpg⟩
        rw [hrel] at hno
        exact Bool.false_ne_true hno.2.2.symm
      · obtain ⟨keyTrace, segment, restTrace, genAudit, source, hprefKg, hclk, htrEq⟩ :=
          sampled_scheduled_signed_segment_clock run hevMem hsigned
        obtain ⟨counter, rand, hsignOk, hseg2⟩ := source
        unfold publicGrind at hpg
        dsimp only [Id.run] at hpg
        cases hdec : decodeSignature z.signature with
        | none => simp [hdec] at hpg
        | some sig =>
            cases sig with
            | stateless _ => simp [hdec] at hpg
            | stateful s =>
                simp only [hdec] at hpg
                cases hbm : boundMessage z.context pk.slRoot z.message with
                | error _ => simp [hbm] at hpg
                | ok framed =>
                    simp only [hbm] at hpg
                    obtain ⟨j, hjmem, haEq⟩ := List.any_eq_true.mp hpg
                    have hjlt : j < s.counter.toNat := List.mem_range.mp hjmem
                    have haEq : a = grindInput pk.seed s.position (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position framed) j.toUInt16 :=
                      beq_iff_eq.mp haEq
                    rcases signer_result_shape (keyFromTape l e) z counter rand hsignOk with
                      ⟨q, hfilt, hsf⟩ | ⟨framed', hfilt, hframe', hsig'⟩
                    · obtain ⟨loc, s', hsel, hparse, hdec', hpos⟩ :=
                        signStateful_parsed_position (keyFromTape l e) z.message z.context z.signature q hsf
                      rw [hdec] at hdec'
                      cases Signature.stateful.inj (Option.some.inj hdec')
                      have hbmK : boundMessage z.context (keyFromTape l e).publicKey.slRoot z.message = .ok framed :=
                        hpkEq ▸ hbm
                      have hsignAt : signAt (keyFromTape l e) loc framed = .ok z.signature := by
                        unfold signStateful at hsf; rw [hbmK, hsel] at hsf
                        simpa [bind, Except.bind] using hsf
                      unfold signAt at hsignAt
                      dsimp only at hsignAt
                      let k := keyFromTape l e
                      let p := loc.position
                      let r₀ := k.randomizer p framed
                      let m₀ := Id.run (messageHash evalHash r₀ k.publicKey.seed k.publicKey.sfRoot p framed)
                      cases hg : WotsC.grind (WotsC.digitsAt k.publicKey.seed p m₀) 0 65536 with
                      | none =>
                          simp only [k, p, r₀, m₀, Id.run] at hg
                          rw [hg] at hsignAt; simp [throw] at hsignAt
                      | some pair =>
                          obtain ⟨c, ds'⟩ := pair
                          obtain ⟨path, ho⟩ := Fxmss.selected_opening_exists k.layout (WotsC.publicLeaf k) k.publicKey.seed hsel
                          have hsignEq : (StatefulSignature.mk p r₀ c (WotsC.chains k p 0 ds') path).bytes = z.signature := by
                            simp only [k, p, r₀, m₀, Id.run] at hsignAt hg ⊢
                            rw [hg, ho] at hsignAt; simpa [pure, Except.pure, Except.ok.injEq] using hsignAt
                          have hvalid := WotsC.grind_sound hg
                          have hparseSt : parseStateful (StatefulSignature.mk p r₀ c (WotsC.chains k p 0 ds') path).bytes =
                              some (StatefulSignature.mk p r₀ c (WotsC.chains k p 0 ds') path) := by
                            have bounds := k.layout.select_bounds hsel
                            have posRound := k.layout.selected_location hsel
                            have indexRound := congrArg Location.index posRound
                            have hopen := Fxmss.opening_correct _ _ _ _ _ _ _ ho
                            apply parse_written
                            · exact posRound ▸ bounds.1
                            · change p.index.toNat < 2 ^ p.location.depth
                              rw [posRound]; change p.index.toNat < 2 ^ loc.depth
                              change p.index.toNat = loc.index at indexRound
                              rw [indexRound]; exact bounds.2.2.1
                            · have hcl : ∀ (c' : Nat) (ds'' : List Nat), (WotsC.chains k p c' ds'').length = ds''.length := by
                                intro c' ds''; induction ds'' generalizing c' <;> simp [WotsC.chains, *]
                              change (WotsC.chains k p 0 ds').length = Params.chainCount
                              rw [hcl, (WotsC.digit_facts hvalid).1]; rfl
                            · change path.length = p.location.depth
                              rw [posRound]; have hdep : loc.depth = 0 + path.length := hopen.1; omega
                          rw [← hsignEq, hparseSt] at hparse
                          cases Option.some.inj hparse
                          have hsfMem : a ∈ inputs evalHash (Oracle.sfSign (query .signing) k loc framed) := by
                            unfold Oracle.sfSign
                            rw [inputs_bind]; apply List.mem_append_right
                            have hrEq : (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
                                (k.publicKey.seed.val ++ p.bytes ++ framed)).read evalHash = r₀ := by
                              simp [r₀, StatefulSecretKey.randomizer, Oracle.hmac, Shared.read_bind, Shared.read_map, Shared.read_query]
                            rw [hrEq, inputs_bind]; apply List.mem_append_right
                            have hmEq : (messageHash (query .signing) r₀ k.publicKey.seed k.publicKey.sfRoot p framed).read evalHash = m₀ := rfl
                            rw [hmEq, inputs_bind]; apply List.mem_append_left
                            have hgrRead : (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) k.publicKey.seed p m₀ j) 0 65536).read evalHash = some (c, ds') := by
                              rw [oracle_grind_read_eq]; exact hg
                            have hmem := grind_inputs_contains_le_local .signing k.publicKey.seed p m₀ 0 65536 c ds' hgrRead (by omega) j (Nat.zero_le _) (Nat.le_of_lt hjlt)
                            simpa only [haEq, hpkEq, m₀, Id.run] using hmem
                          have hsignIn : a ∈ inputs evalHash (Oracle.sign (query .signing) z.message z.context k counter rand) := by
                            cases counter with
                            | none => simp [Option.filter] at hfilt
                            | some q' =>
                                simp only [Option.filter] at hfilt
                                split at hfilt
                                · cases Option.some.inj hfilt
                                  have hshort : ¬ 255 < z.context.length := by
                                    unfold boundMessage at hbmK; split at hbmK <;> simp_all
                                  unfold Oracle.sign
                                  simp only [k, hshort, ↓reduceIte, Option.bind_some, hsel, hbmK]
                                  exact hsfMem
                                · simp at hfilt
                          have hinSign : inputs evalHash (Oracle.sign (query .signing) z.message z.context k counter rand) =
                              segment.2.map Entry.input := by
                            unfold inputs; rw [hseg2]
                          rw [hinSign] at hsignIn
                          obtain ⟨row, hrowSeg, rfl⟩ := List.mem_map.mp hsignIn
                          have hrowPub : row ∈ pubBefore := by
                            have htake : tr.take (segment.1.length + segment.2.length) = segment.1 ++ segment.2 := by
                              rw [htrEq, List.take_left' (by simp [List.length_append])]
                            have hmemTake : row ∈ tr.take (segment.1.length + segment.2.length) := by
                              rw [htake]; exact List.mem_append_right _ hrowSeg
                            have htakePub : tr.take (segment.1.length + segment.2.length) =
                                pubBefore.take (segment.1.length + segment.2.length) := by
                              rw [hpubSplit, List.append_assoc, List.take_append_of_le_length (by omega)]
                            rw [htakePub] at hmemTake
                            exact List.mem_of_mem_take hmemTake
                          have hrowPriv : ordinary row.phase = false := by
                            have hpriv := privOnly_sign z.message z.context k counter rand
                            have : ∀ (q : Query (Except Error Bytes)), PrivOnly q →
                                ∀ row ∈ (q.audit evalHash).2, ordinary row.phase = false := by
                              intro q; induction q with
                              | done _ => intro _ _ h; cases h
                              | ask ph inp next ih =>
                                  intro hp rw' hrw
                                  cases hp with
                                  | ask h1 h2 =>
                                      simp only [Query.audit, List.mem_cons] at hrw
                                      rcases hrw with rfl | hmem
                                      · exact h1
                                      · exact ih _ (h2 _) rw' hmem
                            exact this _ hpriv row (by rw [← hseg2]; exact hrowSeg)
                          obtain ⟨_, ⟨e0, he0, he0OrdT, he0InEq⟩, honlyOrd⟩ :=
                            joint_prequery_prior_public (released pk (bitcoinSchedule l b A e r)) reuse
                          obtain ⟨before, _, _, split, pastEq, _, _⟩ :=
                            joint_stop_sample_row (released pk (bitcoinSchedule l b A e r)) run (Or.inr reuse)
                          have hleLen : pubBefore.length ≤ before.length := by
                            exact Classical.byContradiction fun hlt => by
                              have hlt' : before.length < pubBefore.length := Nat.lt_of_not_le hlt
                              have he0Bef : e0 ∈ before := by
                                rw [← List.reverse_reverse before]; exact List.mem_reverse.mpr (by simpa [pastEq] using he0)
                              obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp he0Bef
                              have hget1 : tr[i]'(by rw [split]; simp; omega) = e0 := by
                                simp [split, List.getElem_append_left, hi, hei]
                              have hget2 : tr[i]'(by rw [split]; simp; omega) = pubBefore[i]'(by omega) := by
                                simp [hpubSplit, List.getElem_append_left, show i < pubBefore.length by omega]
                              exact hpubFresh e0 (by rw [← hget1, hget2]; exact List.getElem_mem _) he0OrdT he0InEq
                          have hmemStop : row ∈ stopPast := by
                            obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hrowPub
                            have hget1 : tr[i]'(by rw [hpubSplit]; simp; omega) = row := by
                              simp [hpubSplit, List.getElem_append_left, hi, hri]
                            have hget2 : tr[i]'(by rw [hpubSplit]; simp; omega) = before[i]'(by omega) := by
                              simp [split, List.getElem_append_left, show i < before.length by omega]
                            have hmemBef : row ∈ before := by rw [← hget1, hget2]; exact List.getElem_mem _
                            rw [pastEq]; simp [hmemBef]
                          have hordT := honlyOrd row hmemStop rfl
                          rw [hrowPriv] at hordT; cases hordT
                    · have hdecSl : decodeSignature z.signature = some (.stateless (Stateless.sign (keyFromTape l e) framed' rand)) := by
                        rw [hsig']; exact decode_encode (.stateless _) trivial
                      rw [hdec] at hdecSl; cases hdecSl

theorem hmac_outer_byte16 (prf : Node) (padByte : UInt8) (inner : Digest) :
    (((prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x5c)) ++ inner.val)[16]? = some (padByte ^^^ 0x5c) := by
  rw [List.map_append, List.append_assoc, List.getElem?_append_right (by simp [prf.property])]
  simp [prf.property]

private theorem honestEdge_of_hmac255 {seed prf : Node} {inner : Digest} {v : Node} {child : Bytes}
    (hedge : HonestEdge seed (((prf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner.val) v child) :
    (∃ (sfRoot : Node) (p : Position) (bound : Bytes), child = v.val ++ seed.val ++ sfRoot.val ++ p.bytes ++ bound) ∨
    (∃ (inner' : Digest) (p : Position), child = v.val ++ seed.val ++ inner'.val ++ p.bytes) := by
  have hlen96 : (((prf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner.val).length = 96 := by
    simp [prf.property, inner.property]
  have hne0 : (255 : UInt8) ^^^ 0x5c ≠ 0 := by decide
  cases hedge with
  | grind pos msg j hpar _ _ =>
      rcases hpar with ⟨r', in', eq⟩
      have := congrArg List.length eq
      rw [hlen96] at this
      simp [r'.property, seed.property, in'.property, Position.bytes, LeanSVM.Sha256.u64ToBeBytes] at this
  | slSelOuter r' in' hpar _ _ =>
      rcases hpar with ⟨prf', in0', eq⟩
      have h16 := congrArg (fun xs => xs[16]?) eq
      rw [hmac_outer_byte16, hmac_outer_byte16] at h16
      exact absurd h16 (by decide)
  | forsRoots _ _ _ hpar _ =>
      rcases hpar with ⟨_, _, _, eq⟩
      exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | sfChain _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, _, _, eq⟩ | ⟨_, _, eq⟩ <;>
        exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | slChain _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;>
        exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | sfLeaf _ _ _ hpar _ =>
      rcases hpar with ⟨_, eq⟩
      exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | slWotsPk _ _ _ _ hpar _ =>
      rcases hpar with ⟨_, eq⟩
      exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | sfParent _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;>
        exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | slParent _ _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, _, eq⟩ | ⟨_, _, _, eq⟩ <;>
        exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | sfMsg1 r' sfRoot p bound _ hnode hchild =>
      subst hnode; exact Or.inl ⟨sfRoot, p, bound, hchild⟩
  | sfMsg2 r' inner' p _ hnode hchild =>
      subst hnode; exact Or.inr ⟨inner', p, hchild⟩
  | forsLeaf _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, eq⟩
      exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | forsParent _ _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ <;>
        exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | slSelInner _ _ _ hpar _ _ =>
      rcases hpar with ⟨prf', in0', eq⟩
      have h16 := congrArg (fun xs => xs[16]?) eq
      rw [hmac_outer_byte16, hmac_outer_byte16] at h16
      exact absurd h16 (by decide)

theorem honestEdge_of_hmac0 {seed prf : Node} {inner : Digest} {v : Node} {child : Bytes}
    (hedge : HonestEdge seed (((prf.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++ inner.val) v child) :
    (∃ (slRoot : Node) (framed : Bytes), child = v.val ++ seed.val ++ slRoot.val ++ framed) ∨
    (∃ (inner' : Digest), child = v.val ++ seed.val ++ inner'.val ++ [0, 0, 0, 0]) := by
  have hlen96 : (((prf.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++ inner.val).length = 96 := by
    simp [prf.property, inner.property]
  have hne0 : (0 : UInt8) ^^^ 0x5c ≠ 0 := by decide
  cases hedge with
  | grind pos msg j hpar _ _ =>
      rcases hpar with ⟨r', in', eq⟩
      have := congrArg List.length eq
      rw [hlen96] at this
      simp [r'.property, seed.property, in'.property, Position.bytes, LeanSVM.Sha256.u64ToBeBytes] at this
  | slSelOuter r' in' _ hnode hchild =>
      subst hnode; exact Or.inr ⟨in', hchild⟩
  | forsRoots _ _ _ hpar _ =>
      rcases hpar with ⟨_, _, _, eq⟩
      exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | sfChain _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, _, _, eq⟩ | ⟨_, _, eq⟩ <;>
        exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | slChain _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;>
        exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | sfLeaf _ _ _ hpar _ =>
      rcases hpar with ⟨_, eq⟩
      exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | slWotsPk _ _ _ _ hpar _ =>
      rcases hpar with ⟨_, eq⟩
      exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | sfParent _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;>
        exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | slParent _ _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, _, eq⟩ | ⟨_, _, _, eq⟩ <;>
        exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | sfMsg1 _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨prf', in0', eq⟩
      have h16 := congrArg (fun xs => xs[16]?) eq
      rw [hmac_outer_byte16, hmac_outer_byte16] at h16
      exact absurd h16 (by decide)
  | sfMsg2 _ _ _ hpar _ _ =>
      rcases hpar with ⟨prf', in0', eq⟩
      have h16 := congrArg (fun xs => xs[16]?) eq
      rw [hmac_outer_byte16, hmac_outer_byte16] at h16
      exact absurd h16 (by decide)
  | forsLeaf _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, eq⟩
      exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | forsParent _ _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ <;>
        exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 inner.val _ (by simpa [List.append_assoc] using eq))
  | slSelInner r' slRoot framed _ hnode hchild =>
      subst hnode; exact Or.inl ⟨slRoot, framed, hchild⟩

theorem honestEdge_of_rSeed {seed r : Node} {tail : Bytes} {v : Node} {child : Bytes}
    (hgood : goodSeedConst seed)
    (hedge : HonestEdge seed (r.val ++ seed.val ++ tail) v child) :
    ∃ (pos : Position) (msg : Digest) (j : UInt16),
      tail.length = 41 ∧ (∃ inner : Digest, tail = inner.val ++ pos.bytes) ∧
      v = truncate16 msg ∧ child = grindInput seed pos msg j := by
  cases hedge with
  | grind pos msg j hpar hnode hchild =>
      rcases hpar with ⟨r', inner', eq⟩
      obtain ⟨_, htail⟩ := rSeed_split_tail (by simpa [List.append_assoc] using eq)
      have hlen : tail.length = 41 := by
        rw [htail]; simp [inner'.property, Position.bytes, LeanSVM.Sha256.u64ToBeBytes]
      exact ⟨pos, msg, j, hlen, ⟨inner', htail⟩, hnode, hchild⟩
  | slSelOuter _ _ hpar _ _ =>
      rcases hpar with ⟨prf', in0', eq⟩
      exact False.elim (ne_hmac_of_rSeed (Or.inl rfl) (Or.inr rfl) hgood in0'.val tail (by simpa [List.append_assoc] using eq.symm))
  | sfMsg1 _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨prf', in0', eq⟩
      exact False.elim (ne_hmac_of_rSeed (Or.inr rfl) (Or.inr rfl) hgood in0'.val tail (by simpa [List.append_assoc] using eq.symm))
  | sfMsg2 _ _ _ hpar _ _ =>
      rcases hpar with ⟨prf', in0', eq⟩
      exact False.elim (ne_hmac_of_rSeed (Or.inr rfl) (Or.inr rfl) hgood in0'.val tail (by simpa [List.append_assoc] using eq.symm))
  | slSelInner _ _ _ hpar _ _ =>
      rcases hpar with ⟨prf', in0', eq⟩
      exact False.elim (ne_hmac_of_rSeed (Or.inl rfl) (Or.inr rfl) hgood in0'.val tail (by simpa [List.append_assoc] using eq.symm))
  | forsRoots _ _ _ hpar _ =>
      rcases hpar with ⟨_, _, _, eq⟩
      exact False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq))
  | sfChain _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, _, _, eq⟩ | ⟨_, _, eq⟩ <;>
        exact False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq))
  | slChain _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;>
        exact False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq))
  | sfLeaf _ _ _ hpar _ =>
      rcases hpar with ⟨_, eq⟩
      exact False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq))
  | slWotsPk _ _ _ _ hpar _ =>
      rcases hpar with ⟨_, eq⟩
      exact False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq))
  | sfParent _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;>
        exact False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq))
  | slParent _ _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, _, eq⟩ | ⟨_, _, _, eq⟩ <;>
        exact False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq))
  | forsLeaf _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, eq⟩
      exact False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq))
  | forsParent _ _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ <;>
        exact False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq))

private theorem honestEdge_of_sfAddr {seed : Node} {p : Position} {role : StatefulRole} {pl : Bytes}
    {v : Node} {child : Bytes} (hgood : goodSeedConst seed)
    (hedge : HonestEdge seed (paddedSeed seed ++ addressBytes p role ++ pl) v child) :
    (∃ (shape depth : UInt8) (c : Nat), role = .prf shape depth c.toUInt32 ∧
      child = paddedSeed seed ++ addressBytes p (.chain c.toUInt32 0) ++ v.val) ∨
    (∃ (c j : Nat), 0 < j ∧ role = .chain c.toUInt32 (j - 1).toUInt32 ∧
      child = paddedSeed seed ++ addressBytes p (.chain c.toUInt32 j.toUInt32) ++ v.val) ∨
    (role = .chain 0 14 ∧ ∃ tips : List Node, tips.length = 32 ∧
      child = paddedSeed seed ++ addressBytes p .wotsPk ++ tips.flatMap Subtype.val) ∨
    ((role = .wotsPk ∨ role = .tree) ∧ ∃ (par : Location) (r : Node),
      (Fxmss.child par 0).position = p ∧
      child = paddedSeed seed ++ addressBytes par.position .tree ++ (v.val ++ r.val)) := by
  have hneSl : ∀ (p2 : Position) (r2 : StatelessRole) (pl2 : Bytes),
      paddedSeed seed ++ addressBytes p role ++ pl ≠ paddedSeed seed ++ statelessAddressBytes p2 r2 ++ pl2 := by
    intro p2 r2 pl2 eq
    apply addr_tag_ne_of_padded rfl rfl _ eq
    cases role <;> cases r2 <;> simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]
  have hneHmac : ∀ (prf : Node) (padByte : UInt8) (in0 : Digest), padByte = 0 ∨ padByte = 255 →
      paddedSeed seed ++ addressBytes p role ++ pl ≠ ((prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x5c)) ++ in0.val := by
    intro prf padByte in0 hpad eq
    have hne0 : padByte ^^^ 0x5c ≠ 0 := by rcases hpad with rfl | rfl <;> decide
    exact ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 in0.val _ (by simpa [List.append_assoc] using eq.symm)
  cases hedge with
  | grind _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, eq⟩
      exact False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq.symm))
  | slSelOuter _ _ hpar _ _ =>
      rcases hpar with ⟨prf, in0, eq⟩; exact False.elim (hneHmac prf 0 in0 (Or.inl rfl) eq)
  | sfMsg1 _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨prf, in0, eq⟩; exact False.elim (hneHmac prf 255 in0 (Or.inr rfl) eq)
  | sfMsg2 _ _ _ hpar _ _ =>
      rcases hpar with ⟨prf, in0, eq⟩; exact False.elim (hneHmac prf 255 in0 (Or.inr rfl) eq)
  | slSelInner _ _ _ hpar _ _ =>
      rcases hpar with ⟨prf, in0, eq⟩; exact False.elim (hneHmac prf 0 in0 (Or.inl rfl) eq)
  | forsRoots _ _ _ hpar _ =>
      rcases hpar with ⟨_, _, _, eq⟩; exact False.elim (hneSl _ _ _ eq)
  | slChain _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;> exact False.elim (hneSl _ _ _ eq)
  | slWotsPk _ _ _ _ hpar _ =>
      rcases hpar with ⟨_, eq⟩; exact False.elim (hneSl _ _ _ eq)
  | slParent _ _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, _, eq⟩ | ⟨_, _, _, eq⟩ <;> exact False.elim (hneSl _ _ _ eq)
  | forsLeaf _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, eq⟩; exact False.elim (hneSl _ _ _ eq)
  | forsParent _ _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ <;> exact False.elim (hneSl _ _ _ eq)
  | sfChain p' c j v' hpar hnode hchild =>
      subst hnode
      rcases hpar with ⟨rfl, sh, dp, _, eq⟩ | ⟨hj, _, eq⟩
      · obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
        obtain ⟨rfl, rfl⟩ := statefulAddress_injective ha
        exact Or.inl ⟨sh, dp, c, rfl, hchild⟩
      · obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
        obtain ⟨rfl, rfl⟩ := statefulAddress_injective ha
        exact Or.inr (Or.inl ⟨c, j, hj, rfl, hchild⟩)
  | sfLeaf p' tips hlen hpar hchild =>
      rcases hpar with ⟨_, eq⟩
      obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
      obtain ⟨rfl, rfl⟩ := statefulAddress_injective ha
      exact Or.inr (Or.inr (Or.inl ⟨rfl, tips, hlen, hchild⟩))
  | sfParent par l r hpar hnode hchild =>
      subst hnode
      rcases hpar with ⟨_, _, eq⟩ | ⟨_, _, eq⟩
      · obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
        obtain ⟨hpos, rfl⟩ := statefulAddress_injective ha
        exact Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, par, r, hpos.symm, hchild⟩))
      · obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
        obtain ⟨hpos, rfl⟩ := statefulAddress_injective ha
        exact Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, par, r, hpos.symm, hchild⟩))

theorem honestEdge_of_slAddr {seed : Node} {p : Position} {role : StatelessRole} {pl : Bytes}
    {v : Node} {child : Bytes} (hgood : goodSeedConst seed)
    (hedge : HonestEdge seed (paddedSeed seed ++ statelessAddressBytes p role ++ pl) v child) :
    (∃ (kp c : Nat), role = .wotsPrf kp.toUInt32 c.toUInt32 ∧
      child = paddedSeed seed ++ statelessAddressBytes p (.chain kp.toUInt32 c.toUInt32 0) ++ v.val) ∨
    (∃ (kp c j : Nat), 0 < j ∧ role = .chain kp.toUInt32 c.toUInt32 (j - 1).toUInt32 ∧
      child = paddedSeed seed ++ statelessAddressBytes p (.chain kp.toUInt32 c.toUInt32 j.toUInt32) ++ v.val) ∨
    (∃ (kp : Nat) (tips : List Node), tips.length = 35 ∧ role = .chain kp.toUInt32 0 14 ∧
      child = paddedSeed seed ++ statelessAddressBytes p (.wotsPk kp.toUInt32) ++ tips.flatMap Subtype.val) ∨
    (∃ (j : Nat) (r : Node), role = .wotsPk (2 * j).toUInt32 ∧
      child = paddedSeed seed ++ statelessAddressBytes p (.xmss 1 j.toUInt32) ++ (v.val ++ r.val)) ∨
    (∃ (h j : Nat) (r : Node), 1 < h ∧ role = .xmss (h - 1).toUInt32 (2 * j).toUInt32 ∧
      child = paddedSeed seed ++ statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32) ++ (v.val ++ r.val)) ∨
    (∃ (kp i : Nat), role = .forsPrf kp.toUInt32 i.toUInt32 ∧
      child = paddedSeed seed ++ statelessAddressBytes p (.forsTree kp.toUInt32 0 i.toUInt32) ++ v.val) ∨
    (∃ (kp h i : Nat) (r : Node), 0 < h ∧ role = .forsTree kp.toUInt32 (h - 1).toUInt32 (2 * i).toUInt32 ∧
      child = paddedSeed seed ++ statelessAddressBytes p (.forsTree kp.toUInt32 h.toUInt32 i.toUInt32) ++ (v.val ++ r.val)) ∨
    (∃ (kp : UInt32) (i : Nat) (roots : List Node), role = .forsTree kp Params.forsHeight.toUInt32 i.toUInt32 ∧
      child = paddedSeed seed ++ statelessAddressBytes p (.forsRoots kp) ++ roots.flatMap Subtype.val) := by
  have hneSf : ∀ (p2 : Position) (r2 : StatefulRole) (pl2 : Bytes),
      paddedSeed seed ++ statelessAddressBytes p role ++ pl ≠ paddedSeed seed ++ addressBytes p2 r2 ++ pl2 := by
    intro p2 r2 pl2 eq
    apply addr_tag_ne_of_padded rfl rfl _ eq
    cases role <;> cases r2 <;> simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]
  have hneHmac : ∀ (prf : Node) (padByte : UInt8) (in0 : Digest), padByte = 0 ∨ padByte = 255 →
      paddedSeed seed ++ statelessAddressBytes p role ++ pl ≠ ((prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x5c)) ++ in0.val := by
    intro prf padByte in0 hpad eq
    have hne0 : padByte ^^^ 0x5c ≠ 0 := by rcases hpad with rfl | rfl <;> decide
    exact ne_hmacPad_of_paddedSeed (seed := seed) (prf := prf) hne0 in0.val _ (by simpa [List.append_assoc] using eq.symm)
  cases hedge with
  | grind _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, eq⟩
      exact False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq.symm))
  | slSelOuter _ _ hpar _ _ =>
      rcases hpar with ⟨prf, in0, eq⟩; exact False.elim (hneHmac prf 0 in0 (Or.inl rfl) eq)
  | sfMsg1 _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨prf, in0, eq⟩; exact False.elim (hneHmac prf 255 in0 (Or.inr rfl) eq)
  | sfMsg2 _ _ _ hpar _ _ =>
      rcases hpar with ⟨prf, in0, eq⟩; exact False.elim (hneHmac prf 255 in0 (Or.inr rfl) eq)
  | slSelInner _ _ _ hpar _ _ =>
      rcases hpar with ⟨prf, in0, eq⟩; exact False.elim (hneHmac prf 0 in0 (Or.inl rfl) eq)
  | sfChain _ _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, _, _, eq⟩ | ⟨_, _, eq⟩ <;> exact False.elim (hneSf _ _ _ eq)
  | sfLeaf _ _ _ hpar _ =>
      rcases hpar with ⟨_, eq⟩; exact False.elim (hneSf _ _ _ eq)
  | sfParent _ _ _ hpar _ _ =>
      rcases hpar with ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;> exact False.elim (hneSf _ _ _ eq)
  | slChain s c j v' hpar hnode hchild =>
      subst hnode
      rcases hpar with ⟨rfl, _, eq⟩ | ⟨hj, _, eq⟩
      · obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
        obtain ⟨rfl, rfl⟩ := statelessAddress_injective ha
        exact Or.inl ⟨s.keypair, c, rfl, hchild⟩
      · obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
        obtain ⟨rfl, rfl⟩ := statelessAddress_injective ha
        exact Or.inr (Or.inl ⟨s.keypair, c, j, hj, rfl, hchild⟩)
  | slWotsPk p' kp tips hlen hpar hchild =>
      rcases hpar with ⟨_, eq⟩
      obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
      obtain ⟨rfl, rfl⟩ := statelessAddress_injective ha
      exact Or.inr (Or.inr (Or.inl ⟨kp, tips, hlen, rfl, hchild⟩))
  | slParent p' h j l r hpar hnode hchild =>
      subst hnode
      rcases hpar with ⟨rfl, _, _, eq⟩ | ⟨hh, _, _, eq⟩
      · obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
        obtain ⟨rfl, rfl⟩ := statelessAddress_injective ha
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, r, rfl, hchild⟩)))
      · obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
        obtain ⟨rfl, rfl⟩ := statelessAddress_injective ha
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, j, r, hh, rfl, hchild⟩))))
  | forsLeaf s i v' hpar hnode hchild =>
      subst hnode
      rcases hpar with ⟨_, eq⟩
      obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
      obtain ⟨rfl, rfl⟩ := statelessAddress_injective ha
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s.keypair, i, rfl, hchild⟩)))))
  | forsParent s h i l r hpar hnode hchild =>
      subst hnode
      rcases hpar with ⟨rfl, _, eq⟩ | ⟨hh, _, _, eq⟩
      · obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
        obtain ⟨rfl, rfl⟩ := statelessAddress_injective ha
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s.keypair, 1, i, r, by omega, rfl, hchild⟩))))))
      · obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
        obtain ⟨rfl, rfl⟩ := statelessAddress_injective ha
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s.keypair, h, i, r, by omega, rfl, hchild⟩))))))
  | forsRoots p' kp roots hpar hchild =>
      rcases hpar with ⟨i, _, _, eq⟩
      obtain ⟨ha, _⟩ := addr_eq_extract rfl rfl eq
      obtain ⟨rfl, rfl⟩ := statelessAddress_injective ha
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨kp, i, roots, rfl, hchild⟩))))))

/-! ### 3. Stateful signature exclusion: `v ∉ sigNodes` and `firstRow.input ∉ inspect` -/

private theorem inputs_sfStep [HashSemantics] (role : Phase) (seed : Node) (p : Position) (c j : Nat) (v : Node) :
    inputs evalHash (Oracle.sfStep (query role) seed p c j v) =
      [paddedSeed seed ++ addressBytes p (.chain c.toUInt32 j.toUInt32) ++ v.val] := rfl

private theorem inputs_parentHash [HashSemantics] (role : Phase) (seed : Node) (p : Position) (l r : Node) :
    inputs evalHash (parentHash (query role) seed p l r) =
      [paddedSeed seed ++ addressBytes p .tree ++ (l.val ++ r.val)] := rfl

private theorem walk_step_mem_inputs [HashSemantics] (role : Phase) (seed : Node) (p : Position) (c : Nat) :
    ∀ (steps start : Nat) (v : Node) (k : Nat), k < steps →
      paddedSeed seed ++ addressBytes p (.chain c.toUInt32 (start + k).toUInt32) ++
        ((WotsC.walk (Oracle.sfStep (query role) seed p c) start v k).read evalHash).val ∈
        inputs evalHash (WotsC.walk (Oracle.sfStep (query role) seed p c) start v steps)
  | 0, _, _, _, hk => by omega
  | m + 1, start, v, 0, _ => by
      simp only [WotsC.walk, Shared.read_pure, Nat.add_zero, inputs_bind, inputs_sfStep]
      exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
  | m + 1, start, v, k + 1, hk => by
      simp only [WotsC.walk, Shared.read_bind, inputs_bind]
      apply List.mem_append_right
      have hadd : start + (k + 1) = (start + 1) + k := by omega
      rw [hadd]
      exact walk_step_mem_inputs role seed p c m (start + 1) _ k (by omega)

private theorem walk_inputs_char [HashSemantics] (role : Phase) (seed : Node) (p : Position) (c : Nat) :
    ∀ (steps start : Nat) (v : Node) (a : Bytes),
      a ∈ inputs evalHash (WotsC.walk (Oracle.sfStep (query role) seed p c) start v steps) →
      ∃ k < steps, a = paddedSeed seed ++ addressBytes p (.chain c.toUInt32 (start + k).toUInt32) ++
        ((WotsC.walk (Oracle.sfStep (query role) seed p c) start v k).read evalHash).val
  | 0, _, _, _, ha => by simp [WotsC.walk, inputs, Query.audit, pure] at ha
  | m + 1, start, v, a, ha => by
      simp only [WotsC.walk, inputs_bind, inputs_sfStep] at ha
      rcases List.mem_append.mp ha with hhead | htail
      · rw [List.mem_singleton] at hhead
        exact ⟨0, Nat.succ_pos m, by simpa [WotsC.walk, Shared.read_pure, Nat.add_zero] using hhead⟩
      · obtain ⟨k, hk, heq⟩ := walk_inputs_char role seed p c m (start + 1) _ a htail
        refine ⟨k + 1, by omega, ?_⟩
        have hadd : start + (k + 1) = (start + 1) + k := by omega
        rw [hadd]
        simpa [WotsC.walk, Shared.read_bind] using heq

private theorem walk_compose_read [HashSemantics] (r1 r2 : Phase) (seed : Node) (p : Position) (c : Nat) :
    ∀ (n1 n2 start : Nat) (v : Node),
      (WotsC.walk (Oracle.sfStep (query r2) seed p c) (start + n1)
        ((WotsC.walk (Oracle.sfStep (query r1) seed p c) start v n1).read evalHash) n2).read evalHash =
      (WotsC.walk (Oracle.sfStep (query r1) seed p c) start v (n1 + n2)).read evalHash
  | 0, n2, start, v => by
      simp only [WotsC.walk, Shared.read_pure, Nat.add_zero, Nat.zero_add]
      induction n2 generalizing start v with
      | zero => rfl
      | succ m ih =>
          simp only [WotsC.walk, Shared.read_bind]
          have h1 : (Oracle.sfStep (query r2) seed p c start v).read evalHash =
              (Oracle.sfStep (query r1) seed p c start v).read evalHash := rfl
          rw [h1]; exact ih (start + 1) _
  | m + 1, n2, start, v => by
      simp only [WotsC.walk, Shared.read_bind, Nat.succ_add]
      have hadd : start + (m + 1) = (start + 1) + m := by omega
      rw [hadd]
      exact walk_compose_read r1 r2 seed p c m n2 (start + 1) _

private theorem endpoints_step_mem [HashSemantics] (role : Phase) (seed : Node) (p : Position) :
    ∀ (ds : List Nat) (vs : List Node) (c : Nat) (hlen : ds.length = vs.length)
      (i : Nat) (hi : i < ds.length) (k : Nat), k < WotsC.remaining (ds[i]'hi) →
        paddedSeed seed ++ addressBytes p (.chain (c + i).toUInt32 ((ds[i]'hi) + k).toUInt32) ++
          ((WotsC.walk (Oracle.sfStep (query role) seed p (c + i)) (ds[i]'hi) (vs[i]'(hlen ▸ hi)) k).read evalHash).val ∈
          inputs evalHash (WotsC.endpoints (Oracle.sfStep (query role) seed p) c ds vs)
  | [], _, _, _, _, hi, _, _ => by simp at hi
  | _ :: _, [], _, hlen, _, _, _, _ => by simp at hlen
  | d :: ds, v :: vs, c, hlen, 0, _, k, hk => by
      simp only [WotsC.endpoints, inputs_bind, Nat.add_zero, List.getElem_cons_zero]
      exact List.mem_append_left _ (walk_step_mem_inputs role seed p c (WotsC.remaining d) d v k hk)
  | d :: ds, v :: vs, c, hlen, i + 1, hi, k, hk => by
      simp only [WotsC.endpoints, inputs_bind, List.getElem_cons_succ] at hk ⊢
      apply List.mem_append_right
      apply List.mem_append_left
      have hadd : c + (i + 1) = (c + 1) + i := by omega
      rw [hadd]
      exact endpoints_step_mem role seed p ds vs (c + 1) (Nat.succ.inj hlen) i (Nat.lt_of_succ_lt_succ hi) k hk

private theorem endpoints_inputs_char [HashSemantics] (role : Phase) (seed : Node) (p : Position) :
    ∀ (ds : List Nat) (vs : List Node) (c : Nat) (a : Bytes) (hlen : ds.length = vs.length),
      a ∈ inputs evalHash (WotsC.endpoints (Oracle.sfStep (query role) seed p) c ds vs) →
      ∃ (i : Nat) (hi : i < ds.length) (k : Nat), k < WotsC.remaining (ds[i]'hi) ∧
        a = paddedSeed seed ++ addressBytes p (.chain (c + i).toUInt32 ((ds[i]'hi) + k).toUInt32) ++
          ((WotsC.walk (Oracle.sfStep (query role) seed p (c + i)) (ds[i]'hi) (vs[i]'(hlen ▸ hi)) k).read evalHash).val
  | [], _, _, _, _, ha => by simp [WotsC.endpoints, inputs, Query.audit, pure] at ha
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | d :: ds, v :: vs, c, a, hlen, ha => by
      simp only [WotsC.endpoints, inputs_bind] at ha
      rcases List.mem_append.mp ha with hhead | htail
      · obtain ⟨k, hk, heq⟩ := walk_inputs_char role seed p c (WotsC.remaining d) d v a hhead
        exact ⟨0, Nat.succ_pos _, k, hk, by simpa only [Nat.add_zero, List.getElem_cons_zero] using heq⟩
      · rcases List.mem_append.mp htail with hrec | hpure
        · obtain ⟨i, hi, k, hk, heq⟩ := endpoints_inputs_char role seed p ds vs (c + 1) a (Nat.succ.inj hlen) hrec
          have hadd : c + (i + 1) = (c + 1) + i := by omega
          exact ⟨i + 1, Nat.succ_lt_succ hi, k, hk, by simpa only [List.getElem_cons_succ, hadd] using heq⟩
        · simp [inputs, Query.audit, pure] at hpure

private theorem sf_chains_getElem [HashSemantics] (k : StatefulSecretKey) (p : Position) :
    ∀ (ds : List Nat) (c i : Nat) (hi : i < ds.length),
      (WotsC.chains k p c ds)[i]'(by
        have hcl : ∀ (c' : Nat) (ds' : List Nat), (WotsC.chains k p c' ds').length = ds'.length := by
          intro c' ds'; induction ds' generalizing c' <;> simp [WotsC.chains, *]
        rw [hcl]; exact hi) =
      (Oracle.sfSecret (query .keygen) k p (c + i) >>= fun v =>
        WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed p (c + i)) 0 v (ds[i]'hi)).read evalHash
  | [], _, _, hi => by simp at hi
  | d :: ds, c, 0, _ => by
      simp only [WotsC.chains, List.getElem_cons_zero, Nat.add_zero]
      have hwalk : ∀ (st : Nat) (v : Node) (n : Nat),
          WotsC.walk (fun j x => (chainHash evalHash k.publicKey.seed p (c.toUInt32) j.toUInt32 x : Id Node)) st v n =
          (WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed p c) st v n).read evalHash := by
        intro st v n; induction n generalizing st v with
        | zero => rfl
        | succ m ih => exact ih (st + 1) _
      exact hwalk 0 _ d
  | d :: ds, c, i + 1, hi => by
      simp only [WotsC.chains, List.getElem_cons_succ]
      have hadd : c + (i + 1) = (c + 1) + i := by omega
      rw [hadd]
      exact sf_chains_getElem k p ds (c + 1) i (by simp at hi; omega)

private theorem fxValue_eq_value_local [HashSemantics] (k : StatefulSecretKey) :
    ∀ (n : Nat) (loc : Location),
      (Oracle.fxValue (query .keygen) k loc n).read evalHash =
      Fxmss.value k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed loc n
  | 0, loc => by
      have hmap : ∀ (xs : List Nat),
          (xs.mapM (fun c => Oracle.sfSecret (query .keygen) k loc.position c >>= fun v =>
            WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed loc.position c) 0 v 15)).read evalHash =
          xs.map (fun c => Id.run (WotsC.walk (WotsC.step k loc.position c) 0 (WotsC.secret k loc.position c) 15)) := by
        intro xs; induction xs with
        | nil => rfl
        | cons c cs ih =>
            have hw : ∀ (st : Nat) (v : Node) (n : Nat),
                (WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed loc.position c) st v n).read evalHash =
                Id.run (WotsC.walk (WotsC.step k loc.position c) st v n) := by
              intro st v n; induction n generalizing st v with
              | zero => rfl
              | succ m ihm => exact ihm (st + 1) _
            simp only [List.mapM_cons, List.map_cons, Shared.read_bind, Shared.read_pure, ih]
            congr 1
      simp only [Oracle.fxValue, Fxmss.value, Oracle.sfLeaf, WotsC.publicLeaf, Shared.read_bind]
      rw [hmap]; rfl
  | m + 1, loc => by
      simp only [Oracle.fxValue, Fxmss.value]; split
      · exact fxValue_eq_value_local k 0 loc
      · simp only [parentHash, Shared.read_bind]
        rw [fxValue_eq_value_local k m (Fxmss.child loc 0), fxValue_eq_value_local k m (Fxmss.child loc 1)]
        rfl

private theorem fxValue_outer_hash [HashSemantics] (k : StatefulSecretKey) (loc : Location) (n : Nat) :
    (∃ tips : List Node,
      (Oracle.fxValue (query .keygen) k loc n).read evalHash =
      truncate16 (evalHash (paddedSeed k.publicKey.seed ++ addressBytes loc.position .wotsPk ++ tips.flatMap Subtype.val))) ∨
    (∃ l r : Node,
      (Oracle.fxValue (query .keygen) k loc n).read evalHash =
      truncate16 (evalHash (paddedSeed k.publicKey.seed ++ addressBytes loc.position .tree ++ (l.val ++ r.val)))) := by
  have hleaf : ∃ tips : List Node,
      (Oracle.sfLeaf (query .keygen) k loc).read evalHash =
      truncate16 (evalHash (paddedSeed k.publicKey.seed ++ addressBytes loc.position .wotsPk ++ tips.flatMap Subtype.val)) := by
    unfold Oracle.sfLeaf; simp only [Shared.read_bind]; exact ⟨_, rfl⟩
  cases n with
  | zero => left; simpa [Oracle.fxValue] using hleaf
  | succ m =>
      simp only [Oracle.fxValue]; split
      · left; exact hleaf
      · right; simp only [Shared.read_bind]; exact ⟨_, _, rfl⟩

private theorem ancestor_succ_local : ∀ (n : Nat) (loc : Location),
    Fxmss.ancestor loc (n + 1) =
      ⟨(Fxmss.ancestor loc n).depth - 1, (Fxmss.ancestor loc n).index / 2⟩
  | 0, _ => rfl
  | k + 1, loc => ancestor_succ_local k ⟨loc.depth - 1, loc.index / 2⟩

private theorem opening_step_facts [HashSemantics] (k : StatefulSecretKey) :
    ∀ (fuel : Nat) (cur loc : Location) (path : List Node),
      cur.depth + fuel = k.layout.depth → cur.index < 2 ^ cur.depth →
      Fxmss.opening k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed loc cur fuel = some path →
      ∀ d (hd : d < path.length),
        let anc := Fxmss.ancestor loc d
        let par := Fxmss.ancestor loc (d + 1)
        let sib := Fxmss.child par (if anc.index % 2 = 0 then 1 else 0)
        anc.depth + (k.layout.depth - anc.depth) = k.layout.depth ∧
        par.depth < k.layout.depth ∧
        anc.depth = par.depth + 1 ∧
        anc.index < 2 ^ anc.depth ∧ par.index < 2 ^ par.depth ∧
        anc = Fxmss.child par (anc.index % 2) ∧
        path[d]'hd = (Oracle.fxValue (query .keygen) k sib (k.layout.depth - sib.depth)).read evalHash ∧
        Fxmss.foldPath evalHash k.publicKey.seed loc (WotsC.publicLeaf k loc) (path.take d) =
          (Oracle.fxValue (query .keygen) k anc (k.layout.depth - anc.depth)).read evalHash
  | 0, cur, loc, path, _, _, ho => by
      simp only [Fxmss.opening] at ho; split at ho <;> simp_all
  | m + 1, cur, loc, path, hsum, hci, ho => by
      simp only [Fxmss.opening] at ho
      split at ho
      · split at ho <;> simp_all
      · rename_i hnotLeaf
        have h0lt : (Fxmss.child cur 0).index < 2 ^ (Fxmss.child cur 0).depth := by
          simp only [Fxmss.child, Nat.pow_succ]; omega
        have h1lt : (Fxmss.child cur 1).index < 2 ^ (Fxmss.child cur 1).depth := by
          simp only [Fxmss.child, Nat.pow_succ]; omega
        cases hdir : loc.index.testBit (loc.depth - (cur.depth + 1)) with
        | false =>
            simp only [hdir, Bool.toNat_false, Bool.not_false, Bool.toNat_true, Option.map_eq_some_iff] at ho
            obtain ⟨below, hbo, rfl⟩ := ho
            have hoc := Fxmss.opening_correct k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed loc (Fxmss.child cur 0) m below hbo
            have ih := opening_step_facts k m (Fxmss.child cur 0) loc below (by simp [Fxmss.child]; omega) h0lt hbo
            intro d hd
            let sibV := Fxmss.value k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed (Fxmss.child cur 1) m
            by_cases hlt : d < below.length
            · have hget : (below ++ [sibV])[d]'hd = below[d]'hlt := List.getElem_append_left hlt
              have htake : (below ++ [sibV]).take d = below.take d := List.take_append_of_le_length (by omega)
              rw [hget, htake]
              exact ih d hlt
            · have hdEq : d = below.length := by simp at hd; omega
              subst hdEq
              have hanc : Fxmss.ancestor loc below.length = Fxmss.child cur 0 := hoc.2.1
              have hpar : Fxmss.ancestor loc (below.length + 1) = cur := by
                have hstep : Fxmss.ancestor loc (below.length + 1) =
                    ⟨(Fxmss.ancestor loc below.length).depth - 1, (Fxmss.ancestor loc below.length).index / 2⟩ :=
                  ancestor_succ_local below.length loc
                rw [hstep, hanc]
                cases cur; simp [Fxmss.child]
              have hget : (below ++ [sibV])[below.length]'hd = sibV := by simp
              have htake : (below ++ [sibV]).take below.length = below := by simp
              rw [hanc, hpar, hget, htake, hoc.2.2]
              have hmod : (Fxmss.child cur 0).index % 2 = 0 := by simp [Fxmss.child]
              have hm1 : k.layout.depth - (Fxmss.child cur 1).depth = m := by simp [Fxmss.child]; omega
              have hm0 : k.layout.depth - (Fxmss.child cur 0).depth = m := by simp [Fxmss.child]; omega
              refine ⟨by simp [Fxmss.child]; omega, by omega, by simp [Fxmss.child], h0lt, hci,
                by simp [Fxmss.child], ?_, ?_⟩
              · simp only [hmod, ↓reduceIte, hm1, sibV, fxValue_eq_value_local]
              · rw [hm0, fxValue_eq_value_local]
        | true =>
            simp only [hdir, Bool.toNat_true, Bool.not_true, Bool.toNat_false, Option.map_eq_some_iff] at ho
            obtain ⟨below, hbo, rfl⟩ := ho
            have hoc := Fxmss.opening_correct k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed loc (Fxmss.child cur 1) m below hbo
            have ih := opening_step_facts k m (Fxmss.child cur 1) loc below (by simp [Fxmss.child]; omega) h1lt hbo
            intro d hd
            let sibV := Fxmss.value k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed (Fxmss.child cur 0) m
            by_cases hlt : d < below.length
            · have hget : (below ++ [sibV])[d]'hd = below[d]'hlt := List.getElem_append_left hlt
              have htake : (below ++ [sibV]).take d = below.take d := List.take_append_of_le_length (by omega)
              rw [hget, htake]
              exact ih d hlt
            · have hdEq : d = below.length := by simp at hd; omega
              subst hdEq
              have hanc : Fxmss.ancestor loc below.length = Fxmss.child cur 1 := hoc.2.1
              have hpar : Fxmss.ancestor loc (below.length + 1) = cur := by
                have hstep : Fxmss.ancestor loc (below.length + 1) =
                    ⟨(Fxmss.ancestor loc below.length).depth - 1, (Fxmss.ancestor loc below.length).index / 2⟩ :=
                  ancestor_succ_local below.length loc
                rw [hstep, hanc]
                cases cur; simp [Fxmss.child]; omega
              have hget : (below ++ [sibV])[below.length]'hd = sibV := by simp
              have htake : (below ++ [sibV]).take below.length = below := by simp
              rw [hanc, hpar, hget, htake, hoc.2.2]
              have hmod : (Fxmss.child cur 1).index % 2 = 1 := by simp [Fxmss.child]
              have hm0 : k.layout.depth - (Fxmss.child cur 0).depth = m := by simp [Fxmss.child]; omega
              have hm1 : k.layout.depth - (Fxmss.child cur 1).depth = m := by simp [Fxmss.child]; omega
              refine ⟨by simp [Fxmss.child]; omega, by omega, by simp [Fxmss.child], h1lt, hci,
                by simp [Fxmss.child], ?_, ?_⟩
              · simp only [hmod, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hm0, sibV, fxValue_eq_value_local]
              · rw [hm1, fxValue_eq_value_local]

private theorem rootFromPath_inputs_iff [HashSemantics] (seed : Node) :
    ∀ (path : List Node) (loc : Location) (node : Node),
      loc.depth ≤ 63 → loc.index < 2 ^ loc.depth → path.length ≤ loc.depth →
      ∀ a : Bytes,
        a ∈ inputs evalHash (rootFromPath (query .verification) seed loc.position node path) ↔
        ∃ d, ∃ hd : d < path.length,
          let anc := Fxmss.ancestor loc d
          let par := Fxmss.ancestor loc (d + 1)
          let curVal := Fxmss.foldPath evalHash seed loc node (path.take d)
          a = if anc.index % 2 = 0 then
            paddedSeed seed ++ addressBytes par.position .tree ++ (curVal.val ++ (path[d]'hd).val)
          else
            paddedSeed seed ++ addressBytes par.position .tree ++ ((path[d]'hd).val ++ curVal.val)
  | [], loc, node, _, _, _, a => by
      constructor
      · intro h; simp [rootFromPath, inputs, Query.audit, pure] at h
      · intro ⟨_, hd, _⟩; simp at hd
  | sib :: rest, loc, node, hd63, hi, hplen, a => by
      have hdPos : 1 ≤ loc.depth := by simp at hplen; omega
      have hposPar : (⟨loc.position.height + 1, loc.position.index >>> 1⟩ : Position) = (Fxmss.ancestor loc 1).position := by
        simp only [Location.position, Fxmss.ancestor, Position.mk.injEq]
        have hlt64 : loc.index < 2 ^ 64 := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by omega))
        constructor
        · apply UInt8.toNat_inj.mp
          simp only [UInt8.toNat_add, UInt8.toNat_ofNat', show (1 : UInt8).toNat = 1 from rfl]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        · apply UInt64.toNat_inj.mp
          simp only [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', show (1 : UInt64).toNat = 1 from rfl,
            Nat.shiftRight_eq_div_pow, show 2 ^ (1 % 64) = 2 from rfl, Nat.pow_one]
          rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega)]
      have hbit : (loc.position.index &&& 1 == 0) = decide (loc.index % 2 = 0) := by
        have hlt64 : loc.index < 2 ^ 64 := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by omega))
        simp only [Location.position]
        have h1 : (UInt64.ofNat loc.index &&& 1).toNat = loc.index % 2 := by
          simp only [UInt64.toNat_and, UInt64.toNat_ofNat', show (1 : UInt64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt hlt64, Nat.and_one_is_mod]
        cases hmod : loc.index % 2 == 0 with
        | true =>
            have h0 : loc.index % 2 = 0 := beq_iff_eq.mp hmod
            simp only [h0, decide_true]
            apply beq_iff_eq.mpr; apply UInt64.toNat_inj.mp; rw [h1, h0]; rfl
        | false =>
            have hne : loc.index % 2 ≠ 0 := by intro h; simp [h] at hmod
            simp only [hne, decide_false]
            apply beq_eq_false_iff_ne.mpr; intro heq
            have := congrArg UInt64.toNat heq; rw [h1] at this; exact hne this
      have hpar1D : (Fxmss.ancestor loc 1).depth ≤ 63 := by simp [Fxmss.ancestor]; omega
      have hpar1I : (Fxmss.ancestor loc 1).index < 2 ^ (Fxmss.ancestor loc 1).depth := by
        simp only [Fxmss.ancestor]
        have hpow : 2 ^ loc.depth = 2 * 2 ^ (loc.depth - 1) := by
          rw [← Nat.pow_succ']; congr 1; omega
        omega
      have hancShift : ∀ d, Fxmss.ancestor (Fxmss.ancestor loc 1) d = Fxmss.ancestor loc (d + 1) :=
        fun _ => rfl
      have hfoldStep : ∀ (ys : List Node),
          Fxmss.foldPath evalHash seed loc node (sib :: ys) =
          Fxmss.foldPath evalHash seed (Fxmss.ancestor loc 1)
            (if loc.index % 2 = 0 then parentHash evalHash seed (Fxmss.ancestor loc 1).position node sib
             else parentHash evalHash seed (Fxmss.ancestor loc 1).position sib node) ys := by
        intro ys
        by_cases hev : loc.index % 2 = 0
        · simp only [Fxmss.foldPath, hev, ↓reduceIte]; rfl
        · simp only [Fxmss.foldPath, hev, ↓reduceIte]; rfl
      have ih := rootFromPath_inputs_iff seed rest (Fxmss.ancestor loc 1)
        (if loc.index % 2 = 0 then parentHash evalHash seed (Fxmss.ancestor loc 1).position node sib
         else parentHash evalHash seed (Fxmss.ancestor loc 1).position sib node)
        hpar1D hpar1I (by simp [Fxmss.ancestor] at hplen ⊢; omega) a
      have hstepIn : a ∈ inputs evalHash (rootFromPath (query .verification) seed loc.position node (sib :: rest)) ↔
          a = (if loc.index % 2 = 0 then
                paddedSeed seed ++ addressBytes (Fxmss.ancestor loc 1).position .tree ++ (node.val ++ sib.val)
              else
                paddedSeed seed ++ addressBytes (Fxmss.ancestor loc 1).position .tree ++ (sib.val ++ node.val)) ∨
          a ∈ inputs evalHash (rootFromPath (query .verification) seed (Fxmss.ancestor loc 1).position
                (if loc.index % 2 = 0 then parentHash evalHash seed (Fxmss.ancestor loc 1).position node sib
                 else parentHash evalHash seed (Fxmss.ancestor loc 1).position sib node) rest) := by
        simp only [rootFromPath, hposPar, hbit]
        by_cases hev : loc.index % 2 = 0
        · simp only [hev, decide_true, ↓reduceIte, inputs_bind, inputs_parentHash, List.mem_append, List.mem_singleton]
          rfl
        · simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte, inputs_bind, inputs_parentHash, List.mem_append, List.mem_singleton]
          rfl
      rw [hstepIn, ih]
      constructor
      · intro h
        rcases h with hhead | ⟨d, hd, heq⟩
        · exact ⟨0, Nat.succ_pos _, by
            simpa only [Fxmss.ancestor, Nat.sub_zero, Nat.pow_zero, Nat.div_one, List.take_zero, Fxmss.foldPath,
              List.getElem_cons_zero, pure] using hhead⟩
        · refine ⟨d + 1, Nat.succ_lt_succ hd, ?_⟩
          simp only [List.take_succ_cons, List.getElem_cons_succ, hfoldStep]
          rwa [hancShift d, hancShift (d + 1)] at heq
      · intro ⟨d, hd, heq⟩
        cases d with
        | zero =>
            left
            simpa only [Fxmss.ancestor, Nat.sub_zero, Nat.pow_zero, Nat.div_one, List.take_zero, Fxmss.foldPath,
              List.getElem_cons_zero, pure] using heq
        | succ d' =>
            right
            refine ⟨d', Nat.lt_of_succ_lt_succ hd, ?_⟩
            simp only [List.take_succ_cons, List.getElem_cons_succ, hfoldStep] at heq
            rwa [hancShift d', hancShift (d' + 1)]

private theorem keyFromTape_layout [HashSemantics] (l : Layout) (e : Fin (2 ^ 384)) :
    (keyFromTape l e).layout = l := by
  unfold keyFromTape Shrincs.generateKey; rfl

attribute [local irreducible] WotsC.grind Shrincs.generateKey keyFromTape in
theorem sf_sigNodes_and_inspect_not_published
    {l : Layout} (hdepth : l.depth = 8) {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    (hgood : goodPriorTape e ds)
    {firstRow : Entry} (hfirstMem : firstRow ∈ tr)
    (hfirstNc : ¬ IsControlOrRootInput pk.seed firstRow.input)
    {pubA : Bytes}
    (hprivPub : ∃ row ∈ tr, ordinary row.phase = false ∧ row.input = pubA)
    (hedge : HonestEdge pk.seed firstRow.input (truncate16 firstRow.output) pubA)
    {z : Triple} {q : UInt64} {loc : Location} {framed : Bytes}
    (hsel : letI : HashSemantics := world last; (keyFromTape l e).layout.select q.toNat = some loc)
    (hframe : letI : HashSemantics := world last; boundMessage z.context (keyFromTape l e).publicKey.slRoot z.message = .ok framed)
    (hsigned : letI : HashSemantics := world last; signStateful z.message z.context (keyFromTape l e) q = .ok z.signature)
    (hsegSub : letI : HashSemantics := world last
      ∀ a ∈ inputs evalHash (Oracle.sfSign (query .signing) (keyFromTape l e) loc framed),
        ∃ row ∈ tr, row.input = a)
    (hnotInsp : letI : HashSemantics := world last; pubA ∉ inputs evalHash (inspect pk z))
    (hnotGrind : letI : HashSemantics := world last; publicGrind pk z pubA = false) :
    letI : HashSemantics := world last
    truncate16 firstRow.output ∉ sigNodes z.signature ∧
    firstRow.input ∉ inputs evalHash (inspect pk z) := by
  have hpkEq0 := sampled_game_public_key run
  letI : HashSemantics := world last
  let k := keyFromTape l e
  have hpkEq : pk = k.publicKey := hpkEq0
  have hlay : k.layout = l := keyFromTape_layout l e
  have hseedEq : k.publicKey.seed = seedNode (splitSeed e).2.2 := by
    have := joined_public_seed (splitSeed e) l
    rw [join_split_seed] at this
    exact this
  have hgoodK : goodSeedConst k.publicKey.seed := hseedEq ▸ hgood.1
  have hgoodPk : goodSeedConst pk.seed := hpkEq ▸ hgoodK
  have hfirstDs : firstRow.output ∈ ds := sample_outputs_mem_ds run firstRow hfirstMem
  have hfirstOut : evalHash firstRow.input = firstRow.output := by
    change (last.answers.lookup firstRow.input).getD _ = firstRow.output
    rw [(sample_lookup run).1 firstRow hfirstMem]; rfl
  obtain ⟨pubRow, hpubRowMem, hpubRowPriv, hpubRowIn⟩ := hprivPub
  have hspecPub : PrivateRowSpec k (Query.audit evalHash (keyProgram l e)).snd evalHash pubA :=
    hpubRowIn ▸ game_row_spec hdepth run hgoodPk pubRow hpubRowMem hpubRowPriv
  have hrootPub : RootOrSelSpec k evalHash pubA := hpubRowIn ▸ game_rootOrSel_spec hdepth run hgoodPk pubRow hpubRowMem hpubRowPriv
  have hextraPub : ExtraPrivSpec k evalHash pubA := hpubRowIn ▸ game_extraPriv_spec hdepth run hgoodPk pubRow hpubRowMem hpubRowPriv
  have hframeLen : 18 ≤ framed.length := by
    unfold boundMessage at hframe; split at hframe
    · cases hframe
    · split at hframe
      · cases hframe
      · cases hframe
        have hrl : (keyFromTape l e).publicKey.slRoot.val.length = 16 := (keyFromTape l e).publicKey.slRoot.property
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
  -- Unpack the stateful signature `s`
  obtain ⟨loc', s, hsel', hparse, hdec, _⟩ := signStateful_parsed_position k z.message z.context z.signature q hsigned
  rw [hsel] at hsel'; cases Option.some.inj hsel'
  have hsignAt : signAt k loc framed = .ok z.signature := by
    unfold signStateful at hsigned; rw [hframe, hsel] at hsigned; simpa [bind, Except.bind] using hsigned
  unfold signAt at hsignAt; dsimp only at hsignAt
  let p := loc.position
  let r₀ := k.randomizer p framed
  let m₀ := Id.run (messageHash evalHash r₀ k.publicKey.seed k.publicKey.sfRoot p framed)
  cases hg : WotsC.grind (WotsC.digitsAt k.publicKey.seed p m₀) 0 65536 with
  | none =>
      simp only [p, r₀, m₀, Id.run] at hg; rw [hg] at hsignAt; simp [throw] at hsignAt
  | some pair =>
      obtain ⟨c, ds'⟩ := pair
      have hvalid := WotsC.grind_sound hg
      have hdsLen : ds'.length = 32 := (WotsC.digit_facts hvalid).1
      have hdsLe : ∀ d ∈ ds', d ≤ 15 := (WotsC.digit_facts hvalid).2.2
      obtain ⟨path, ho⟩ := Fxmss.selected_opening_exists k.layout (WotsC.publicLeaf k) k.publicKey.seed hsel
      have hsignEq : (StatefulSignature.mk p r₀ c (WotsC.chains k p 0 ds') path).bytes = z.signature := by
        simp only [p, r₀, m₀, Id.run] at hsignAt hg ⊢; rw [hg, ho] at hsignAt
        simpa [pure, Except.pure, Except.ok.injEq] using hsignAt
      have hbounds := k.layout.select_bounds hsel
      have hposRound := k.layout.selected_location hsel
      have hopen := Fxmss.opening_correct k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed loc Fxmss.root k.layout.depth path ho
      have hcl : ∀ (c' : Nat) (ds'' : List Nat), (WotsC.chains k p c' ds'').length = ds''.length := by
        intro c' ds''; induction ds'' generalizing c' <;> simp [WotsC.chains, *]
      have hparseSt : parseStateful (StatefulSignature.mk p r₀ c (WotsC.chains k p 0 ds') path).bytes =
          some (StatefulSignature.mk p r₀ c (WotsC.chains k p 0 ds') path) := by
        apply parse_written
        · exact hposRound ▸ hbounds.1
        · change p.index.toNat < 2 ^ p.location.depth
          rw [hposRound]; change p.index.toNat < 2 ^ loc.depth
          have hiR := congrArg Location.index hposRound
          change p.index.toNat = loc.index at hiR; rw [hiR]; exact hbounds.2.2.1
        · change (WotsC.chains k p 0 ds').length = Params.chainCount; rw [hcl, hdsLen]; rfl
        · change path.length = p.location.depth; rw [hposRound]; have h1 := hopen.1; simp only [Fxmss.root] at h1; omega
      rw [← hsignEq, hparseSt] at hparse
      cases Option.some.inj hparse
      -- Decompose `inspect k.publicKey z`
      have hdigits : wotsDigits (truncate16 (evalHash (grindInput k.publicKey.seed p m₀ c))) = some ds' := by
        simpa [WotsC.digitsAt, grindHash, Functor.map, Id.run] using hvalid
      have hin1 := evalHash (r₀.val ++ k.publicKey.seed.val ++ k.publicKey.sfRoot.val ++ p.bytes ++ framed)
      have hmInsp : evalHash (r₀.val ++ k.publicKey.seed.val ++
          (evalHash (r₀.val ++ k.publicKey.seed.val ++ k.publicKey.sfRoot.val ++ p.bytes ++ framed)).val ++ p.bytes) = m₀ := rfl
      have hlocLeDepth : loc.depth ≤ k.layout.depth := by
        have hselK : k.layout.select q.toNat = some loc := hsel
        unfold Layout.select at hselK
        split at hselK
        · rename_i hlt
          have hsel' := Option.some.inj hselK
          cases hs : k.layout.shape with
          | ux =>
              rw [hs] at hsel'
              dsimp only at hsel'
              split at hsel'
              · rw [← hsel']; simp
              · rw [← hsel']
                have hcap : k.layout.capacity = k.layout.depth + 1 := by simp [Layout.capacity, hs]
                dsimp only; omega
          | bx =>
              rw [hs] at hsel'
              dsimp only at hsel'
              rw [← hsel']; simp
        · cases hselK
      have heLen : ∀ (c' : Nat) (ds'' : List Nat) (vs'' : List Node), ds''.length = vs''.length →
          ((WotsC.endpoints (Oracle.sfStep (query .verification) k.publicKey.seed p) c' ds'' vs'').read evalHash).length = ds''.length := by
        intro c' ds''; induction ds'' generalizing c' with
        | nil => intro vs'' _; cases vs'' <;> rfl
        | cons d rest ih =>
            intro vs'' hl; cases vs'' with
            | nil => simp at hl
            | cons v vs => simp [WotsC.endpoints, Shared.read_bind, Shared.read_map, ih (c' + 1) vs (Nat.succ.inj hl)]
      have htipsEq : (WotsC.endpoints (Oracle.sfStep (query .verification) k.publicKey.seed p) 0 ds' (WotsC.chains k p 0 ds')).read evalHash =
          (List.range 32).map (fun ch =>
            (Oracle.sfSecret (query .keygen) k p ch >>= fun v =>
              WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed p ch) 0 v 15).read evalHash) := by
        apply List.ext_getElem
        · rw [heLen 0 ds' (WotsC.chains k p 0 ds') (hcl 0 ds').symm, hdsLen, List.length_map, List.length_range]
        · intro ch h1 h2
          have hch : ch < 32 := by simpa using h2
          rw [List.getElem_map, List.getElem_range]
          have hgetEp : ∀ (c' : Nat) (ds'' : List Nat) (vs'' : List Node) (hl : ds''.length = vs''.length) (i : Nat) (hi : i < ds''.length),
              ((WotsC.endpoints (Oracle.sfStep (query .verification) k.publicKey.seed p) c' ds'' vs'').read evalHash)[i]'(by
                rw [heLen c' ds'' vs'' hl]; exact hi) =
              (WotsC.walk (Oracle.sfStep (query .verification) k.publicKey.seed p (c' + i)) (ds''[i]'hi) (vs''[i]'(hl ▸ hi)) (WotsC.remaining (ds''[i]'hi))).read evalHash := by
            intro c' ds''; induction ds'' generalizing c' with
            | nil => intro _ _ _ hi; simp at hi
            | cons d rest ih =>
                intro vs'' hl i hi; cases vs'' with
                | nil => simp at hl
                | cons v vs =>
                    cases i with
                    | zero => simp [WotsC.endpoints, Shared.read_bind, Shared.read_map]
                    | succ i' =>
                        simp only [WotsC.endpoints, Shared.read_bind, Shared.read_map, List.getElem_cons_succ]
                        have hadd : c' + (i' + 1) = (c' + 1) + i' := by omega
                        rw [hadd]; exact ih (c' + 1) vs (Nat.succ.inj hl) i' (Nat.lt_of_succ_lt_succ hi)
          rw [hgetEp 0 ds' (WotsC.chains k p 0 ds') (hcl 0 ds').symm ch (by omega)]
          simp only [Nat.zero_add]
          rw [sf_chains_getElem k p ds' 0 ch (by omega)]
          simp only [Nat.zero_add, Shared.read_bind]
          have hd15 : ds'[ch]'(by omega) ≤ 15 := hdsLe _ (List.getElem_mem _)
          have hrem : ds'[ch]'(by omega) + WotsC.remaining (ds'[ch]'(by omega)) = 15 := by unfold WotsC.remaining; omega
          have hcomp := walk_compose_read .keygen .verification k.publicKey.seed p ch (ds'[ch]'(by omega)) (WotsC.remaining (ds'[ch]'(by omega))) 0
            ((Oracle.sfSecret (query .keygen) k p ch).read evalHash)
          simp only [Nat.zero_add, hrem] at hcomp
          exact hcomp
      have hleafEq : truncate16 (evalHash (paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk ++
          ((WotsC.endpoints (Oracle.sfStep (query .verification) k.publicKey.seed p) 0 ds' (WotsC.chains k p 0 ds')).read evalHash).flatMap Subtype.val)) =
          WotsC.publicLeaf k loc := by
        rw [htipsEq]
        have hfx0 := fxValue_eq_value_local k 0 loc
        simp only [Oracle.fxValue, Fxmss.value, Oracle.sfLeaf, Shared.read_bind] at hfx0
        have hmapEq : (List.mapM (fun ch => Oracle.sfSecret (query .keygen) k p ch >>= fun v =>
            WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed p ch) 0 v 15) (List.range 32)).read evalHash =
            (List.range 32).map (fun ch => (Oracle.sfSecret (query .keygen) k p ch >>= fun v =>
              WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed p ch) 0 v 15).read evalHash) := by
          have : ∀ xs : List Nat,
              (xs.mapM (fun ch => Oracle.sfSecret (query .keygen) k p ch >>= fun v =>
                WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed p ch) 0 v 15)).read evalHash =
              xs.map (fun ch => (Oracle.sfSecret (query .keygen) k p ch >>= fun v =>
                WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed p ch) 0 v 15).read evalHash) := by
            intro xs; induction xs with
            | nil => rfl
            | cons x rest ih => simp [List.mapM_cons, Shared.read_bind, Shared.read_map, ih]
          exact this _
        rw [← hfx0, ← hmapEq]; rfl
      have hinspect_iff : ∀ a : Bytes, a ∈ inputs evalHash (inspect k.publicKey z) ↔
          a = r₀.val ++ k.publicKey.seed.val ++ k.publicKey.sfRoot.val ++ p.bytes ++ framed ∨
          a = r₀.val ++ k.publicKey.seed.val ++
            (evalHash (r₀.val ++ k.publicKey.seed.val ++ k.publicKey.sfRoot.val ++ p.bytes ++ framed)).val ++ p.bytes ∨
          a = grindInput k.publicKey.seed p m₀ c ∨
          a ∈ inputs evalHash (WotsC.endpoints (Oracle.sfStep (query .verification) k.publicKey.seed p) 0 ds' (WotsC.chains k p 0 ds')) ∨
          a = paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk ++
            ((WotsC.endpoints (Oracle.sfStep (query .verification) k.publicKey.seed p) 0 ds' (WotsC.chains k p 0 ds')).read evalHash).flatMap Subtype.val ∨
          a ∈ inputs evalHash (rootFromPath (query .verification) k.publicKey.seed p (WotsC.publicLeaf k loc) path) := by
        intro a
        unfold inspect
        rw [hdec, show boundMessage z.context k.publicKey.slRoot z.message = .ok framed from hframe]
        simp only [inputs_bind, Shared.read_bind, Shared.read_query]
        rw [hmInsp, hdigits]
        have hlenEq' : ((WotsC.chains k p 0 ds').length == ds'.length) = true := by simp [hcl]
        simp only [hlenEq', ↓reduceIte]
        have htailIff : a ∈ inputs evalHash (do
            let _ ← tree k.publicKey.seed (sfPath p (chainTree (.sf p) (.input (truncate16 (evalHash (grindInput k.publicKey.seed p m₀ c)))) (WotsC.chains k p 0 ds')) path)
            pure ()) ↔
            a ∈ inputs evalHash (WotsC.endpoints (Oracle.sfStep (query .verification) k.publicKey.seed p) 0 ds' (WotsC.chains k p 0 ds')) ∨
            a = paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk ++
              ((WotsC.endpoints (Oracle.sfStep (query .verification) k.publicKey.seed p) 0 ds' (WotsC.chains k p 0 ds')).read evalHash).flatMap Subtype.val ∨
            a ∈ inputs evalHash (rootFromPath (query .verification) k.publicKey.seed p (WotsC.publicLeaf k loc) path) := by
          rw [inputs_bind, sfPath_tree_eq_rootFromPath, sfChainTree_query, hdigits, Option.getD_some]
          rw [inputs_bind, inputs_bind]
          have hreadLeaf : (do
              let tips ← WotsC.endpoints (Oracle.sfStep (query .verification) k.publicKey.seed p) 0 ds' (WotsC.chains k p 0 ds')
              truncate16 <$> query .verification
                (paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk ++ tips.flatMap Subtype.val)).read evalHash =
              WotsC.publicLeaf k loc := by
            simpa only [Shared.read_bind, Shared.read_map, Shared.read_query] using hleafEq
          rw [hreadLeaf]
          have hmapSingle : ∀ x : Bytes, inputs evalHash (truncate16 <$> query .verification x) = [x] := by
            intro x; rfl
          rw [hmapSingle]
          simp only [List.mem_append, List.mem_singleton, inputs, Query.audit, pure, List.map_nil,
            List.not_mem_nil, or_false, or_assoc]
        rw [List.mem_append, List.mem_append, List.mem_append, htailIff]
        simp only [inputs, Query.audit, query, List.map_cons, List.map_nil,
          List.mem_singleton, List.not_mem_nil, or_false, or_assoc]
      -- Helper 1: HMAC_255 outer input cannot be `firstRow.input`
      have hnotHmac255 : firstRow.input ≠
          ((k.skPrf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++
            (evalHash (((k.skPrf.val ++ List.replicate 48 255).map (· ^^^ 0x36)) ++ (k.publicKey.seed.val ++ p.bytes ++ framed))).val := by
        intro hEq
        have hr0Eq : truncate16 firstRow.output = r₀ := by
          rw [← hfirstOut, hEq]
          simp only [r₀, StatefulSecretKey.randomizer, List.append_assoc]
        have hedge' : HonestEdge k.publicKey.seed _ r₀ pubA := hr0Eq ▸ hEq ▸ hpkEq ▸ hedge
        have hnotCtrl : ¬ IsControlOrRootInput k.publicKey.seed pubA := by
          intro hc
          rcases honestEdge_of_hmac255 hedge' with ⟨sfR, p', b', hpub⟩ | ⟨in', p', hpub⟩
          · rcases hc with ⟨_, _, _, eq⟩ | ⟨r', inner', hr'Len, hin'Len, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ | ⟨_, _, eq⟩
            · unfold grindInput at eq; exact ne_paddedSeed_of_rSeed hgoodK.1 (by simpa [List.append_assoc] using hpub.symm.trans eq)
            · let rNode : Node := ⟨r', hr'Len⟩
              let inDig : Digest := ⟨inner', hin'Len⟩
              have h68 : r₀.val ++ k.publicKey.seed.val ++ (sfR.val ++ p'.bytes ++ b') =
                  rNode.val ++ k.publicKey.seed.val ++ (inDig.val ++ [0, 0, 0, 0]) := by
                simpa [rNode, inDig, List.append_assoc] using hpub.symm.trans eq
              obtain ⟨hrEq, _⟩ := rSeed_split_tail h68
              have hrVal : r' = r₀.val := congrArg Subtype.val hrEq.symm
              obtain ⟨rand', f', _, hhmac0, _⟩ := hrootPub.1 r₀ inDig (by simpa [inDig, hrVal, List.append_assoc] using eq)
              have htr : truncate16 (evalHash (((k.skPrf.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++
                  (evalHash (((k.skPrf.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++ ((rand'.getD k.publicKey.seed).val ++ f'))).val)) =
                  truncate16 firstRow.output := by
                rw [hr0Eq]; simpa [Oracle.hmac, Shared.read_bind, Shared.read_map, Shared.read_query] using hhmac0
              have hinEq := trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs htr
              rw [hEq] at hinEq
              have h16 := congrArg (fun xs => xs[16]?) hinEq
              rw [hmac_outer_byte16, hmac_outer_byte16] at h16
              exact absurd h16 (by decide)
            · exact ne_paddedSeed_of_rSeed hgoodK.1 (by simpa [List.append_assoc] using hpub.symm.trans eq)
            · exact ne_paddedSeed_of_rSeed hgoodK.1 (by simpa [List.append_assoc] using hpub.symm.trans eq)
            · exact ne_paddedSeed_of_rSeed hgoodK.1 (by simpa [List.append_assoc] using hpub.symm.trans eq)
          · rcases hc with ⟨_, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ | ⟨_, _, eq⟩
            · unfold grindInput at eq; exact ne_paddedSeed_of_rSeed hgoodK.1 (by simpa [List.append_assoc] using hpub.symm.trans eq)
            · have := congrArg List.length (hpub.symm.trans eq)
              simp only [List.length_append, List.length_cons, List.length_nil, r₀.property, in'.property, Position.bytes, LeanSVM.Sha256.u64ToBeBytes, *] at this
              omega
            · exact ne_paddedSeed_of_rSeed hgoodK.1 (by simpa [List.append_assoc] using hpub.symm.trans eq)
            · exact ne_paddedSeed_of_rSeed hgoodK.1 (by simpa [List.append_assoc] using hpub.symm.trans eq)
            · exact ne_paddedSeed_of_rSeed hgoodK.1 (by simpa [List.append_assoc] using hpub.symm.trans eq)
        have hspec := hspecPub hnotCtrl
        have hinHmacMem : ∃ row ∈ tr, row.input = ((k.skPrf.val ++ List.replicate 48 255).map (· ^^^ 0x36)) ++ (k.publicKey.seed.val ++ p.bytes ++ framed) := by
          apply hsegSub
          unfold Oracle.sfSign Oracle.hmac
          rw [inputs_bind]; apply List.mem_append_left
          rw [inputs_bind]; apply List.mem_append_left
          simp only [inputs, Query.audit, query, List.map_cons, List.map_nil, List.mem_singleton, List.append_assoc]; rfl
        have houtHmacMem : ∃ row ∈ tr, row.input = ((k.skPrf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++
            (evalHash (((k.skPrf.val ++ List.replicate 48 255).map (· ^^^ 0x36)) ++ (k.publicKey.seed.val ++ p.bytes ++ framed))).val :=
          ⟨firstRow, hfirstMem, hEq⟩
        have hr0Hmac : (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
            (k.publicKey.seed.val ++ p.bytes ++ framed)).read evalHash = r₀ := by
          simp [r₀, StatefulSecretKey.randomizer, Oracle.hmac, Shared.read_bind, Shared.read_map, Shared.read_query]
        have hnoSlHmac : ∀ (rand' : Option Node) (f' : Bytes),
            (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 0)
              ((rand'.getD k.publicKey.seed).val ++ f')).read evalHash ≠ r₀ := by
          intro rand' f' heq0
          have htr : truncate16 (evalHash (((k.skPrf.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++
              (evalHash (((k.skPrf.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++ ((rand'.getD k.publicKey.seed).val ++ f'))).val)) =
              truncate16 firstRow.output := by
            rw [hr0Eq]; simpa [Oracle.hmac, Shared.read_bind, Shared.read_map, Shared.read_query] using heq0
          have hinEq := trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs htr
          rw [hEq] at hinEq
          have h16 := congrArg (fun xs => xs[16]?) hinEq
          rw [hmac_outer_byte16, hmac_outer_byte16] at h16
          exact absurd h16 (by decide)
        have hmsgEq : ∀ (p' : Position) (b' : Bytes),
            (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
              (k.publicKey.seed.val ++ p'.bytes ++ b')).read evalHash = r₀ →
            p' = p ∧ b' = framed := by
          intro p' b' hh
          have hcat := hmac_eq_imp_msg_eq hgood.2.1 hgood.2.2 run k.skPrf 255
            (k.publicKey.seed.val ++ p.bytes ++ framed) (k.publicKey.seed.val ++ p'.bytes ++ b')
            hinHmacMem houtHmacMem (hh.trans hr0Hmac.symm)
          have hrest : p'.bytes ++ b' = p.bytes ++ framed := by
            rw [List.append_assoc, List.append_assoc] at hcat
            exact List.append_cancel_left hcat
          have hpLen : p'.bytes.length = 9 := by simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes]
          have hpLen2 : p.bytes.length = 9 := by simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes]
          obtain ⟨hpB, hbB⟩ := List.append_inj hrest (by omega)
          exact ⟨position_inj p' p hpB, hbB⟩
        rcases honestEdge_of_hmac255 hedge' with ⟨sfR, p', b', hpub⟩ | ⟨in', p', hpub⟩
        · rcases hspec.2.2.1 r₀ (sfR.val ++ p'.bytes ++ b') (by simpa [List.append_assoc] using hpub) with
            ⟨p'', b'', _, _, htail, hh, rfl⟩ | ⟨in'', p'', b'', _, _, htail, hinEq, hh, rfl⟩ | ⟨rand'', f'', _, _, _, hh, rfl⟩
          · obtain ⟨rfl, rfl⟩ := hmsgEq p'' b'' hh
            apply hnotInsp; rw [hpkEq, hinspect_iff]; left
            have hpub' : pubA = r₀.val ++ k.publicKey.seed.val ++ (sfR.val ++ p'.bytes ++ b') := by simpa [List.append_assoc] using hpub
            rw [hpub', htail]; simp [List.append_assoc]
          · obtain ⟨rfl, rfl⟩ := hmsgEq p'' b'' hh
            apply hnotInsp; rw [hpkEq, hinspect_iff]; right; left
            have hpub' : pubA = r₀.val ++ k.publicKey.seed.val ++ (sfR.val ++ p'.bytes ++ b') := by simpa [List.append_assoc] using hpub
            rw [hpub', htail, hinEq]; simp [List.append_assoc]
          · exact hnoSlHmac rand'' f'' hh
        · rcases hspec.2.2.1 r₀ (in'.val ++ p'.bytes) (by simpa [List.append_assoc] using hpub) with
            ⟨p'', b'', _, _, htail, hh, rfl⟩ | ⟨in'', p'', b'', _, _, htail, hinEq, hh, rfl⟩ | ⟨rand'', f'', _, _, _, hh, rfl⟩
          · obtain ⟨rfl, rfl⟩ := hmsgEq p'' b'' hh
            apply hnotInsp; rw [hpkEq, hinspect_iff]; left
            simpa [List.append_assoc] using hpub.trans (by rw [List.append_assoc, List.append_assoc, htail]; simp [List.append_assoc])
          · obtain ⟨rfl, rfl⟩ := hmsgEq p'' b'' hh
            apply hnotInsp; rw [hpkEq, hinspect_iff]; right; left
            rw [hpub, List.append_assoc, List.append_assoc, htail, hinEq]; simp [List.append_assoc]
          · exact hnoSlHmac rand'' f'' hh
      -- Helper 2: chain/prf node at `(ch, d)` with `ds'[ch] ≤ d ≤ 15`
      have hnotChain : ∀ (ch : Nat) (hch : ch < 32) (d : Nat), ds'[ch]'(by omega) ≤ d → d ≤ 15 →
          ((d = 0 ∧ firstRow.input = paddedSeed k.publicKey.seed ++
              addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 ch.toUInt32) ++ k.skSeed.val) ∨
           (0 < d ∧ ∃ prev : Node, firstRow.input = paddedSeed k.publicKey.seed ++
              addressBytes p (.chain ch.toUInt32 (d - 1).toUInt32) ++ prev.val)) →
          truncate16 firstRow.output =
            (Oracle.sfSecret (query .keygen) k p ch >>= fun v =>
              WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed p ch) 0 v d).read evalHash →
          False := by
        intro ch hch d hge hle hform hout
        have hvWalk : truncate16 firstRow.output =
            (WotsC.walk (Oracle.sfStep (query .verification) k.publicKey.seed p ch)
              (ds'[ch]'(by omega)) ((WotsC.chains k p 0 ds')[ch]'(by rw [hcl, hdsLen]; exact hch))
              (d - ds'[ch]'(by omega))).read evalHash := by
          rw [hout, sf_chains_getElem k p ds' 0 ch (by omega)]
          simp only [Nat.zero_add, Shared.read_bind]
          have hcomp := walk_compose_read .keygen .verification k.publicKey.seed p ch
            (ds'[ch]'(by omega)) (d - ds'[ch]'(by omega)) 0 ((Oracle.sfSecret (query .keygen) k p ch).read evalHash)
          simp only [Nat.zero_add, show ds'[ch]'(by omega) + (d - ds'[ch]'(by omega)) = d by omega] at hcomp
          exact hcomp.symm
        rcases hform with ⟨rfl, hEq⟩ | ⟨hdPos, prev, hEq⟩
        · have hedge' := honestEdge_of_sfAddr hgoodK (hEq ▸ hpkEq ▸ hedge)
          rcases hedge' with ⟨_, _, c', hrole, hchild⟩ | ⟨_, _, _, hrole, _⟩ | ⟨hrole, _⟩ | ⟨hrole | hrole, _⟩
          · have hcEq : ch.toUInt32 = c'.toUInt32 := (StatefulRole.prf.inj hrole).2.2
            rw [← hcEq] at hchild
            apply hnotInsp; rw [hpkEq, hinspect_iff]; right; right; right; left
            have hremPos : 0 < WotsC.remaining (ds'[ch]'(by omega)) := by unfold WotsC.remaining; omega
            have hmem := endpoints_step_mem .verification k.publicKey.seed p ds' (WotsC.chains k p 0 ds') 0
              (hcl 0 ds').symm ch (by omega) 0 hremPos
            simp only [Nat.zero_add, Nat.add_zero, WotsC.walk, Shared.read_pure] at hmem
            have hd0 : ds'[ch]'(by omega) = 0 := by omega
            rw [hd0] at hmem
            have hv0 : truncate16 firstRow.output = (WotsC.chains k p 0 ds')[ch]'(by rw [hcl, hdsLen]; exact hch) := by
              simpa [hd0, WotsC.walk, Shared.read_pure] using hvWalk
            rwa [hchild, hv0]
          · cases hrole
          · cases hrole
          · cases hrole
          · cases hrole
        · have hedge' := honestEdge_of_sfAddr hgoodK (hEq ▸ hpkEq ▸ hedge)
          rcases hedge' with ⟨_, _, _, hrole, _⟩ | ⟨c', j', hjPos, hrole, hchild⟩ | ⟨hrole, tips, htipsLen, hchild⟩ | ⟨hrole | hrole, _⟩
          · cases hrole
          · obtain ⟨hcEq, hsEq⟩ := StatefulRole.chain.inj hrole
            have hjEq : j'.toUInt32 = d.toUInt32 := by
              have h1 : j'.toUInt32 = (j' - 1).toUInt32 + 1 := by
                apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_add, UInt32.toNat_ofNat', show (1 : UInt32).toNat = 1 from rfl]
                have hjS : j' = (j' - 1) + 1 := by omega
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hjS]
              have h2 : d.toUInt32 = (d - 1).toUInt32 + 1 := by
                apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_add, UInt32.toNat_ofNat', show (1 : UInt32).toNat = 1 from rfl]
                have hdS : d = (d - 1) + 1 := by omega
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hdS]
              rw [h1, ← hsEq, ← h2]
            rw [← hcEq, hjEq] at hchild
            by_cases hd15 : d = 15
            · subst hd15
              exact hextraPub.1 p ch.toUInt32 (truncate16 firstRow.output) hchild
            · apply hnotInsp; rw [hpkEq, hinspect_iff]; right; right; right; left
              have hklt : d - ds'[ch]'(by omega) < WotsC.remaining (ds'[ch]'(by omega)) := by unfold WotsC.remaining; omega
              have hmem := endpoints_step_mem .verification k.publicKey.seed p ds' (WotsC.chains k p 0 ds') 0
                (hcl 0 ds').symm ch (by omega) (d - ds'[ch]'(by omega)) hklt
              simp only [Nat.zero_add, show ds'[ch]'(by omega) + (d - ds'[ch]'(by omega)) = d by omega] at hmem
              rwa [hchild, hvWalk]
          · have htips512 : (tips.flatMap Subtype.val).length = 512 := by
              have hfm : ∀ (ns : List Node), (ns.flatMap Subtype.val).length = ns.length * 16 := by
                intro ns; induction ns with
                | nil => rfl
                | cons n _ ih => rw [List.flatMap_cons, List.length_append, n.property, ih, List.length_cons]; omega
              rw [hfm, htipsLen]
            have hex := hextraPub.2.2.2.1 loc (tips.flatMap Subtype.val) hlocLeDepth hbounds.2.2.1 htips512 hchild
            apply hnotInsp; rw [hpkEq, hinspect_iff]; right; right; right; right; left
            rw [hchild, hex, htipsEq]
          · cases hrole
          · cases hrole
      -- Helper 3: FXMSS tree/leaf node at step `d < path.length`
      have hnotFxNode : ∀ (d : Nat) (hd : d < path.length) (u : Location),
          (u = Fxmss.child (Fxmss.ancestor loc (d + 1)) (if (Fxmss.ancestor loc d).index % 2 = 0 then 1 else 0) ∨
           u = Fxmss.ancestor loc d) →
          ((∃ tips : List Node, firstRow.input = paddedSeed k.publicKey.seed ++ addressBytes u.position .wotsPk ++ tips.flatMap Subtype.val) ∨
           (∃ l' r' : Node, firstRow.input = paddedSeed k.publicKey.seed ++ addressBytes u.position .tree ++ (l'.val ++ r'.val))) →
          truncate16 firstRow.output = (Oracle.fxValue (query .keygen) k u (k.layout.depth - u.depth)).read evalHash →
          False := by
        intro d hd u hu hform hout
        have hstep := opening_step_facts k k.layout.depth Fxmss.root loc path (by simp [Fxmss.root]) (by simp [Fxmss.root]) ho d hd
        obtain ⟨_, hparD, hancPar, hancI, hparI, hancChild, hpathD, hfoldD⟩ := hstep
        have huD : u.depth ≤ k.layout.depth := by
          rcases hu with rfl | rfl
          · simp only [Fxmss.child]; omega
          · omega
        have huI : u.index < 2 ^ u.depth := by
          rcases hu with rfl | rfl
          · split <;> simp only [Fxmss.child, Nat.pow_succ] <;> omega
          · exact hancI
        have hparOf : ∃ (par : Location) (r' : Node), (Fxmss.child par 0).position = u.position ∧
            pubA = paddedSeed k.publicKey.seed ++ addressBytes par.position .tree ++ ((truncate16 firstRow.output).val ++ r'.val) := by
          rcases hform with ⟨tips, hEq⟩ | ⟨l0, r0, hEq⟩
          · rcases honestEdge_of_sfAddr hgoodK (hEq ▸ hpkEq ▸ hedge) with
              ⟨_, _, _, hr, _⟩ | ⟨_, _, _, hr, _⟩ | ⟨hr, _⟩ | ⟨_, par, r', hpos, hchild⟩
            · cases hr
            · cases hr
            · cases hr
            · exact ⟨par, r', hpos, hchild⟩
          · rcases honestEdge_of_sfAddr hgoodK (hEq ▸ hpkEq ▸ hedge) with
              ⟨_, _, _, hr, _⟩ | ⟨_, _, _, hr, _⟩ | ⟨hr, _⟩ | ⟨_, par, r', hpos, hchild⟩
            · cases hr
            · cases hr
            · cases hr
            · exact ⟨par, r', hpos, hchild⟩
        obtain ⟨par, r', hposPar0, hchild⟩ := hparOf
        obtain ⟨loc', hloc'D, hloc'I, hparPos, hr'Eq⟩ := hextraPub.2.2.1 par.position (truncate16 firstRow.output) r' hchild
        -- Since `par.position = loc'.position` and `loc'.depth < 8`, `loc'.index < 2^8`,
        -- `(Fxmss.child loc' 0).position = (Fxmss.child par 0).position = u.position`!
        have hchPos : (Fxmss.child loc' 0).position = u.position := by
          rw [← hposPar0]
          have hh := congrArg Position.height hparPos
          have hi := congrArg Position.index hparPos
          simp only [Location.position, Fxmss.child, Position.mk.injEq] at hh hi ⊢
          constructor
          · have hparLt255 : par.depth < 255 := by
              have h1 := congrArg UInt8.toNat hh
              simp only [UInt8.toNat_ofNat'] at h1
              rw [hlay] at hloc'D
              rw [Nat.mod_eq_of_lt (by omega)] at h1
              exact Classical.byContradiction fun hge => by
                have h0 : 255 - par.depth = 0 := by omega
                rw [h0] at h1; simp at h1; omega
            have hsub : ∀ d : Nat, d < 255 → (255 - (d + 1)).toUInt8 = (255 - d).toUInt8 - 1 := by
              intro d hd
              apply UInt8.toNat_inj.mp
              have hle1 : (1 : UInt8) ≤ (255 - d).toUInt8 := by
                rw [UInt8.le_iff_toNat_le]
                simp only [UInt8.toNat_ofNat', show (1 : UInt8).toNat = 1 from rfl]
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [UInt8.toNat_sub_of_le _ _ hle1]
              simp only [UInt8.toNat_ofNat', show (1 : UInt8).toNat = 1 from rfl]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
            rw [hsub loc'.depth (by rw [hlay] at hloc'D; omega), hsub par.depth hparLt255, ← hh]
          · have hmul : ∀ idx : Nat, (idx * 2 + 0).toUInt64 = idx.toUInt64 * 2 := by
              intro idx; apply UInt64.toNat_inj.mp
              simp only [UInt64.toNat_mul, UInt64.toNat_ofNat', show (2 : UInt64).toNat = 2 from rfl, Nat.add_zero]
              rw [Nat.mul_mod]
            rw [hmul loc'.index, hmul par.index, ← hi]
        have hloc'ChD : (Fxmss.child loc' 0).depth ≤ 63 := by simp [Fxmss.child]; rw [hlay] at hloc'D; omega
        have hloc'ChI : (Fxmss.child loc' 0).index < 2 ^ (Fxmss.child loc' 0).depth := by
          simp only [Fxmss.child, Nat.pow_succ]; omega
        have huD63 : u.depth ≤ 63 := by rw [hlay] at huD; omega
        have hchEq : Fxmss.child loc' 0 = u :=
          location_eq_of_position_eq hloc'ChD huD63 hloc'ChI huI hchPos
        have huEven : u.index % 2 = 0 := by
          have := congrArg Location.index hchEq; simp only [Fxmss.child] at this; omega
        have hloc'Eq : loc' = Fxmss.ancestor loc (d + 1) := by
          rcases hu with rfl | rfl
          · by_cases hev : (Fxmss.ancestor loc d).index % 2 = 0
            · simp only [hev, ↓reduceIte, Fxmss.child] at huEven; omega
            · simp only [hev, ↓reduceIte] at hchEq
              cases h1 : loc'; cases h2 : Fxmss.ancestor loc (d + 1)
              rw [h1, h2] at hchEq
              simp only [Fxmss.child, Location.mk.injEq] at hchEq ⊢; exact ⟨by omega, by omega⟩
          · rw [hancChild] at hchEq huEven
            have hev : (Fxmss.ancestor loc d).index % 2 = 0 := by
              simp only [Fxmss.child] at huEven; omega
            rw [hev] at hchEq
            cases h1 : loc'; cases h2 : Fxmss.ancestor loc (d + 1)
            rw [h1, h2] at hchEq
            simp only [Fxmss.child, Location.mk.injEq] at hchEq ⊢; exact ⟨by omega, by omega⟩
        subst hloc'Eq
        have hmemPath : pubA ∈ inputs evalHash (rootFromPath (query .verification) k.publicKey.seed p (WotsC.publicLeaf k loc) path) := by
          change pubA ∈ inputs evalHash (rootFromPath (query .verification) k.publicKey.seed loc.position (WotsC.publicLeaf k loc) path)
          rw [rootFromPath_inputs_iff k.publicKey.seed path loc (WotsC.publicLeaf k loc)
            (by rw [hlay] at hlocLeDepth; omega) hbounds.2.2.1 (by have h1 := hopen.1; simp only [Fxmss.root] at h1; omega)]
          refine ⟨d, hd, ?_⟩
          rw [hchild, hparPos, hr'Eq, hout]
          have hsubD : k.layout.depth - (Fxmss.ancestor loc (d + 1)).depth - 1 = k.layout.depth - ((Fxmss.ancestor loc (d + 1)).depth + 1) := by omega
          rcases hu with rfl | rfl
          · by_cases hev : (Fxmss.ancestor loc d).index % 2 = 0
            · simp only [hev, ↓reduceIte, Fxmss.child] at huEven; omega
            · simp only [hev, ↓reduceIte] at hpathD ⊢
              have hanc1 : Fxmss.ancestor loc d = Fxmss.child (Fxmss.ancestor loc (d + 1)) 1 := by
                have hmod1 : (Fxmss.ancestor loc d).index % 2 = 1 := by omega
                rwa [hmod1] at hancChild
              have hancD : (Fxmss.ancestor loc d).depth = (Fxmss.ancestor loc (d + 1)).depth + 1 := hancPar
              rw [hfoldD, hancD, hanc1, ← hpathD]
          · have hev : (Fxmss.ancestor loc d).index % 2 = 0 := huEven
            simp only [hev, ↓reduceIte] at hpathD ⊢
            have hchildD : (Fxmss.child (Fxmss.ancestor loc (d + 1)) 1).depth = (Fxmss.ancestor loc (d + 1)).depth + 1 := rfl
            rw [hfoldD, ← hchildD, ← hpathD]
        apply hnotInsp; rw [hpkEq, hinspect_iff]; right; right; right; right; right; exact hmemPath
      -- Now prove both conjuncts!
      constructor
      · intro hvSig
        have hsigDec : sigNodes z.signature = r₀ :: WotsC.chains k p 0 ds' ++ path := by
          unfold sigNodes; rw [hdec]
        rw [hsigDec] at hvSig
        rcases List.mem_cons.mp hvSig with hvR | hvRest
        · have hr0Def : r₀ = truncate16 (evalHash (((k.skPrf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++
              (evalHash (((k.skPrf.val ++ List.replicate 48 255).map (· ^^^ 0x36)) ++ (k.publicKey.seed.val ++ p.bytes ++ framed))).val)) := by
            simp only [r₀, StatefulSecretKey.randomizer, List.append_assoc]
          have hinEq := trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs
            (hr0Def.symm.trans hvR.symm)
          exact hnotHmac255 hinEq.symm
        · rcases List.mem_append.mp hvRest with hvCh | hvPath
          · obtain ⟨ch, hch, hgetCh⟩ := List.mem_iff_getElem.mp hvCh
            have hch32 : ch < 32 := by rw [hcl, hdsLen] at hch; exact hch
            have hchEq := sf_chains_getElem k p ds' 0 ch (by omega)
            simp only [Nat.zero_add] at hchEq
            rw [hchEq] at hgetCh
            have hdLe15 : ds'[ch]'(by omega) ≤ 15 := hdsLe _ (List.getElem_mem _)
            cases hdCase : ds'[ch]'(by omega) with
            | zero =>
                rw [hdCase] at hgetCh
                have htr : truncate16 (evalHash (paddedSeed k.publicKey.seed ++
                    addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 ch.toUInt32) ++ k.skSeed.val)) =
                    truncate16 firstRow.output := by
                  simpa only [WotsC.walk, Shared.read_bind, Shared.read_pure, Oracle.sfSecret, Shared.read_map, Shared.read_query] using hgetCh
                have hinEq := trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs htr
                exact hnotChain ch hch32 0 (by omega) (by omega) (Or.inl ⟨rfl, hinEq.symm⟩) hgetCh.symm
            | succ d' =>
                rw [hdCase] at hgetCh
                have hwalkLast : ∀ (n : Nat) (v0 : Node),
                    (WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed p ch) 0 v0 (n + 1)).read evalHash =
                    truncate16 (evalHash (paddedSeed k.publicKey.seed ++ addressBytes p (.chain ch.toUInt32 n.toUInt32) ++
                      ((WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed p ch) 0 v0 n).read evalHash).val)) := by
                  intro n v0
                  have hcomp := walk_compose_read .keygen .keygen k.publicKey.seed p ch n 1 0 v0
                  simp only [Nat.zero_add] at hcomp
                  rw [← hcomp]
                  rw [WotsC.walk.eq_def]
                  simp only [Shared.read_bind]
                  rw [WotsC.walk.eq_def]
                  simp only [Shared.read_pure, Oracle.sfStep, chainHash]
                  rfl
                simp only [Shared.read_bind] at hgetCh
                rw [hwalkLast d'] at hgetCh
                have hinEq := trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs hgetCh
                exact hnotChain ch hch32 (d' + 1) (by omega) (by omega)
                  (Or.inr ⟨Nat.succ_pos _, _, hinEq.symm⟩)
                  (by simp only [Shared.read_bind]; rw [hwalkLast d']; exact hgetCh.symm)
          · obtain ⟨d, hd, hgetP⟩ := List.mem_iff_getElem.mp hvPath
            have hstep := opening_step_facts k k.layout.depth Fxmss.root loc path (by simp [Fxmss.root]) (by simp [Fxmss.root]) ho d hd
            let sib := Fxmss.child (Fxmss.ancestor loc (d + 1)) (if (Fxmss.ancestor loc d).index % 2 = 0 then 1 else 0)
            have hvalP : path[d]'hd = (Oracle.fxValue (query .keygen) k sib (k.layout.depth - sib.depth)).read evalHash := hstep.2.2.2.2.2.2.1
            rw [hvalP] at hgetP
            rcases fxValue_outer_hash k sib (k.layout.depth - sib.depth) with ⟨tips, houtH⟩ | ⟨l0, r0, houtH⟩
            · have hinEq := trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs (houtH.symm.trans hgetP)
              exact hnotFxNode d hd sib (Or.inl rfl) (Or.inl ⟨tips, hinEq.symm⟩) hgetP.symm
            · have hinEq := trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs (houtH.symm.trans hgetP)
              exact hnotFxNode d hd sib (Or.inl rfl) (Or.inr ⟨l0, r0, hinEq.symm⟩) hgetP.symm
      · intro hfirstInsp
        rw [hpkEq, hinspect_iff] at hfirstInsp
        rcases hfirstInsp with hm1 | hm2 | hgr | hep | hwots | hpath
        · obtain ⟨_, _, _, hlen41, _, _, _⟩ := honestEdge_of_rSeed hgoodK (by
            have h1 : firstRow.input = r₀.val ++ k.publicKey.seed.val ++ (k.publicKey.sfRoot.val ++ p.bytes ++ framed) := by
              simpa [List.append_assoc] using hm1
            exact h1 ▸ hpkEq ▸ hedge)
          have hlenP : p.bytes.length = 9 := by simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes]
          simp only [List.length_append, k.publicKey.sfRoot.property, hlenP] at hlen41
          omega
        · obtain ⟨pos', msg', j', _, htail, hvMsg, hchild⟩ :=
            honestEdge_of_rSeed hgoodK (by
              have h2 : firstRow.input = r₀.val ++ k.publicKey.seed.val ++
                  ((evalHash (r₀.val ++ k.publicKey.seed.val ++ k.publicKey.sfRoot.val ++ p.bytes ++ framed)).val ++ p.bytes) := by
                simpa [List.append_assoc] using hm2
              exact h2 ▸ hpkEq ▸ hedge)
          obtain ⟨in', htailEq⟩ := htail
          have hpEq : p = pos' := by
            have hdrop := congrArg (List.drop 32) htailEq
            rw [List.drop_left' (evalHash _).property, List.drop_left' in'.property] at hdrop
            exact position_inj p pos' hdrop
          subst hpEq
          obtain ⟨⟨r', in'', hmsgEq⟩, hleC⟩ := hextraPub.2.2.2.2 p msg' j' hchild
          have hmsgInEq : r'.val ++ k.publicKey.seed.val ++ in''.val ++ p.bytes = firstRow.input := by
            apply trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs
            change truncate16 (evalHash (r'.val ++ k.publicKey.seed.val ++ in''.val ++ p.bytes)) = truncate16 firstRow.output
            rw [← hmsgEq]; exact hvMsg.symm
          have hmsg0 : msg' = m₀ := by
            rw [hmsgEq, hmsgInEq, hm2]; exact hmInsp
          subst hmsg0
          have hjLe : j'.toNat ≤ c.toNat := hleC c ds' hg
          by_cases hjEq : j'.toNat = c.toNat
          · have hjC : j' = c := UInt16.toNat_inj.mp hjEq
            subst hjC
            apply hnotInsp; rw [hpkEq, hinspect_iff]; right; right; left; exact hchild
          · have hpgTrue : publicGrind pk z pubA = true := by
              rw [hpkEq, hchild]
              have hlt : j'.toNat < c.toNat := by omega
              have hjCast : j'.toNat.toUInt16 = j' := by simp
              rw [← hjCast]
              exact earlier_counter hdec hframe j'.toNat hlt
            rw [hnotGrind] at hpgTrue; cases hpgTrue
        · exact hfirstNc (Or.inl ⟨p, m₀, c, hpkEq ▸ hgr⟩)
        · obtain ⟨ch, hch, k', hk', hEq⟩ := endpoints_inputs_char .verification k.publicKey.seed p ds' (WotsC.chains k p 0 ds') 0
            firstRow.input (hcl 0 ds').symm hep
          simp only [Nat.zero_add] at hEq
          have hdLe15 : ds'[ch]'hch ≤ 15 := hdsLe _ (List.getElem_mem _)
          have hrem : ds'[ch]'hch + WotsC.remaining (ds'[ch]'hch) = 15 := by unfold WotsC.remaining; omega
          have hdNext : ds'[ch]'hch + k' + 1 ≤ 15 := by omega
          have hvNext : truncate16 firstRow.output =
              (Oracle.sfSecret (query .keygen) k p ch >>= fun v =>
                WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed p ch) 0 v (ds'[ch]'hch + k' + 1)).read evalHash := by
            rw [← hfirstOut, hEq]
            have hstep1 : truncate16 (evalHash (paddedSeed k.publicKey.seed ++
                addressBytes p (.chain ch.toUInt32 (ds'[ch]'hch + k').toUInt32) ++
                ((WotsC.walk (Oracle.sfStep (query .verification) k.publicKey.seed p ch) (ds'[ch]'hch)
                  ((WotsC.chains k p 0 ds')[ch]'(by rw [hcl]; exact hch)) k').read evalHash).val)) =
                (WotsC.walk (Oracle.sfStep (query .verification) k.publicKey.seed p ch) (ds'[ch]'hch)
                  ((WotsC.chains k p 0 ds')[ch]'(by rw [hcl]; exact hch)) (k' + 1)).read evalHash := by
              have hc := walk_compose_read .verification .verification k.publicKey.seed p ch k' 1 (ds'[ch]'hch)
                ((WotsC.chains k p 0 ds')[ch]'(by rw [hcl]; exact hch))
              rw [← hc]; rfl
            rw [hstep1, sf_chains_getElem k p ds' 0 ch hch]
            simp only [Nat.zero_add, Shared.read_bind]
            have hc2 := walk_compose_read .keygen .verification k.publicKey.seed p ch (ds'[ch]'hch) (k' + 1) 0
              ((Oracle.sfSecret (query .keygen) k p ch).read evalHash)
            simp only [Nat.zero_add, Nat.add_assoc] at hc2
            exact hc2
          exact hnotChain ch (by omega) (ds'[ch]'hch + k' + 1) (by omega) hdNext
            (Or.inr ⟨by omega, _, by simpa only [Nat.add_sub_cancel] using hEq⟩) hvNext
        · have hpathPos : 0 < path.length := by
            have h1 := hopen.1; simp only [Fxmss.root] at h1
            have h2 := hbounds.1
            omega
          have hanc0 : Fxmss.ancestor loc 0 = loc := by simp [Fxmss.ancestor]
          have hv0 : truncate16 firstRow.output = (Oracle.fxValue (query .keygen) k loc (k.layout.depth - loc.depth)).read evalHash := by
            rw [← hfirstOut, hwots, hleafEq]
            rw [fxValue_eq_value_local]
            have hleafVal : Fxmss.value k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed loc (k.layout.depth - loc.depth) =
                WotsC.publicLeaf k loc := by
              have hstep0 := opening_step_facts k k.layout.depth Fxmss.root loc path (by simp [Fxmss.root]) (by simp [Fxmss.root]) ho 0 hpathPos
              have hfp := hstep0.2.2.2.2.2.2.2
              simp only [List.take_zero, Fxmss.foldPath, pure, hanc0, fxValue_eq_value_local] at hfp
              exact hfp.symm
            exact hleafVal.symm
          exact hnotFxNode 0 hpathPos loc (Or.inr hanc0.symm) (Or.inl ⟨_, hwots⟩) hv0
        · change firstRow.input ∈ inputs evalHash (rootFromPath (query .verification) k.publicKey.seed loc.position (WotsC.publicLeaf k loc) path) at hpath
          rw [rootFromPath_inputs_iff k.publicKey.seed path loc (WotsC.publicLeaf k loc)
            (by rw [hlay] at hlocLeDepth; omega) hbounds.2.2.1 (by have h1 := hopen.1; simp only [Fxmss.root] at h1; omega)] at hpath
          obtain ⟨d, hd, hEq⟩ := hpath
          by_cases htop : d + 1 < path.length
          · have hstep1 := opening_step_facts k k.layout.depth Fxmss.root loc path (by simp [Fxmss.root]) (by simp [Fxmss.root]) ho (d + 1) htop
            have hfold1 := hstep1.2.2.2.2.2.2.2
            have hv1 : truncate16 firstRow.output =
                (Oracle.fxValue (query .keygen) k (Fxmss.ancestor loc (d + 1)) (k.layout.depth - (Fxmss.ancestor loc (d + 1)).depth)).read evalHash := by
              rw [← hfold1, ← hfirstOut, hEq]
              have htakeS : path.take (d + 1) = path.take d ++ [path[d]'hd] := List.take_succ_eq_append_getElem hd
              rw [htakeS, Fxmss.fold_append]
              have hparEq : (⟨(Fxmss.ancestor loc d).depth - 1, (Fxmss.ancestor loc d).index / 2⟩ : Location) = Fxmss.ancestor loc (d + 1) :=
                (ancestor_succ_local d loc).symm
              simp only [Fxmss.foldPath, pure, parentHash, List.length_take_of_le (Nat.le_of_lt hd)]
              by_cases hev : (Fxmss.ancestor loc d).index % 2 = 0
              · simp only [hev, ↓reduceIte]
                rw [hparEq]; rfl
              · simp only [hev, ↓reduceIte]
                rw [hparEq]; rfl
            by_cases hev : (Fxmss.ancestor loc d).index % 2 = 0
            · simp only [hev, ↓reduceIte] at hEq
              exact hnotFxNode (d + 1) htop (Fxmss.ancestor loc (d + 1)) (Or.inr rfl) (Or.inr ⟨_, _, hEq⟩) hv1
            · simp only [hev, ↓reduceIte] at hEq
              exact hnotFxNode (d + 1) htop (Fxmss.ancestor loc (d + 1)) (Or.inr rfl) (Or.inr ⟨_, _, hEq⟩) hv1
          · have hdLast : d + 1 = path.length := by omega
            have hrootEq : Fxmss.ancestor loc (d + 1) = Fxmss.root := by rw [hdLast]; exact hopen.2.1
            rw [hrootEq] at hEq
            by_cases hev : (Fxmss.ancestor loc d).index % 2 = 0
            · simp only [hev, ↓reduceIte] at hEq
              exact hfirstNc (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hpkEq ▸ hEq⟩))))
            · simp only [hev, ↓reduceIte] at hEq
              exact hfirstNc (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hpkEq ▸ hEq⟩))))

end Shrincs.Security.ROM.FirstHidden
