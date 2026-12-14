import Proofs.OriginStopChunks
import Proofs.WinningSeedQueries
import Proofs.JointStopChunkSplit

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Inputs whose outputs are control-flow-only (`grindInput`, `selection` outer,
    `.forsRoots`, top-level `.xmss` height 9) or public roots (`sfRoot` at
    `Fxmss.root .tree`). None of these is ever fed back as a `FromPast` node
    into a child private hash call. -/
def IsControlOrRootInput (seed : Node) (a : Bytes) : Prop :=
  (∃ pos msg j, a = grindInput seed pos msg j) ∨
  (∃ r inner : Bytes, r.length = 16 ∧ inner.length = 32 ∧
    a = r ++ seed.val ++ inner ++ [0, 0, 0, 0]) ∨
  (∃ (pos : Position) (kp : UInt32) (roots : List Node),
    a = paddedSeed seed ++ statelessAddressBytes pos (.forsRoots kp) ++ roots.flatMap Subtype.val) ∨
  (∃ (pos : Position) (j : UInt32) (l r : Node),
    a = paddedSeed seed ++ statelessAddressBytes pos (.xmss Params.xmssHeight.toUInt32 j) ++ (l.val ++ r.val)) ∨
  (∃ l r : Node,
    a = paddedSeed seed ++ addressBytes Fxmss.root.position .tree ++ (l.val ++ r.val))

private theorem grindInput_length (seed : Node) (pos : Position) (msg : Digest) (j : UInt16) :
    (grindInput seed pos msg j).length = 116 := by
  have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  have ha : ((addressBytes pos .grind).take 10).length = 10 := by
    have : (addressBytes pos .grind).length = 22 := rfl
    simp [List.length_take, this]
  unfold grindInput
  simp [hp, ha, msg.property]

private theorem paddedSeed_get16 (seed : Node) (tail : Bytes) :
    (paddedSeed seed ++ tail)[16]? = some 0 := by
  unfold paddedSeed
  rw [List.append_assoc, List.getElem?_append_right (by simp [seed.property])]
  simp [seed.property]

private theorem not_controlOrRoot_hmacOuter (seed prf : Node) (padByte : UInt8)
    (hpad : padByte = 0 ∨ padByte = 255) (inner : Digest) :
    ¬ IsControlOrRootInput seed
      (((prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x5c)) ++ inner.val) := by
  intro h
  have hlen : (((prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x5c)) ++ inner.val).length = 96 := by
    simp [prf.property, inner.property]
  have hget16 : (((prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x5c)) ++ inner.val)[16]? =
      some (padByte ^^^ 0x5c) := by
    rw [List.map_append, List.append_assoc,
      List.getElem?_append_right (by simp [prf.property])]
    simp [prf.property]
  rcases h with ⟨pos, msg, j, heq⟩ | ⟨r, inn, hr, hinn, heq⟩ |
    ⟨pos, kp, roots, heq⟩ | ⟨pos, j, l, r, heq⟩ | ⟨l, r, heq⟩
  · have := congrArg List.length heq; rw [hlen, grindInput_length] at this; omega
  · have := congrArg List.length heq; rw [hlen] at this; simp [hr, seed.property, hinn] at this
  · have := congrArg (fun xs => xs[16]?) heq
    rw [hget16, List.append_assoc, paddedSeed_get16] at this
    rcases hpad with rfl | rfl <;> exact absurd this (by decide)
  · have := congrArg (fun xs => xs[16]?) heq
    rw [hget16, List.append_assoc, paddedSeed_get16] at this
    rcases hpad with rfl | rfl <;> exact absurd this (by decide)
  · have := congrArg (fun xs => xs[16]?) heq
    rw [hget16, List.append_assoc, paddedSeed_get16] at this
    rcases hpad with rfl | rfl <;> exact absurd this (by decide)

private theorem not_controlOrRoot_short (seed : Node) (a : Bytes)
    (hlt : a.length < 86) (hne : a.length ≠ 68) :
    ¬ IsControlOrRootInput seed a := by
  intro h
  rcases h with ⟨pos, msg, j, heq⟩ | ⟨r, inn, hr, hinn, heq⟩ |
    ⟨pos, kp, roots, heq⟩ | ⟨pos, j, l, r, heq⟩ | ⟨l, r, heq⟩
  · have := congrArg List.length heq; rw [grindInput_length] at this; omega
  · have := congrArg List.length heq; simp [hr, seed.property, hinn] at this; omega
  · have := congrArg List.length heq
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes pos (.forsRoots kp)).length = 22 := rfl
    simp [hp, ha] at this; omega
  · have := congrArg List.length heq
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes pos (.xmss Params.xmssHeight.toUInt32 j)).length = 22 := rfl
    simp [hp, ha] at this; omega
  · have := congrArg List.length heq
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (addressBytes Fxmss.root.position .tree).length = 22 := rfl
    simp [hp, ha] at this; omega

private theorem packAddress_get0 (p : Position) (f : AddressFields) :
    (packAddress p f)[0]? = some p.height := by
  simp [packAddress, Position.bytes]

private theorem packAddress_get9 (p : Position) (f : AddressFields) :
    (packAddress p f)[9]? = some f.tag := by
  have hpb : p.bytes.length = 9 := by simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes]
  unfold packAddress
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega)]
  simp [hpb]

private theorem packAddress_get17 (p : Position) (f : AddressFields) :
    (packAddress p f)[17]? = some f.w2.toUInt8 := by
  have hpb : (p.bytes ++ [f.tag] ++ LeanSVM.Sha256.u32ToBeBytes f.w1).length = 14 := by
    simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes, LeanSVM.Sha256.u32ToBeBytes]
  unfold packAddress
  rw [List.append_assoc (p.bytes ++ [f.tag] ++ LeanSVM.Sha256.u32ToBeBytes f.w1)]
  rw [List.getElem?_append_right (by omega)]
  simp [LeanSVM.Sha256.u32ToBeBytes]

private theorem addressed_get_offset (seed : Node) (addr payload : Bytes) (k : Nat)
    (hk : k < addr.length) :
    (paddedSeed seed ++ addr ++ payload)[64 + k]? = addr[k]? := by
  have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  simp only [hp, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left hk]

private theorem not_controlOrRoot_addressed (seed : Node) (addr payload : Bytes)
    (haddr : addr.length = 22) (hlen : payload.length ≠ 30)
    (htag4 : addr[9]? ≠ some 4)
    (htag2 : addr[9]? = some 2 → addr[17]? ≠ some 9)
    (htag18 : addr[9]? = some 18 → addr[0]? ≠ some 255) :
    ¬ IsControlOrRootInput seed (paddedSeed seed ++ addr ++ payload) := by
  intro h
  have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  rcases h with ⟨pos, msg, j, heq⟩ | ⟨r, inn, hr, hinn, heq⟩ |
    ⟨pos, kp, roots, heq⟩ | ⟨pos, j, l, r, heq⟩ | ⟨l, r, heq⟩
  · have := congrArg List.length heq
    rw [grindInput_length] at this
    simp [hp, haddr] at this; omega
  · have := congrArg List.length heq
    simp [hp, haddr, hr, seed.property, hinn] at this; omega
  · have := congrArg (fun xs => xs[64 + 9]?) heq
    rw [addressed_get_offset seed addr payload 9 (by omega),
      addressed_get_offset seed _ _ 9 (by change 9 < 22; omega)] at this
    simp only [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at this
    exact htag4 this
  · have h9 := congrArg (fun xs => xs[64 + 9]?) heq
    rw [addressed_get_offset seed addr payload 9 (by omega),
      addressed_get_offset seed _ _ 9 (by change 9 < 22; omega)] at h9
    simp only [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h9
    have h17 := congrArg (fun xs => xs[64 + 17]?) heq
    rw [addressed_get_offset seed addr payload 17 (by omega),
      addressed_get_offset seed _ _ 17 (by change 17 < 22; omega)] at h17
    simp only [statelessAddressBytes, packAddress_get17, StatelessRole.fields] at h17
    exact htag2 h9 (by simpa [Params.xmssHeight] using h17)
  · have h9 := congrArg (fun xs => xs[64 + 9]?) heq
    rw [addressed_get_offset seed addr payload 9 (by omega),
      addressed_get_offset seed _ _ 9 (by change 9 < 22; omega)] at h9
    simp only [addressBytes, packAddress_get9, StatefulRole.fields] at h9
    have h0 := congrArg (fun xs => xs[64 + 0]?) heq
    rw [addressed_get_offset seed addr payload 0 (by omega),
      addressed_get_offset seed _ _ 0 (by change 0 < 22; omega)] at h0
    simp only [addressBytes, packAddress_get0] at h0
    exact htag18 h9 (by simpa [Fxmss.root, Location.position] using h0)

/-- Causal parent-to-child edge between a non-control/non-root private hash row
    (`parent`) and a later private hash input (`child`) that consumes
    `truncate16 parent.output` (or `parent.output` for `sfMsg1`/`sfMsg2`/`slSelInner`). -/
inductive HonestEdge (seed : Node) (parent : Bytes) (node : Node) (child : Bytes) : Prop where
  | grind (pos : Position) (msg : Digest) (j : UInt16)
      (hpar : ∃ (r : Node) (inner : Digest),
        parent = r.val ++ seed.val ++ inner.val ++ pos.bytes)
      (hnode : node = truncate16 msg)
      (hchild : child = grindInput seed pos msg j) :
      HonestEdge seed parent node child
  | slSelOuter (r : Node) (inner : Digest)
      (hpar : ∃ (prf : Node) (inner0 : Digest),
        parent = (((prf.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++ inner0.val))
      (hnode : node = r)
      (hchild : child = r.val ++ seed.val ++ inner.val ++ [0, 0, 0, 0]) :
      HonestEdge seed parent node child
  | forsRoots (pos : Position) (kp : UInt32) (roots : List Node)
      (hpar : ∃ (i : Nat) (l r : Node),
        parent = paddedSeed seed ++
          statelessAddressBytes pos (.forsTree kp Params.forsHeight.toUInt32 i.toUInt32) ++
          (l.val ++ r.val))
      (hchild : child = paddedSeed seed ++ statelessAddressBytes pos (.forsRoots kp) ++ roots.flatMap Subtype.val) :
      HonestEdge seed parent node child
  | sfChain (p : Position) (c j : Nat) (v : Node)
      (hpar : (j = 0 ∧ ∃ (shape depth : UInt8) (sk : Node),
          parent = paddedSeed seed ++ addressBytes p (.prf shape depth c.toUInt32) ++ sk.val) ∨
        (0 < j ∧ ∃ prev : Node,
          parent = paddedSeed seed ++ addressBytes p (.chain c.toUInt32 (j - 1).toUInt32) ++ prev.val))
      (hnode : node = v)
      (hchild : child = paddedSeed seed ++ addressBytes p (.chain c.toUInt32 j.toUInt32) ++ v.val) :
      HonestEdge seed parent node child
  | slChain (s : Stateless.Site) (c j : Nat) (v : Node)
      (hpar : (j = 0 ∧ ∃ sk : Node,
          parent = paddedSeed seed ++ statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 c.toUInt32) ++ sk.val) ∨
        (0 < j ∧ ∃ prev : Node,
          parent = paddedSeed seed ++ statelessAddressBytes s.position (.chain s.keypair.toUInt32 c.toUInt32 (j - 1).toUInt32) ++ prev.val))
      (hnode : node = v)
      (hchild : child = paddedSeed seed ++ statelessAddressBytes s.position (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32) ++ v.val) :
      HonestEdge seed parent node child
  | sfLeaf (p : Position) (tips : List Node)
      (htips : tips.length = 32)
      (hpar : ∃ prev : Node, parent = paddedSeed seed ++ addressBytes p (.chain 0 14) ++ prev.val)
      (hchild : child = paddedSeed seed ++ addressBytes p .wotsPk ++ tips.flatMap Subtype.val) :
      HonestEdge seed parent node child
  | slWotsPk (p : Position) (kp : Nat) (tips : List Node)
      (htips : tips.length = 35)
      (hpar : ∃ prev : Node,
        parent = paddedSeed seed ++ statelessAddressBytes p (.chain kp.toUInt32 0 14) ++ prev.val)
      (hchild : child = paddedSeed seed ++ statelessAddressBytes p (.wotsPk kp.toUInt32) ++ tips.flatMap Subtype.val) :
      HonestEdge seed parent node child
  | sfParent (p : Location) (l r : Node)
      (hpar : (∃ tips : List Node, tips.length = 32 ∧
          parent = paddedSeed seed ++ addressBytes (Fxmss.child p 0).position .wotsPk ++ tips.flatMap Subtype.val) ∨
        (∃ l0 r0 : Node,
          parent = paddedSeed seed ++ addressBytes (Fxmss.child p 0).position .tree ++ (l0.val ++ r0.val)))
      (hnode : node = l)
      (hchild : child = paddedSeed seed ++ addressBytes p.position .tree ++ (l.val ++ r.val)) :
      HonestEdge seed parent node child
  | slParent (p : Position) (h j : Nat) (l r : Node)
      (hpar : (h = 1 ∧ ∃ tips : List Node, tips.length = 35 ∧
          parent = paddedSeed seed ++ statelessAddressBytes p (.wotsPk (2 * j).toUInt32) ++ tips.flatMap Subtype.val) ∨
        (1 < h ∧ ∃ l0 r0 : Node,
          parent = paddedSeed seed ++ statelessAddressBytes p (.xmss (h - 1).toUInt32 (2 * j).toUInt32) ++ (l0.val ++ r0.val)))
      (hnode : node = l)
      (hchild : child = paddedSeed seed ++ statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32) ++ (l.val ++ r.val)) :
      HonestEdge seed parent node child
  | sfMsg1 (r sfRoot : Node) (p : Position) (bound : Bytes)
      (hpar : ∃ (prf : Node) (inner : Digest),
        parent = (((prf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner.val))
      (hnode : node = r)
      (hchild : child = r.val ++ seed.val ++ sfRoot.val ++ p.bytes ++ bound) :
      HonestEdge seed parent node child
  | sfMsg2 (r : Node) (inner : Digest) (p : Position)
      (hpar : ∃ (prf : Node) (inner0 : Digest),
        parent = (((prf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner0.val))
      (hnode : node = r)
      (hchild : child = r.val ++ seed.val ++ inner.val ++ p.bytes) :
      HonestEdge seed parent node child
  | forsLeaf (s : Stateless.Site) (i : Nat) (v : Node)
      (hpar : ∃ sk : Node,
        parent = paddedSeed seed ++ statelessAddressBytes s.position (.forsPrf s.keypair.toUInt32 i.toUInt32) ++ sk.val)
      (hnode : node = v)
      (hchild : child = paddedSeed seed ++ statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 0 i.toUInt32) ++ v.val) :
      HonestEdge seed parent node child
  | forsParent (s : Stateless.Site) (h i : Nat) (l r : Node)
      (hpar : (h = 1 ∧ ∃ v0 : Node,
          parent = paddedSeed seed ++ statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 0 (2 * i).toUInt32) ++ v0.val) ∨
        (1 < h ∧ ∃ l0 r0 : Node,
          parent = paddedSeed seed ++ statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 (h - 1).toUInt32 (2 * i).toUInt32) ++ (l0.val ++ r0.val)))
      (hnode : node = l)
      (hchild : child = paddedSeed seed ++ statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32) ++ (l.val ++ r.val)) :
      HonestEdge seed parent node child
  | slSelInner (r slRoot : Node) (framed : Bytes)
      (hpar : ∃ (prf : Node) (inner : Digest),
        parent = (((prf.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++ inner.val))
      (hnode : node = r)
      (hchild : child = r.val ++ seed.val ++ slRoot.val ++ framed) :
      HonestEdge seed parent node child

/-- A 16-byte node was produced as `truncate16` of an earlier non-control,
    non-root private oracle reply whose input satisfies `P`. -/
def FromPastWith (seed : Node) (past : Trace) (node : Node) (P : Bytes → Prop) : Prop :=
  ∃ j, ∃ hj : j < past.length, ordinary (past[j]'hj).phase = false ∧
    ¬ IsControlOrRootInput seed (past[j]'hj).input ∧
    truncate16 (past[j]'hj).output = node ∧
    P (past[j]'hj).input

/-- A 16-byte node was produced as `truncate16` of an earlier non-control,
    non-root private oracle reply. -/
abbrev FromPast (seed : Node) (past : Trace) (node : Node) : Prop :=
  FromPastWith seed past node (fun _ => True)

/-- A 32-byte digest was produced as an earlier non-control, non-root private
    oracle reply whose input satisfies `P`. -/
def FromPastDigestWith (seed : Node) (past : Trace) (d : Digest) (P : Bytes → Prop) : Prop :=
  ∃ j, ∃ hj : j < past.length, ordinary (past[j]'hj).phase = false ∧
    ¬ IsControlOrRootInput seed (past[j]'hj).input ∧
    (past[j]'hj).output = d ∧
    P (past[j]'hj).input

/-- A 32-byte digest was produced as an earlier non-control, non-root private
    oracle reply. -/
abbrev FromPastDigest (seed : Node) (past : Trace) (d : Digest) : Prop :=
  FromPastDigestWith seed past d (fun _ => True)

theorem FromPastWith.mono {seed : Node} {past extra : Trace} {node : Node} {P : Bytes → Prop}
    (h : FromPastWith seed past node P) : FromPastWith seed (past ++ extra) node P := by
  obtain ⟨j, hj, hpriv, hnc, hval, hp⟩ := h
  refine ⟨j, by simp; omega, ?_, ?_, ?_, ?_⟩
  · rwa [List.getElem_append_left hj]
  · rwa [List.getElem_append_left hj]
  · rwa [List.getElem_append_left hj]
  · rwa [List.getElem_append_left hj]

theorem FromPastWith.weaken {seed : Node} {past : Trace} {node : Node} {P Q : Bytes → Prop}
    (h : FromPastWith seed past node P) (impl : ∀ inp, P inp → Q inp) :
    FromPastWith seed past node Q := by
  obtain ⟨j, hj, hpriv, hnc, hval, hp⟩ := h
  exact ⟨j, hj, hpriv, hnc, hval, impl _ hp⟩

theorem FromPast.mono {seed : Node} {past extra : Trace} {node : Node}
    (h : FromPast seed past node) : FromPast seed (past ++ extra) node :=
  FromPastWith.mono h

theorem FromPastDigestWith.mono {seed : Node} {past extra : Trace} {d : Digest} {P : Bytes → Prop}
    (h : FromPastDigestWith seed past d P) : FromPastDigestWith seed (past ++ extra) d P := by
  obtain ⟨j, hj, hpriv, hnc, hval, hp⟩ := h
  refine ⟨j, by simp; omega, ?_, ?_, ?_, ?_⟩
  · rwa [List.getElem_append_left hj]
  · rwa [List.getElem_append_left hj]
  · rwa [List.getElem_append_left hj]
  · rwa [List.getElem_append_left hj]

theorem FromPastDigestWith.weaken {seed : Node} {past : Trace} {d : Digest} {P Q : Bytes → Prop}
    (h : FromPastDigestWith seed past d P) (impl : ∀ inp, P inp → Q inp) :
    FromPastDigestWith seed past d Q := by
  obtain ⟨j, hj, hpriv, hnc, hval, hp⟩ := h
  exact ⟨j, hj, hpriv, hnc, hval, impl _ hp⟩

theorem FromPastDigest.mono {seed : Node} {past extra : Trace} {d : Digest}
    (h : FromPastDigest seed past d) : FromPastDigest seed (past ++ extra) d :=
  FromPastDigestWith.mono h

theorem FromPastWith.last (seed : Node) (past : Trace) (role : Phase) (a : Bytes) (d : Digest)
    (priv : ordinary role = false) (hnc : ¬ IsControlOrRootInput seed a) {P : Bytes → Prop}
    (hp : P a) :
    FromPastWith seed (past ++ [⟨role, a, d⟩]) (truncate16 d) P := by
  refine ⟨past.length, by simp, ?_, ?_, ?_, ?_⟩
  · simp [priv]
  · simp [hnc]
  · simp
  · simp [hp]

theorem FromPast.last (seed : Node) (past : Trace) (role : Phase) (a : Bytes) (d : Digest)
    (priv : ordinary role = false) (hnc : ¬ IsControlOrRootInput seed a) :
    FromPast seed (past ++ [⟨role, a, d⟩]) (truncate16 d) :=
  FromPastWith.last seed past role a d priv hnc trivial

theorem FromPastDigestWith.last (seed : Node) (past : Trace) (role : Phase) (a : Bytes) (d : Digest)
    (priv : ordinary role = false) (hnc : ¬ IsControlOrRootInput seed a) {P : Bytes → Prop}
    (hp : P a) :
    FromPastDigestWith seed (past ++ [⟨role, a, d⟩]) d P := by
  refine ⟨past.length, by simp, ?_, ?_, ?_, ?_⟩
  · simp [priv]
  · simp [hnc]
  · simp
  · simp [hp]

theorem FromPastDigest.last (seed : Node) (past : Trace) (role : Phase) (a : Bytes) (d : Digest)
    (priv : ordinary role = false) (hnc : ¬ IsControlOrRootInput seed a) :
    FromPastDigest seed (past ++ [⟨role, a, d⟩]) d :=
  FromPastDigestWith.last seed past role a d priv hnc trivial

/-- Every private hash input in SHRINCS is backed either by `skSeed` (PRF),
    `skPrf` (HMAC inner/outer), or an aligned `stopChunks` slice matching an
    earlier non-control, non-root private oracle reply connected by `HonestEdge`. -/
def StopChunkBacked (skWord prfWord : Fin SeedRange) (seed : Node) (past : Trace) (a : Bytes) : Prop :=
  seedSkQueryMatch skWord a = true ∨
  seedPrfQueryMatch prfWord a = true ∨
  ∃ j, ∃ hj : j < past.length, ordinary (past[j]'hj).phase = false ∧
    ¬ IsControlOrRootInput seed (past[j]'hj).input ∧
    truncate16 (past[j]'hj).output ∈ stopChunks a ∧
    HonestEdge seed (past[j]'hj).input (truncate16 (past[j]'hj).output) a

theorem StopChunkBacked.of_fromPastWith {skWord prfWord : Fin SeedRange} {seed : Node}
    {past : Trace} {a : Bytes} {node : Node} {P : Bytes → Prop}
    (fp : FromPastWith seed past node P) (mem : node ∈ stopChunks a)
    (hedge : ∀ inp, P inp → HonestEdge seed inp node a) :
    StopChunkBacked skWord prfWord seed past a := by
  obtain ⟨j, hj, hpriv, hnc, hval, hp⟩ := fp
  exact Or.inr (Or.inr ⟨j, hj, hpriv, hnc, hval ▸ mem, hval ▸ hedge _ hp⟩)

theorem StopChunkBacked.of_fromPastDigestWith {skWord prfWord : Fin SeedRange} {seed : Node}
    {past : Trace} {a : Bytes} {d : Digest} {P : Bytes → Prop}
    (fp : FromPastDigestWith seed past d P) (mem : truncate16 d ∈ stopChunks a)
    (hedge : ∀ inp, P inp → HonestEdge seed inp (truncate16 d) a) :
    StopChunkBacked skWord prfWord seed past a := by
  obtain ⟨j, hj, hpriv, hnc, hval, hp⟩ := fp
  exact Or.inr (Or.inr ⟨j, hj, hpriv, hnc, hval ▸ mem, hval ▸ hedge _ hp⟩)

/-- A query program whose every private call is `StopChunkBacked` at its
    chronological prefix and whose every terminal `(value, trace)` satisfies `P`. -/
def _root_.Shrincs.Security.Shared.Query.ChunkBackedPost (skWord prfWord : Fin SeedRange)
    (seed : Node) (past : Trace) (P : α → Trace → Prop) : Query α → Prop
  | .done v => P v past
  | .ask role a next =>
      (ordinary role = false → StopChunkBacked skWord prfWord seed past a) ∧
      ∀ d, (next d).ChunkBackedPost skWord prfWord seed (past ++ [⟨role, a, d⟩]) P

theorem _root_.Shrincs.Security.Shared.Query.ChunkBackedPost.mono {skWord prfWord : Fin SeedRange}
    {seed : Node} {past : Trace} {P Q : α → Trace → Prop} {p : Query α}
    (hp : p.ChunkBackedPost skWord prfWord seed past P)
    (impl : ∀ v tr, P v tr → Q v tr) :
    p.ChunkBackedPost skWord prfWord seed past Q := by
  induction p generalizing past with
  | done v => exact impl v past hp
  | ask role a next ih =>
      exact ⟨hp.1, fun d => ih d (hp.2 d)⟩

theorem _root_.Shrincs.Security.Shared.Query.ChunkBackedPost.bind {skWord prfWord : Fin SeedRange}
    {seed : Node} {past : Trace} {P : α → Trace → Prop} {Q : β → Trace → Prop}
    {p : Query α} {f : α → Query β}
    (hp : p.ChunkBackedPost skWord prfWord seed past P)
    (hf : ∀ v tr, P v tr → (f v).ChunkBackedPost skWord prfWord seed tr Q) :
    (p >>= f).ChunkBackedPost skWord prfWord seed past Q := by
  induction p generalizing past with
  | done v => exact hf v past hp
  | ask role a next ih =>
      exact ⟨hp.1, fun d => ih d (hp.2 d)⟩

theorem _root_.Shrincs.Security.Shared.Query.ChunkBackedPost.of_ordOnly {skWord prfWord : Fin SeedRange}
    {seed : Node} {past : Trace} {p : Query α} (ord : OrdOnly p) :
    p.ChunkBackedPost skWord prfWord seed past (fun _ _ => True) := by
  induction ord generalizing past with
  | done _ => trivial
  | ask hord _ ih =>
      refine ⟨fun hpriv => by simp [hord] at hpriv, fun d => ih d⟩

theorem _root_.Shrincs.Security.Shared.Query.ChunkBackedPost.ask_priv {skWord prfWord : Fin SeedRange}
    {seed : Node} {past : Trace} {role : Phase} {a : Bytes}
    (priv : ordinary role = false)
    (hnc : ¬ IsControlOrRootInput seed a)
    (backed : StopChunkBacked skWord prfWord seed past a) :
    (query role a).ChunkBackedPost skWord prfWord seed past
      (fun d tr => FromPastDigest seed tr d ∧ FromPast seed tr (truncate16 d) ∧
        ∃ extra, tr = past ++ extra) := by
  refine ⟨fun _ => backed, fun d => ?_⟩
  exact ⟨FromPastDigest.last seed past role a d priv hnc,
    FromPast.last seed past role a d priv hnc, ⟨[⟨role, a, d⟩], rfl⟩⟩

theorem _root_.Shrincs.Security.Shared.Query.ChunkBackedPost.ask_priv_prefix {skWord prfWord : Fin SeedRange}
    {seed : Node} {past : Trace} {role : Phase} {a : Bytes} {P : Digest → Trace → Prop}
    (backed : StopChunkBacked skWord prfWord seed past a)
    (post : ∀ d, P d (past ++ [⟨role, a, d⟩])) :
    (query role a).ChunkBackedPost skWord prfWord seed past P :=
  ⟨fun _ => backed, post⟩

/-! ### Helper chunk-membership lemmas for concrete byte layouts -/

private theorem mem_stopChunks_head (node : Node) (tail : Bytes) :
    node ∈ stopChunks (node.val ++ tail) := by
  apply mem_stopChunks_of_offset _ _ 0 (Or.inl (by decide))
  simp [node.property]

private theorem mem_stopChunks_at86 (pre : Bytes) (node : Node) (tail : Bytes)
    (hpre : pre.length = 86) :
    node ∈ stopChunks (pre ++ node.val ++ tail) := by
  apply mem_stopChunks_of_offset _ _ (86 + 16 * 0) (Or.inr ⟨0, by omega, rfl⟩)
  simpa using addressed_node_first pre node tail hpre

private theorem mem_stopChunks_at86_list (pre : Bytes) (nodes : List Node)
    (hpre : pre.length = 86) (hnonempty : 0 < nodes.length) :
    nodes[0] ∈ stopChunks (pre ++ nodes.flatMap Subtype.val) := by
  cases nodes with
  | nil => simp at hnonempty
  | cons hd tl =>
      simp only [List.flatMap_cons, List.getElem_cons_zero, ← List.append_assoc]
      exact mem_stopChunks_at86 pre hd (tl.flatMap Subtype.val) hpre

private theorem mem_stopChunks_grind (seed : Node) (p : Position) (d : Digest) (c : UInt16) :
    truncate16 d ∈ stopChunks (grindInput seed p d c) := by
  apply mem_stopChunks_of_offset _ _ 74 (Or.inl (by decide))
  have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  have ha : ((addressBytes p .grind).take 10).length = 10 := by
    have : (addressBytes p .grind).length = 22 := rfl
    simp [List.length_take, this]
  have hpre : (paddedSeed seed ++ (addressBytes p .grind).take 10).length = 74 := by
    simp [hp, ha]
  unfold grindInput
  have hrew : paddedSeed seed ++ (addressBytes p .grind).take 10 ++ d.val ++
      List.replicate 8 (0 : UInt8) ++ [(c >>> 8).toUInt8, c.toUInt8] =
      (paddedSeed seed ++ (addressBytes p .grind).take 10) ++
        (d.val ++ List.replicate 8 (0 : UInt8) ++ [(c >>> 8).toUInt8, c.toUInt8]) := by
    simp [List.append_assoc]
  rw [hrew, show 74 = (paddedSeed seed ++ (addressBytes p .grind).take 10).length by exact hpre.symm]
  rw [List.drop_left]
  rw [List.append_assoc d.val, List.take_append_of_le_length (by simp [d.property])]
  rfl

private theorem seedSkQueryMatch_addressed (skWord : Fin SeedRange) (pre : Bytes)
    (hpre : pre.length = 86) :
    seedSkQueryMatch skWord (pre ++ (seedNode skWord).val) = true := by
  unfold seedSkQueryMatch
  rw [show 86 = pre.length by exact hpre.symm, List.drop_left]
  simp [List.take_of_length_le, (seedNode skWord).property]

private theorem seedPrfQueryMatch_inner (prfWord : Fin SeedRange)
    (padByte : UInt8) (hpad : padByte = 0 ∨ padByte = 255)
    (payload : Bytes) (hmin : 25 ≤ payload.length) :
    seedPrfQueryMatch prfWord
      (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x36) ++ payload) = true := by
  have hlen : 89 ≤ (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x36) ++ payload).length := by
    simp [(seedNode prfWord).property]; omega
  have his : isHmacInnerPad
      (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x36) ++ payload) = true := by
    rcases hpad with rfl | rfl
    · unfold isHmacInnerPad; rw [sl_hmac_inner_pad]; decide
    · unfold isHmacInnerPad; rw [sf_hmac_inner_pad]; decide
  simp only [seedPrfQueryMatch, hlen, his, and_self, ite_true]
  rw [List.map_append, List.append_assoc, List.take_left' (by simp [(seedNode prfWord).property])]
  exact decide_eq_true rfl

private theorem seedPrfQueryMatch_outer (prfWord : Fin SeedRange)
    (padByte : UInt8) (hpad : padByte = 0 ∨ padByte = 255)
    (inner : Digest) :
    seedPrfQueryMatch prfWord
      (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x5c) ++ inner.val) = true := by
  have hlen : (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x5c) ++ inner.val).length = 96 := by
    simp [(seedNode prfWord).property, inner.property]
  have hnotInner : isHmacInnerPad
      (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x5c) ++ inner.val) = false := by
    rcases hpad with rfl | rfl
    · unfold isHmacInnerPad; rw [sl_hmac_outer_pad]; decide
    · unfold isHmacInnerPad; rw [sf_hmac_outer_pad]; decide
  have his : isHmacOuterPad
      (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x5c) ++ inner.val) = true := by
    rcases hpad with rfl | rfl
    · unfold isHmacOuterPad; rw [sl_hmac_outer_pad]; decide
    · unfold isHmacOuterPad; rw [sf_hmac_outer_pad]; decide
  have htake : (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x5c) ++ inner.val).take 16 =
      (seedNode prfWord).val.map (· ^^^ 0x5c) := by
    rw [List.map_append, List.append_assoc, List.take_left' (by simp [(seedNode prfWord).property])]
  simp only [seedPrfQueryMatch, hnotInner, Bool.false_eq_true, and_false, ite_false,
    hlen, his, and_self, ite_true, htake, decide_true]

/-! ### Oracle component proofs -/

private theorem hmac_chunkBacked (skWord prfWord : Fin SeedRange) (seed : Node)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (padByte : UInt8) (hpad : padByte = 0 ∨ padByte = 255)
    (payload : Bytes) (hmin : 25 ≤ payload.length) :
    (Oracle.hmac (query role) ((seedNode prfWord).val ++ List.replicate 48 padByte) payload).ChunkBackedPost
      skWord prfWord seed past (fun node tr =>
        FromPastWith seed tr node (fun inp => ∃ (prf : Node) (inner : Digest),
          inp = (((prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x5c)) ++ inner.val)) ∧
        ∃ extra, tr = past ++ extra) := by
  unfold Oracle.hmac
  simp only [query, Bind.bind, Functor.map, Query.bind]
  refine ⟨fun _ => Or.inr (Or.inl (seedPrfQueryMatch_inner prfWord padByte hpad payload hmin)),
    fun inner => ?_⟩
  dsimp only
  refine ⟨fun _ => Or.inr (Or.inl (seedPrfQueryMatch_outer prfWord padByte hpad inner)),
    fun outer => ?_⟩
  exact ⟨FromPastWith.last seed _ role _ outer priv
      (not_controlOrRoot_hmacOuter seed (seedNode prfWord) padByte hpad inner)
      ⟨seedNode prfWord, inner, rfl⟩,
    ⟨[_, _], by rw [List.append_assoc]; rfl⟩⟩

private theorem sfSecret_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (k : StatefulSecretKey) (hsk : k.skSeed = seedNode skWord) (p : Position) (c : Nat) :
    (Oracle.sfSecret (query role) k p c).ChunkBackedPost skWord prfWord k.publicKey.seed past
      (fun node tr => FromPastWith k.publicKey.seed tr node (fun inp =>
        ∃ (shape depth : UInt8) (sk : Node),
          inp = paddedSeed k.publicKey.seed ++ addressBytes p (.prf shape depth c.toUInt32) ++ sk.val) ∧
        ∃ extra, tr = past ++ extra) := by
  unfold Oracle.sfSecret
  have hpre : (paddedSeed k.publicKey.seed ++
      addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32)).length = 86 := by
    have hp : (paddedSeed k.publicKey.seed).length = 64 := by
      simp [paddedSeed, k.publicKey.seed.property]
    have ha : (addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  have hnc : ¬ IsControlOrRootInput k.publicKey.seed
      (paddedSeed k.publicKey.seed ++
        addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32) ++ k.skSeed.val) :=
    not_controlOrRoot_addressed _ _ _ rfl (by simp [k.skSeed.property])
      (by simp [addressBytes, packAddress_get9, StatefulRole.fields])
      (fun h => by simp [addressBytes, packAddress_get9, StatefulRole.fields] at h)
      (fun h => by simp [addressBytes, packAddress_get9, StatefulRole.fields] at h)
  refine ⟨fun _ => Or.inl (by rw [hsk]; exact seedSkQueryMatch_addressed skWord _ hpre),
    fun d => ⟨FromPastWith.last k.publicKey.seed _ role _ d priv hnc
      ⟨k.layout.shape.tag, k.layout.depth.toUInt8, k.skSeed, rfl⟩, ⟨[_], rfl⟩⟩⟩

private theorem slSecret_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (s : Stateless.Site) (c : Nat) :
    (Oracle.slSecret (query role) seed (seedNode skWord) s c).ChunkBackedPost skWord prfWord seed past
      (fun node tr => FromPastWith seed tr node (fun inp =>
        ∃ sk : Node,
          inp = paddedSeed seed ++ statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 c.toUInt32) ++ sk.val) ∧
        ∃ extra, tr = past ++ extra) := by
  unfold Oracle.slSecret Oracle.tweak
  have hpre : (paddedSeed seed ++
      statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 c.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 c.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  have hnc : ¬ IsControlOrRootInput seed
      (paddedSeed seed ++ statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 c.toUInt32) ++
        (seedNode skWord).val) :=
    not_controlOrRoot_addressed _ _ _ rfl (by simp [(seedNode skWord).property])
      (by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields])
      (fun h => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h)
      (fun h => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h)
  refine ⟨fun _ => Or.inl (seedSkQueryMatch_addressed skWord _ hpre),
    fun d => ⟨FromPastWith.last seed _ role _ d priv hnc ⟨seedNode skWord, rfl⟩, ⟨[_], rfl⟩⟩⟩

private def sfChainPred (seed : Node) (p : Position) (c : Nat) : Nat → Bytes → Prop
  | 0, inp => ∃ (shape depth : UInt8) (sk : Node),
      inp = paddedSeed seed ++ addressBytes p (.prf shape depth c.toUInt32) ++ sk.val
  | j + 1, inp => ∃ prev : Node,
      inp = paddedSeed seed ++ addressBytes p (.chain c.toUInt32 j.toUInt32) ++ prev.val

private def slChainPred (seed : Node) (s : Stateless.Site) (c : Nat) : Nat → Bytes → Prop
  | 0, inp => ∃ sk : Node,
      inp = paddedSeed seed ++ statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 c.toUInt32) ++ sk.val
  | j + 1, inp => ∃ prev : Node,
      inp = paddedSeed seed ++ statelessAddressBytes s.position (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32) ++ prev.val

private theorem sfStep_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (p : Position) (c j : Nat) (v : Node)
    (fv : FromPastWith seed past v (sfChainPred seed p c j)) :
    (Oracle.sfStep (query role) seed p c j v).ChunkBackedPost skWord prfWord seed past
      (fun node tr => FromPastWith seed tr node (sfChainPred seed p c (j + 1)) ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.sfStep chainHash
  have hpre : (paddedSeed seed ++ addressBytes p (.chain c.toUInt32 j.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (addressBytes p (.chain c.toUInt32 j.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  have hnc : ¬ IsControlOrRootInput seed
      (paddedSeed seed ++ addressBytes p (.chain c.toUInt32 j.toUInt32) ++ v.val) :=
    not_controlOrRoot_addressed _ _ _ rfl (by simp [v.property])
      (by simp [addressBytes, packAddress_get9, StatefulRole.fields])
      (fun h => by simp [addressBytes, packAddress_get9, StatefulRole.fields] at h)
      (fun h => by simp [addressBytes, packAddress_get9, StatefulRole.fields] at h)
  refine ⟨fun _ => StopChunkBacked.of_fromPastWith fv (by
      simpa using mem_stopChunks_at86 _ v [] hpre) (fun _ hp => by
        refine .sfChain p c j v ?_ rfl rfl
        cases j with
        | zero => exact Or.inl ⟨rfl, hp⟩
        | succ j' => exact Or.inr ⟨Nat.succ_pos j', hp⟩),
    fun d => ⟨FromPastWith.last seed _ role _ d priv hnc ⟨v, rfl⟩, ⟨[_], rfl⟩⟩⟩

private theorem slStep_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (s : Stateless.Site) (c j : Nat) (v : Node)
    (fv : FromPastWith seed past v (slChainPred seed s c j)) :
    (Oracle.slStep (query role) seed s c j v).ChunkBackedPost skWord prfWord seed past
      (fun node tr => FromPastWith seed tr node (slChainPred seed s c (j + 1)) ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.slStep Oracle.tweak
  have hpre : (paddedSeed seed ++
      statelessAddressBytes s.position (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes s.position (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  have hnc : ¬ IsControlOrRootInput seed
      (paddedSeed seed ++ statelessAddressBytes s.position (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32) ++ v.val) :=
    not_controlOrRoot_addressed _ _ _ rfl (by simp [v.property])
      (by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields])
      (fun h => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h)
      (fun h => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h)
  refine ⟨fun _ => StopChunkBacked.of_fromPastWith fv (by
      simpa using mem_stopChunks_at86 _ v [] hpre) (fun _ hp => by
        refine .slChain s c j v ?_ rfl rfl
        cases j with
        | zero => exact Or.inl ⟨rfl, hp⟩
        | succ j' => exact Or.inr ⟨Nat.succ_pos j', hp⟩),
    fun d => ⟨FromPastWith.last seed _ role _ d priv hnc ⟨v, rfl⟩, ⟨[_], rfl⟩⟩⟩

private theorem walk_chunkBacked (skWord prfWord : Fin SeedRange) (seed : Node)
    (P : Nat → Bytes → Prop)
    {step : Nat → Node → Query Node}
    (hstep : ∀ past j v, FromPastWith seed past v (P j) →
      (step j v).ChunkBackedPost skWord prfWord seed past
        (fun node tr => FromPastWith seed tr node (P (j + 1)) ∧ ∃ extra, tr = past ++ extra)) :
    ∀ (steps start : Nat) (past : Trace) (v : Node), FromPastWith seed past v (P start) →
      (WotsC.walk step start v steps).ChunkBackedPost skWord prfWord seed past
        (fun node tr => FromPastWith seed tr node (P (start + steps)) ∧ ∃ extra, tr = past ++ extra)
  | 0, start, past, v, fv => ⟨fv, ⟨[], by simp⟩⟩
  | n + 1, start, past, v, fv => by
      simp only [WotsC.walk]
      apply (hstep past start v fv).bind
      intro v' tr' ⟨fv', extra1, htr1⟩
      apply (walk_chunkBacked skWord prfWord seed P hstep n (start + 1) tr' v' fv').mono
      intro node tr'' ⟨fnode, extra2, htr2⟩
      refine ⟨?_, ⟨extra1 ++ extra2, by rw [htr2, htr1, List.append_assoc]⟩⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using fnode

private theorem mapM_fromPast (skWord prfWord : Fin SeedRange) (seed : Node)
    (P : Nat → Bytes → Prop)
    {f : Nat → Query Node}
    (hf : ∀ x past, (f x).ChunkBackedPost skWord prfWord seed past
      (fun node tr => FromPastWith seed tr node (P x) ∧ ∃ extra, tr = past ++ extra)) :
    ∀ (xs : List Nat) (past : Trace),
      (xs.mapM f).ChunkBackedPost skWord prfWord seed past
        (fun nodes tr => nodes.length = xs.length ∧
          (∀ k (hk : k < nodes.length) (hb : k < xs.length), FromPastWith seed tr (nodes[k]'hk) (P (xs[k]'hb))) ∧
          ∃ extra, tr = past ++ extra)
  | [], past => ⟨rfl, fun k hk _ => by simp at hk, ⟨[], by simp⟩⟩
  | x :: xs, past => by
      simp only [List.mapM_cons]
      apply (hf x past).bind
      intro v tr1 ⟨fv, extra1, htr1⟩
      apply (mapM_fromPast skWord prfWord seed P hf xs tr1).bind
      intro vs tr2 ⟨hlen, fvs, extra2, htr2⟩
      refine ⟨by simp [hlen], ?_, ⟨extra1 ++ extra2, by rw [htr2, htr1, List.append_assoc]⟩⟩
      intro k hk hb
      cases k with
      | zero => rw [htr2]; exact fv.mono
      | succ k' => exact fvs k' (by simp at hk; omega) (by simp at hb; omega)

private theorem chains_chunkBacked (skWord prfWord : Fin SeedRange) (seed : Node)
    (P : Nat → Nat → Bytes → Prop)
    {secret : Nat → Query Node} {step : Nat → Nat → Node → Query Node}
    (hsec : ∀ c past, (secret c).ChunkBackedPost skWord prfWord seed past
      (fun node tr => FromPastWith seed tr node (P c 0) ∧ ∃ extra, tr = past ++ extra))
    (hstep : ∀ c j past v, FromPastWith seed past v (P c j) →
      (step c j v).ChunkBackedPost skWord prfWord seed past
        (fun node tr => FromPastWith seed tr node (P c (j + 1)) ∧ ∃ extra, tr = past ++ extra)) :
    ∀ (ds : List Nat) (c : Nat) (past : Trace),
      (Oracle.chains secret step c ds).ChunkBackedPost skWord prfWord seed past
        (fun nodes tr => nodes.length = ds.length ∧
          (∀ k (hk : k < nodes.length) (hb : k < ds.length),
            FromPastWith seed tr (nodes[k]'hk) (P (c + k) (ds[k]'hb))) ∧
          ∃ extra, tr = past ++ extra)
  | [], _, past => ⟨rfl, fun k hk _ => by simp at hk, ⟨[], by simp⟩⟩
  | d :: ds, c, past => by
      simp only [Oracle.chains]
      apply (hsec c past).bind
      intro v0 tr0 ⟨fv0, e0, ht0⟩
      apply (walk_chunkBacked skWord prfWord seed (P c) (fun p j v fv => hstep c j p v fv) d 0 tr0 v0 fv0).bind
      intro v tr1 ⟨fv, e1, ht1⟩
      apply (chains_chunkBacked skWord prfWord seed P hsec hstep ds (c + 1) tr1).bind
      intro vs tr2 ⟨hlen, fvs, e2, ht2⟩
      refine ⟨by simp [hlen], ?_, ⟨e0 ++ e1 ++ e2, by rw [ht2, ht1, ht0]; simp [List.append_assoc]⟩⟩
      intro k hk hb
      cases k with
      | zero =>
          rw [ht2]
          simpa using fv.mono
      | succ k' =>
          have h := fvs k' (by simp at hk; omega) (by simp at hb; omega)
          have hadd : (c + 1) + k' = c + (k' + 1) := by omega
          rw [← hadd]
          simpa [Nat.add_assoc] using h

private theorem endpoints_chunkBacked (skWord prfWord : Fin SeedRange) (seed : Node)
    (P : Nat → Nat → Bytes → Prop)
    {step : Nat → Nat → Node → Query Node}
    (hstep : ∀ c j past v, FromPastWith seed past v (P c j) →
      (step c j v).ChunkBackedPost skWord prfWord seed past
        (fun node tr => FromPastWith seed tr node (P c (j + 1)) ∧ ∃ extra, tr = past ++ extra)) :
    ∀ (ds : List Nat) (vs : List Node) (c : Nat) (past : Trace),
      (∀ d ∈ ds, d ≤ 15) →
      (∀ k (hk : k < min ds.length vs.length),
        FromPastWith seed past (vs[k]'(by omega)) (P (c + k) (ds[k]'(by omega)))) →
      (WotsC.endpoints step c ds vs).ChunkBackedPost skWord prfWord seed past
        (fun nodes tr => nodes.length = min ds.length vs.length ∧
          (∀ k (hk : k < nodes.length), FromPastWith seed tr (nodes[k]'hk) (P (c + k) 15)) ∧
          ∃ extra, tr = past ++ extra)
  | [], _, _, past, _, _ => ⟨by simp, fun k hk => by simp at hk, ⟨[], by simp⟩⟩
  | _ :: _, [], _, past, _, _ => ⟨by simp, fun k hk => by simp at hk, ⟨[], by simp⟩⟩
  | d :: ds, v :: vs, c, past, hdle, fvs => by
      simp only [WotsC.endpoints]
      have fv : FromPastWith seed past v (P c d) := fvs 0 (by simp)
      apply (walk_chunkBacked skWord prfWord seed (P c)
        (fun p j u fu => hstep c j p u fu) (WotsC.remaining d) d past v fv).bind
      intro tip tr1 ⟨ftip, e1, ht1⟩
      have hd15 : d ≤ 15 := hdle d List.mem_cons_self
      have hrem : d + WotsC.remaining d = 15 := by unfold WotsC.remaining; omega
      have ftip15 : FromPastWith seed tr1 tip (P c 15) := by rwa [hrem] at ftip
      have fvs' : ∀ k (hk : k < min ds.length vs.length),
          FromPastWith seed tr1 (vs[k]'(by omega)) (P ((c + 1) + k) (ds[k]'(by omega))) := by
        intro k hk
        rw [ht1]
        have h := fvs (k + 1) (by simp at hk ⊢; omega)
        have hadd : (c + 1) + k = c + (k + 1) := by omega
        rw [hadd]
        exact h.mono
      apply (endpoints_chunkBacked skWord prfWord seed P hstep ds vs (c + 1) tr1
        (fun d' hd' => hdle d' (List.mem_cons_of_mem _ hd')) fvs').bind
      intro rest tr2 ⟨hlen, frest, e2, ht2⟩
      refine ⟨by simp [hlen], ?_, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
      intro k hk
      cases k with
      | zero => rw [ht2]; exact ftip15.mono
      | succ k' =>
          have h := frest k' (by simp at hk; omega)
          have hadd : (c + 1) + k' = c + (k' + 1) := by omega
          rw [← hadd]
          exact h

private theorem flatMap_nodes_length (ns : List Node) :
    (ns.flatMap Subtype.val).length = ns.length * 16 := by
  induction ns with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, x.property, ih, List.length_cons]
      omega

private def sfFxPred (seed : Node) (p : Location) : Bytes → Prop := fun inp =>
  (∃ tips : List Node, tips.length = 32 ∧
    inp = paddedSeed seed ++ addressBytes p.position .wotsPk ++ tips.flatMap Subtype.val) ∨
  (∃ l0 r0 : Node,
    inp = paddedSeed seed ++ addressBytes p.position .tree ++ (l0.val ++ r0.val))

private def slXmssAtPred (seed : Node) (p : Position) : Nat → Nat → Bytes → Prop
  | 0, j, inp => ∃ tips : List Node, tips.length = 35 ∧
      inp = paddedSeed seed ++ statelessAddressBytes p (.wotsPk j.toUInt32) ++ tips.flatMap Subtype.val
  | h + 1, j, inp => ∃ l0 r0 : Node,
      inp = paddedSeed seed ++ statelessAddressBytes p (.xmss (h + 1).toUInt32 j.toUInt32) ++ (l0.val ++ r0.val)

private theorem sfLeaf_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (k : StatefulSecretKey) (hsk : k.skSeed = seedNode skWord) (loc : Location) :
    (Oracle.sfLeaf (query role) k loc).ChunkBackedPost skWord prfWord k.publicKey.seed past
      (fun node tr => FromPastWith k.publicKey.seed tr node (sfFxPred k.publicKey.seed loc) ∧
        ∃ extra, tr = past ++ extra) := by
  unfold Oracle.sfLeaf
  have hmap : ∀ c p,
      ((Oracle.sfSecret (query role) k loc.position c >>= fun s =>
        WotsC.walk (Oracle.sfStep (query role) k.publicKey.seed loc.position c) 0 s 15)).ChunkBackedPost
        skWord prfWord k.publicKey.seed p
        (fun node tr => FromPastWith k.publicKey.seed tr node (sfChainPred k.publicKey.seed loc.position c 15) ∧
          ∃ extra, tr = p ++ extra) := by
    intro c p
    apply (sfSecret_chunkBacked skWord prfWord role priv p k hsk loc.position c).bind
    intro s tr1 ⟨fs, e1, ht1⟩
    apply (walk_chunkBacked skWord prfWord k.publicKey.seed (sfChainPred k.publicKey.seed loc.position c)
      (fun p' j v fv => sfStep_chunkBacked skWord prfWord role priv p' k.publicKey.seed loc.position c j v fv)
      15 0 tr1 s fs).mono
    intro node tr2 ⟨fn, e2, ht2⟩
    exact ⟨fn, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
  apply (mapM_fromPast skWord prfWord k.publicKey.seed
    (fun c => sfChainPred k.publicKey.seed loc.position c 15) hmap (List.range 32) past).bind
  intro tips tr1 ⟨hlen, ftips, e1, ht1⟩
  have hpre : (paddedSeed k.publicKey.seed ++ addressBytes loc.position .wotsPk).length = 86 := by
    have hp : (paddedSeed k.publicKey.seed).length = 64 := by
      simp [paddedSeed, k.publicKey.seed.property]
    have ha : (addressBytes loc.position .wotsPk).length = 22 := rfl
    simp [hp, ha]
  have hpos : 0 < tips.length := by simp [hlen]
  have htip0 : FromPastWith k.publicKey.seed tr1 tips[0] (sfChainPred k.publicKey.seed loc.position 0 15) := by
    have h := ftips 0 hpos (by simp)
    simpa [hlen] using h
  have hnc : ¬ IsControlOrRootInput k.publicKey.seed
      (paddedSeed k.publicKey.seed ++ addressBytes loc.position .wotsPk ++ tips.flatMap Subtype.val) :=
    not_controlOrRoot_addressed _ _ _ rfl (by rw [flatMap_nodes_length]; simp [hlen])
      (by simp [addressBytes, packAddress_get9, StatefulRole.fields])
      (fun h => by simp [addressBytes, packAddress_get9, StatefulRole.fields] at h)
      (fun h => by simp [addressBytes, packAddress_get9, StatefulRole.fields] at h)
  refine ⟨fun _ => StopChunkBacked.of_fromPastWith htip0 (mem_stopChunks_at86_list _ tips hpre hpos)
      (fun _ hp => .sfLeaf loc.position tips (by simpa using hlen) hp rfl),
    fun d => ⟨FromPastWith.last k.publicKey.seed _ role _ d priv hnc
      (Or.inl ⟨tips, by simpa using hlen, rfl⟩), ⟨e1 ++ [_], by rw [ht1, List.append_assoc]⟩⟩⟩

private theorem slLeaf_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (p : Position) (i : Nat) :
    (Oracle.slLeaf (query role) seed (seedNode skWord) p i).ChunkBackedPost skWord prfWord seed past
      (fun node tr => FromPastWith seed tr node (slXmssAtPred seed p 0 i) ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.slLeaf Oracle.tweak
  have hmap : ∀ c tr0,
      ((Oracle.slSecret (query role) seed (seedNode skWord) ⟨p, i⟩ c >>= fun s =>
        WotsC.walk (Oracle.slStep (query role) seed ⟨p, i⟩ c) 0 s 15)).ChunkBackedPost
        skWord prfWord seed tr0
        (fun node tr => FromPastWith seed tr node (slChainPred seed ⟨p, i⟩ c 15) ∧ ∃ extra, tr = tr0 ++ extra) := by
    intro c tr0
    apply (slSecret_chunkBacked skWord prfWord role priv tr0 seed ⟨p, i⟩ c).bind
    intro s tr1 ⟨fs, e1, ht1⟩
    apply (walk_chunkBacked skWord prfWord seed (slChainPred seed ⟨p, i⟩ c)
      (fun p' j v fv => slStep_chunkBacked skWord prfWord role priv p' seed ⟨p, i⟩ c j v fv)
      15 0 tr1 s fs).mono
    intro node tr2 ⟨fn, e2, ht2⟩
    exact ⟨fn, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
  apply (mapM_fromPast skWord prfWord seed
    (fun c => slChainPred seed ⟨p, i⟩ c 15) hmap (List.range 35) past).bind
  intro tips tr1 ⟨hlen, ftips, e1, ht1⟩
  have hpre : (paddedSeed seed ++ statelessAddressBytes p (.wotsPk i.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes p (.wotsPk i.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  have hpos : 0 < tips.length := by simp [hlen]
  have htip0 : FromPastWith seed tr1 tips[0] (slChainPred seed ⟨p, i⟩ 0 15) := by
    have h := ftips 0 hpos (by simp)
    simpa [hlen] using h
  have hnc : ¬ IsControlOrRootInput seed
      (paddedSeed seed ++ statelessAddressBytes p (.wotsPk i.toUInt32) ++ tips.flatMap Subtype.val) :=
    not_controlOrRoot_addressed _ _ _ rfl (by rw [flatMap_nodes_length]; simp [hlen])
      (by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields])
      (fun h => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h)
      (fun h => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h)
  refine ⟨fun _ => StopChunkBacked.of_fromPastWith htip0 (mem_stopChunks_at86_list _ tips hpre hpos)
      (fun _ hp => .slWotsPk p i tips (by simpa using hlen) hp rfl),
    fun d => ⟨FromPastWith.last seed _ role _ d priv hnc ⟨tips, by simpa using hlen, rfl⟩,
      ⟨e1 ++ [_], by rw [ht1, List.append_assoc]⟩⟩⟩

private theorem parentHash_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (loc : Location) (hpos : 0 < loc.depth) (hlt : loc.depth < 255)
    (l r : Node) (fl : FromPastWith seed past l (sfFxPred seed (Fxmss.child loc 0))) :
    (parentHash (query role) seed loc.position l r).ChunkBackedPost skWord prfWord seed past
      (fun node tr => FromPastWith seed tr node (sfFxPred seed loc) ∧ ∃ extra, tr = past ++ extra) := by
  unfold parentHash
  have hpre : (paddedSeed seed ++ addressBytes loc.position .tree).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (addressBytes loc.position .tree).length = 22 := rfl
    simp [hp, ha]
  have hnc : ¬ IsControlOrRootInput seed
      (paddedSeed seed ++ addressBytes loc.position .tree ++ (l.val ++ r.val)) :=
    not_controlOrRoot_addressed _ _ _ rfl (by simp [l.property, r.property])
      (by simp [addressBytes, packAddress_get9, StatefulRole.fields])
      (fun h => by simp [addressBytes, packAddress_get9, StatefulRole.fields] at h)
      (fun _ heq => by
        simp only [addressBytes, packAddress_get0, Location.position, Option.some.injEq] at heq
        have hval := congrArg UInt8.toNat heq
        simp [Nat.toUInt8] at hval
        omega)
  refine ⟨fun _ => StopChunkBacked.of_fromPastWith fl (by
      simpa [List.append_assoc] using mem_stopChunks_at86 _ l r.val hpre)
      (fun _ hp => .sfParent loc l r hp rfl rfl),
    fun d => ⟨FromPastWith.last seed _ role _ d priv (by simpa [List.append_assoc] using hnc)
      (Or.inr ⟨l, r, rfl⟩), ⟨[_], rfl⟩⟩⟩

private theorem parentHash_chunkBacked_top (skWord prfWord : Fin SeedRange)
    (role : Phase) (past : Trace)
    (seed : Node) (loc : Location) (l r : Node)
    (fl : FromPastWith seed past l (sfFxPred seed (Fxmss.child loc 0))) :
    (parentHash (query role) seed loc.position l r).ChunkBackedPost skWord prfWord seed past
      (fun _ tr => ∃ extra, tr = past ++ extra) := by
  unfold parentHash
  have hpre : (paddedSeed seed ++ addressBytes loc.position .tree).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (addressBytes loc.position .tree).length = 22 := rfl
    simp [hp, ha]
  refine ⟨fun _ => StopChunkBacked.of_fromPastWith fl (by
      simpa [List.append_assoc] using mem_stopChunks_at86 _ l r.val hpre)
      (fun _ hp => .sfParent loc l r hp rfl rfl),
    fun _ => ⟨[_], rfl⟩⟩

private theorem slParent_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (p : Position) (h j : Nat) (hpos : 0 < h) (hlt : h < Params.xmssHeight)
    (l r : Node) (fl : FromPastWith seed past l (slXmssAtPred seed p (h - 1) (2 * j))) :
    (Oracle.slParent (query role) seed p h j l r).ChunkBackedPost skWord prfWord seed past
      (fun node tr => FromPastWith seed tr node (slXmssAtPred seed p h j) ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.slParent Oracle.tweak
  have hpre : (paddedSeed seed ++ statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  have hnc : ¬ IsControlOrRootInput seed
      (paddedSeed seed ++ statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32) ++ (l.val ++ r.val)) :=
    not_controlOrRoot_addressed _ _ _ rfl (by simp [l.property, r.property])
      (by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields])
      (fun _ heq => by
        simp only [statelessAddressBytes, packAddress_get17, StatelessRole.fields, Option.some.injEq] at heq
        have hval := congrArg UInt8.toNat heq
        simp [Nat.toUInt32, UInt32.toUInt8] at hval
        simp only [Params.xmssHeight] at hlt
        omega)
      (fun h' => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h')
  cases h with
  | zero => omega
  | succ h' =>
      refine ⟨fun _ => StopChunkBacked.of_fromPastWith fl (by
          simpa [List.append_assoc] using mem_stopChunks_at86 _ l r.val hpre)
          (fun _ hp => by
            refine .slParent p (h' + 1) j l r ?_ rfl rfl
            cases h' with
            | zero => exact Or.inl ⟨rfl, hp⟩
            | succ h'' => exact Or.inr ⟨by omega, hp⟩),
        fun d => ⟨FromPastWith.last seed _ role _ d priv hnc ⟨l, r, rfl⟩, ⟨[_], rfl⟩⟩⟩

private theorem slParent_chunkBacked_top (skWord prfWord : Fin SeedRange)
    (role : Phase) (past : Trace)
    (seed : Node) (p : Position) (h j : Nat) (hpos : 0 < h)
    (l r : Node) (fl : FromPastWith seed past l (slXmssAtPred seed p (h - 1) (2 * j))) :
    (Oracle.slParent (query role) seed p h j l r).ChunkBackedPost skWord prfWord seed past
      (fun _ tr => ∃ extra, tr = past ++ extra) := by
  unfold Oracle.slParent Oracle.tweak
  have hpre : (paddedSeed seed ++ statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  cases h with
  | zero => omega
  | succ h' =>
      refine ⟨fun _ => StopChunkBacked.of_fromPastWith fl (by
          simpa [List.append_assoc] using mem_stopChunks_at86 _ l r.val hpre)
          (fun _ hp => by
            refine .slParent p (h' + 1) j l r ?_ rfl rfl
            cases h' with
            | zero => exact Or.inl ⟨rfl, hp⟩
            | succ h'' => exact Or.inr ⟨by omega, hp⟩),
        fun _ => ⟨[_], rfl⟩⟩

private theorem tree_chunkBacked (skWord prfWord : Fin SeedRange) (seed : Node) (hmax : Nat)
    (P : Nat → Nat → Bytes → Prop)
    {leaf : Nat → Query Node} {parent : Nat → Nat → Node → Node → Query Node}
    (hleaf : ∀ i past, (leaf i).ChunkBackedPost skWord prfWord seed past
      (fun node tr => FromPastWith seed tr node (P 0 i) ∧ ∃ extra, tr = past ++ extra))
    (hparent : ∀ h i past l r, 0 < h → h ≤ hmax →
      FromPastWith seed past l (P (h - 1) (2 * i)) →
      FromPastWith seed past r (P (h - 1) (2 * i + 1)) →
      (parent h i l r).ChunkBackedPost skWord prfWord seed past
        (fun node tr => FromPastWith seed tr node (P h i) ∧ ∃ extra, tr = past ++ extra)) :
    ∀ (h i : Nat) (past : Trace), h ≤ hmax →
      (Oracle.tree leaf parent h i).ChunkBackedPost skWord prfWord seed past
        (fun node tr => FromPastWith seed tr node (P h i) ∧ ∃ extra, tr = past ++ extra)
  | 0, i, past, _ => hleaf i past
  | h + 1, i, past, hle => by
      simp only [Oracle.tree]
      apply (tree_chunkBacked skWord prfWord seed hmax P hleaf hparent h (2 * i) past (by omega)).bind
      intro l tr1 ⟨fl, e1, ht1⟩
      apply (tree_chunkBacked skWord prfWord seed hmax P hleaf hparent h (2 * i + 1) tr1 (by omega)).bind
      intro r tr2 ⟨fr, e2, ht2⟩
      have fl' : FromPastWith seed tr2 l (P h (2 * i)) := by rw [ht2]; exact fl.mono
      apply (hparent (h + 1) i tr2 l r (Nat.succ_pos h) hle fl' fr).mono
      intro node tr3 ⟨fn, e3, ht3⟩
      exact ⟨fn, ⟨e1 ++ e2 ++ e3, by rw [ht3, ht2, ht1]; simp [List.append_assoc]⟩⟩

private theorem path_chunkBacked (skWord prfWord : Fin SeedRange) (seed : Node) (hmax : Nat)
    (P : Nat → Nat → Bytes → Prop)
    {leaf : Nat → Query Node} {parent : Nat → Nat → Node → Node → Query Node}
    (hleaf : ∀ i past, (leaf i).ChunkBackedPost skWord prfWord seed past
      (fun node tr => FromPastWith seed tr node (P 0 i) ∧ ∃ extra, tr = past ++ extra))
    (hparent : ∀ h i past l r, 0 < h → h ≤ hmax →
      FromPastWith seed past l (P (h - 1) (2 * i)) →
      FromPastWith seed past r (P (h - 1) (2 * i + 1)) →
      (parent h i l r).ChunkBackedPost skWord prfWord seed past
        (fun node tr => FromPastWith seed tr node (P h i) ∧ ∃ extra, tr = past ++ extra)) :
    ∀ (n level i : Nat) (past : Trace), level + n ≤ hmax + 1 →
      (Oracle.path leaf parent level i n).ChunkBackedPost skWord prfWord seed past
        (fun nodes tr => nodes.length = n ∧
          (∀ k (hk : k < nodes.length),
            FromPastWith seed tr (nodes[k]'hk) (P (level + k) (if (i / 2 ^ k) % 2 = 0 then (i / 2 ^ k) + 1 else (i / 2 ^ k) - 1))) ∧
          ∃ extra, tr = past ++ extra)
  | 0, _, _, past, _ => ⟨rfl, fun k hk => by simp at hk, ⟨[], by simp⟩⟩
  | n + 1, level, i, past, hle => by
      simp only [Oracle.path]
      apply (tree_chunkBacked skWord prfWord seed hmax P hleaf hparent level
        (if i % 2 = 0 then i + 1 else i - 1) past (by omega)).bind
      intro v tr1 ⟨fv, e1, ht1⟩
      apply (path_chunkBacked skWord prfWord seed hmax P hleaf hparent n (level + 1) (i / 2) tr1 (by omega)).bind
      intro vs tr2 ⟨hlen, fvs, e2, ht2⟩
      refine ⟨by simp [hlen], ?_, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
      intro k hk
      cases k with
      | zero =>
          rw [ht2]
          simpa using fv.mono
      | succ k' =>
          have h := fvs k' (by simp at hk; omega)
          have hadd : level + (k' + 1) = (level + 1) + k' := by omega
          have hpow : i / 2 ^ (k' + 1) = (i / 2) / 2 ^ k' := by
            rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          rw [hadd, hpow]
          exact h

private theorem climb_chunkBacked (skWord prfWord : Fin SeedRange) (seed : Node)
    (P : Nat → Nat → Bytes → Prop)
    {parent : Nat → Nat → Node → Node → Query Node}
    (hparent : ∀ h i past l r, 0 < h →
      FromPastWith seed past l (P (h - 1) (2 * i)) →
      FromPastWith seed past r (P (h - 1) (2 * i + 1)) →
      (parent h i l r).ChunkBackedPost skWord prfWord seed past
        (fun node tr => FromPastWith seed tr node (P h i) ∧ ∃ extra, tr = past ++ extra)) :
    ∀ (xs : List Node) (h i : Nat) (past : Trace) (v : Node),
      FromPastWith seed past v (P h i) →
      (∀ k (hk : k < xs.length),
        FromPastWith seed past (xs[k]'hk) (P (h + k) (if (i / 2 ^ k) % 2 = 0 then (i / 2 ^ k) + 1 else (i / 2 ^ k) - 1))) →
      (Oracle.climb parent h i v xs).ChunkBackedPost skWord prfWord seed past
        (fun node tr => FromPastWith seed tr node (P (h + xs.length) (i / 2 ^ xs.length)) ∧
          ∃ extra, tr = past ++ extra)
  | [], h, i, past, v, fv, _ => ⟨by simpa using fv, ⟨[], by simp⟩⟩
  | x :: xs, h, i, past, v, fv, fxs => by
      simp only [Oracle.climb]
      have fx : FromPastWith seed past x (P h (if i % 2 = 0 then i + 1 else i - 1)) := by
        have hx := fxs 0 (by simp)
        simpa using hx
      have hsucc : ∀ k (hk : k < xs.length),
          ∀ (tr' : Trace) (e' : Trace), tr' = past ++ e' →
          FromPastWith seed tr' (xs[k]'hk)
            (P ((h + 1) + k) (if ((i / 2) / 2 ^ k) % 2 = 0 then ((i / 2) / 2 ^ k) + 1 else ((i / 2) / 2 ^ k) - 1)) := by
        intro k hk tr' e' htr'
        rw [htr']
        have hx := fxs (k + 1) (by simp; omega)
        have hadd : (h + 1) + k = h + (k + 1) := by omega
        have hpow : (i / 2) / 2 ^ k = i / 2 ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hadd, hpow]
        exact hx.mono
      split
      · next heven =>
          have hi2 : 2 * (i / 2) = i := by omega
          have hi2p1 : 2 * (i / 2) + 1 = i + 1 := by omega
          have fv' : FromPastWith seed past v (P h (2 * (i / 2))) := by rwa [hi2]
          have fx' : FromPastWith seed past x (P h (2 * (i / 2) + 1)) := by
            simp only [heven, ↓reduceIte] at fx; rwa [hi2p1]
          apply (hparent (h + 1) (i / 2) past v x (Nat.succ_pos h) fv' fx').bind
          intro next tr1 ⟨fnext, e1, ht1⟩
          apply (climb_chunkBacked skWord prfWord seed P hparent xs (h + 1) (i / 2) tr1 next fnext
            (fun k hk => hsucc k hk tr1 e1 ht1)).mono
          intro node tr2 ⟨fn, e2, ht2⟩
          refine ⟨?_, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
          have hadd : h + (x :: xs).length = (h + 1) + xs.length := by simp; omega
          have hpow : i / 2 ^ (x :: xs).length = (i / 2) / 2 ^ xs.length := by
            simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          rwa [hadd, hpow]
      · next hodd =>
          have hi2 : 2 * (i / 2) = i - 1 := by omega
          have hi2p1 : 2 * (i / 2) + 1 = i := by omega
          have fx' : FromPastWith seed past x (P h (2 * (i / 2))) := by
            simp only [hodd, ↓reduceIte] at fx; rwa [hi2]
          have fv' : FromPastWith seed past v (P h (2 * (i / 2) + 1)) := by rwa [hi2p1]
          apply (hparent (h + 1) (i / 2) past x v (Nat.succ_pos h) fx' fv').bind
          intro next tr1 ⟨fnext, e1, ht1⟩
          apply (climb_chunkBacked skWord prfWord seed P hparent xs (h + 1) (i / 2) tr1 next fnext
            (fun k hk => hsucc k hk tr1 e1 ht1)).mono
          intro node tr2 ⟨fn, e2, ht2⟩
          refine ⟨?_, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
          have hadd : h + (x :: xs).length = (h + 1) + xs.length := by simp; omega
          have hpow : i / 2 ^ (x :: xs).length = (i / 2) / 2 ^ xs.length := by
            simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          rwa [hadd, hpow]

private theorem climb_chunkBacked_top (skWord prfWord : Fin SeedRange) (seed : Node) (hmax : Nat)
    (P : Nat → Nat → Bytes → Prop)
    {parent : Nat → Nat → Node → Node → Query Node}
    (hparentMid : ∀ h i past l r, 0 < h → h < hmax →
      FromPastWith seed past l (P (h - 1) (2 * i)) →
      FromPastWith seed past r (P (h - 1) (2 * i + 1)) →
      (parent h i l r).ChunkBackedPost skWord prfWord seed past
        (fun node tr => FromPastWith seed tr node (P h i) ∧ ∃ extra, tr = past ++ extra))
    (hparentTop : ∀ i past l r,
      FromPastWith seed past l (P (hmax - 1) (2 * i)) →
      FromPastWith seed past r (P (hmax - 1) (2 * i + 1)) →
      (parent hmax i l r).ChunkBackedPost skWord prfWord seed past
        (fun _ tr => ∃ extra, tr = past ++ extra)) :
    ∀ (xs : List Node) (h i : Nat) (past : Trace) (v : Node),
      h + xs.length = hmax →
      FromPastWith seed past v (P h i) →
      (∀ k (hk : k < xs.length),
        FromPastWith seed past (xs[k]'hk) (P (h + k) (if (i / 2 ^ k) % 2 = 0 then (i / 2 ^ k) + 1 else (i / 2 ^ k) - 1))) →
      (Oracle.climb parent h i v xs).ChunkBackedPost skWord prfWord seed past
        (fun _ tr => ∃ extra, tr = past ++ extra)
  | [], _, _, past, _, _, _, _ => ⟨[], by simp⟩
  | [x], h, i, past, v, hlen, fv, fxs => by
      simp only [Oracle.climb]
      have fx : FromPastWith seed past x (P h (if i % 2 = 0 then i + 1 else i - 1)) := by
        have hx := fxs 0 (by simp)
        simpa using hx
      have hh : h + 1 = hmax := by simp at hlen; exact hlen
      have hhsub : h = hmax - 1 := by omega
      rw [hh]
      split
      · next heven =>
          have hi2 : 2 * (i / 2) = i := by omega
          have hi2p1 : 2 * (i / 2) + 1 = i + 1 := by omega
          have fv' : FromPastWith seed past v (P (hmax - 1) (2 * (i / 2))) := by
            rw [← hhsub, hi2]; exact fv
          have fx' : FromPastWith seed past x (P (hmax - 1) (2 * (i / 2) + 1)) := by
            simp only [heven, ↓reduceIte] at fx; rw [← hhsub, hi2p1]; exact fx
          exact (hparentTop (i / 2) past v x fv' fx').bind (fun _ _ he => he)
      · next hodd =>
          have hi2 : 2 * (i / 2) = i - 1 := by omega
          have hi2p1 : 2 * (i / 2) + 1 = i := by omega
          have fx' : FromPastWith seed past x (P (hmax - 1) (2 * (i / 2))) := by
            simp only [hodd, ↓reduceIte] at fx; rw [← hhsub, hi2]; exact fx
          have fv' : FromPastWith seed past v (P (hmax - 1) (2 * (i / 2) + 1)) := by
            rw [← hhsub, hi2p1]; exact fv
          exact (hparentTop (i / 2) past x v fx' fv').bind (fun _ _ he => he)
  | x :: y :: xs, h, i, past, v, hle, fv, fxs => by
      simp only [Oracle.climb]
      have fx : FromPastWith seed past x (P h (if i % 2 = 0 then i + 1 else i - 1)) := by
        have hx := fxs 0 (by simp)
        simpa using hx
      have hlt : h + 1 < hmax := by simp at hle; omega
      have hsucc : ∀ k (hk : k < (y :: xs).length),
          ∀ (tr' : Trace) (e' : Trace), tr' = past ++ e' →
          FromPastWith seed tr' ((y :: xs)[k]'hk)
            (P ((h + 1) + k) (if ((i / 2) / 2 ^ k) % 2 = 0 then ((i / 2) / 2 ^ k) + 1 else ((i / 2) / 2 ^ k) - 1)) := by
        intro k hk tr' e' htr'
        rw [htr']
        have hx := fxs (k + 1) (by simp at hk ⊢; omega)
        have hadd : (h + 1) + k = h + (k + 1) := by omega
        have hpow : (i / 2) / 2 ^ k = i / 2 ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hadd, hpow]
        exact hx.mono
      split
      · next heven =>
          have hi2 : 2 * (i / 2) = i := by omega
          have hi2p1 : 2 * (i / 2) + 1 = i + 1 := by omega
          have fv' : FromPastWith seed past v (P h (2 * (i / 2))) := by rwa [hi2]
          have fx' : FromPastWith seed past x (P h (2 * (i / 2) + 1)) := by
            simp only [heven, ↓reduceIte] at fx; rwa [hi2p1]
          apply (hparentMid (h + 1) (i / 2) past v x (Nat.succ_pos h) hlt fv' fx').bind
          intro next tr1 ⟨fnext, e1, ht1⟩
          apply (climb_chunkBacked_top skWord prfWord seed hmax P hparentMid hparentTop
            (y :: xs) (h + 1) (i / 2) tr1 next (by simp at hle ⊢; omega) fnext
            (fun k hk => hsucc k hk tr1 e1 ht1)).mono
          intro _ tr2 ⟨e2, ht2⟩
          exact ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩
      · next hodd =>
          have hi2 : 2 * (i / 2) = i - 1 := by omega
          have hi2p1 : 2 * (i / 2) + 1 = i := by omega
          have fx' : FromPastWith seed past x (P h (2 * (i / 2))) := by
            simp only [hodd, ↓reduceIte] at fx; rwa [hi2]
          have fv' : FromPastWith seed past v (P h (2 * (i / 2) + 1)) := by rwa [hi2p1]
          apply (hparentMid (h + 1) (i / 2) past x v (Nat.succ_pos h) hlt fx' fv').bind
          intro next tr1 ⟨fnext, e1, ht1⟩
          apply (climb_chunkBacked_top skWord prfWord seed hmax P hparentMid hparentTop
            (y :: xs) (h + 1) (i / 2) tr1 next (by simp at hle ⊢; omega) fnext
            (fun k hk => hsucc k hk tr1 e1 ht1)).mono
          intro _ tr2 ⟨e2, ht2⟩
          exact ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩

attribute [local irreducible] Oracle.sfLeaf

private theorem fxValue_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false)
    (k : StatefulSecretKey) (hsk : k.skSeed = seedNode skWord) :
    ∀ (n : Nat) (p : Location) (past : Trace),
      0 < p.depth → p.depth + n < 255 →
      (Oracle.fxValue (query role) k p n).ChunkBackedPost skWord prfWord k.publicKey.seed past
        (fun node tr => FromPastWith k.publicKey.seed tr node (sfFxPred k.publicKey.seed p) ∧
          ∃ extra, tr = past ++ extra)
  | 0, p, past, _, _ => sfLeaf_chunkBacked skWord prfWord role priv past k hsk p
  | n + 1, p, past, hpos, hlt => by
      simp only [Oracle.fxValue]
      split
      · exact sfLeaf_chunkBacked skWord prfWord role priv past k hsk p
      · apply (fxValue_chunkBacked skWord prfWord role priv k hsk n (Fxmss.child p 0) past
            (by simp [Fxmss.child]) (by simp [Fxmss.child]; omega)).bind
        intro l tr1 ⟨fl, e1, ht1⟩
        apply (fxValue_chunkBacked skWord prfWord role priv k hsk n (Fxmss.child p 1) tr1
            (by simp [Fxmss.child]) (by simp [Fxmss.child]; omega)).bind
        intro r tr2 ⟨_, e2, ht2⟩
        have fl' : FromPastWith k.publicKey.seed tr2 l (sfFxPred k.publicKey.seed (Fxmss.child p 0)) := by
          rw [ht2]; exact fl.mono
        apply (parentHash_chunkBacked skWord prfWord role priv tr2 k.publicKey.seed p hpos (by omega) l r fl').mono
        intro node tr3 ⟨fn, e3, ht3⟩
        exact ⟨fn, ⟨e1 ++ e2 ++ e3, by rw [ht3, ht2, ht1]; simp [List.append_assoc]⟩⟩

private theorem fxOpening_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false)
    (k : StatefulSecretKey) (hsk : k.skSeed = seedNode skWord) (target : Location) :
    ∀ (n : Nat) (p : Location) (past : Trace), p.depth + n < 255 →
      (Oracle.fxOpening (query role) k target p n).ChunkBackedPost skWord prfWord k.publicKey.seed past
        (fun _ tr => ∃ extra, tr = past ++ extra)
  | 0, _, past, _ => ⟨[], by simp⟩
  | n + 1, p, past, hlt => by
      simp only [Oracle.fxOpening]
      split
      · exact ⟨[], by simp⟩
      · apply (fxOpening_chunkBacked skWord prfWord role priv k hsk target n
          (Fxmss.child p (target.index.testBit (target.depth - (p.depth + 1))).toNat) past
          (by simp [Fxmss.child]; omega)).bind
        intro res tr1 ⟨e1, ht1⟩
        cases res with
        | none => exact ⟨e1, ht1⟩
        | some tail =>
            apply (fxValue_chunkBacked skWord prfWord role priv k hsk n
              (Fxmss.child p (!(target.index.testBit (target.depth - (p.depth + 1)))).toNat) tr1
              (by simp [Fxmss.child]) (by simp [Fxmss.child]; omega)).bind
            intro _ tr2 ⟨_, e2, ht2⟩
            exact ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩

private theorem messageHash_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (r seed sfRoot : Node) (p : Position) (bound : Bytes)
    (fr : FromPastWith seed past r (fun inp => ∃ (prf : Node) (inner : Digest),
      inp = (((prf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner.val))) :
    (messageHash (query role) r seed sfRoot p bound).ChunkBackedPost skWord prfWord seed past
      (fun d tr => FromPastDigestWith seed tr d (fun inp => ∃ (r' : Node) (inner' : Digest),
        inp = r'.val ++ seed.val ++ inner'.val ++ p.bytes) ∧ ∃ extra, tr = past ++ extra) := by
  unfold messageHash
  simp only [query, Bind.bind, Query.bind]
  refine ⟨fun _ => StopChunkBacked.of_fromPastWith fr (by
      simpa [List.append_assoc] using mem_stopChunks_head r _)
      (fun _ hp => .sfMsg1 r sfRoot p bound hp rfl (by simp [List.append_assoc])),
    fun inner => ?_⟩
  dsimp only
  have fr' : FromPastWith seed (past ++ [⟨role, r.val ++ seed.val ++ sfRoot.val ++ p.bytes ++ bound, inner⟩]) r
      (fun inp => ∃ (prf : Node) (inner0 : Digest),
        inp = (((prf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner0.val)) := fr.mono
  have hnc : ¬ IsControlOrRootInput seed (r.val ++ seed.val ++ inner.val ++ p.bytes) :=
    not_controlOrRoot_short seed _
      (by simp [r.property, seed.property, inner.property, Position.bytes, LeanSVM.Sha256.u64ToBeBytes])
      (by simp [r.property, seed.property, inner.property, Position.bytes, LeanSVM.Sha256.u64ToBeBytes])
  refine ⟨fun _ => StopChunkBacked.of_fromPastWith fr' (by
      simpa [List.append_assoc] using mem_stopChunks_head r _)
      (fun _ hp => .sfMsg2 r inner p hp rfl (by simp [List.append_assoc])),
    fun msg => ⟨FromPastDigestWith.last seed _ role _ msg priv hnc ⟨r, inner, by simp [List.append_assoc]⟩,
      ⟨[_, _], by rw [List.append_assoc]; rfl⟩⟩⟩

private theorem grind_chunkBacked (skWord prfWord : Fin SeedRange) (seed : Node)
    {test : UInt16 → Query (Option (List Nat))}
    (htest : ∀ j past, (test j).ChunkBackedPost skWord prfWord seed past
      (fun _ tr => ∃ extra, tr = past ++ extra)) :
    ∀ (n start : Nat) (past : Trace),
      (Oracle.grind test start n).ChunkBackedPost skWord prfWord seed past
        (fun _ tr => ∃ extra, tr = past ++ extra)
  | 0, _, past => ⟨[], by simp⟩
  | n + 1, start, past => by
      simp only [Oracle.grind]
      apply (htest start.toUInt16 past).bind
      intro res tr1 ⟨e1, ht1⟩
      cases res with
      | some ds => exact ⟨e1, ht1⟩
      | none =>
          apply (grind_chunkBacked skWord prfWord seed htest n (start + 1) tr1).mono
          intro _ tr2 ⟨e2, ht2⟩
          exact ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩

private theorem sfSign_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (k : StatefulSecretKey) (hsk : k.skSeed = seedNode skWord) (hprf : k.skPrf = seedNode prfWord)
    (hdepth : k.layout.depth < 255)
    (loc : Location) (f : Bytes) (hf : 18 ≤ f.length) :
    (Oracle.sfSign (query role) k loc f).ChunkBackedPost skWord prfWord k.publicKey.seed past
      (fun _ _ => True) := by
  unfold Oracle.sfSign
  have hmin : 25 ≤ (k.publicKey.seed.val ++ loc.position.bytes ++ f).length := by
    simp [k.publicKey.seed.property]; omega
  rw [hprf]
  apply (hmac_chunkBacked skWord prfWord k.publicKey.seed role priv past 255 (Or.inr rfl) _ hmin).bind
  intro r tr1 ⟨fr, _, _⟩
  apply (messageHash_chunkBacked skWord prfWord role priv tr1 r k.publicKey.seed k.publicKey.sfRoot
    loc.position f fr).bind
  intro msg tr2 ⟨fmsg, _, _⟩
  have htest : ∀ (j : UInt16) (p : Trace),
      FromPastDigestWith k.publicKey.seed p msg (fun inp => ∃ (r' : Node) (inner' : Digest),
        inp = r'.val ++ k.publicKey.seed.val ++ inner'.val ++ loc.position.bytes) →
      (wotsDigits <$> grindHash (query role) k.publicKey.seed loc.position msg j).ChunkBackedPost
        skWord prfWord k.publicKey.seed p (fun _ tr => ∃ extra, tr = p ++ extra) := by
    intro j p fm
    unfold grindHash
    refine ⟨fun _ => StopChunkBacked.of_fromPastDigestWith fm (mem_stopChunks_grind _ _ _ _)
        (fun _ hp => .grind loc.position msg j hp rfl rfl),
      fun d => ⟨[_], rfl⟩⟩
  have hgrind : ∀ (n start : Nat) (p : Trace),
      FromPastDigestWith k.publicKey.seed p msg (fun inp => ∃ (r' : Node) (inner' : Digest),
        inp = r'.val ++ k.publicKey.seed.val ++ inner'.val ++ loc.position.bytes) →
      (Oracle.grind (fun j => wotsDigits <$> grindHash (query role) k.publicKey.seed loc.position msg j)
        start n).ChunkBackedPost skWord prfWord k.publicKey.seed p (fun _ _ => True) := by
    intro n
    induction n with
    | zero => intro _ _ _; trivial
    | succ m ih =>
        intro start p fm
        simp only [Oracle.grind]
        apply (htest start.toUInt16 p fm).bind
        intro res tr' ⟨e', ht'⟩
        cases res with
        | some _ => trivial
        | none => exact ih (start + 1) tr' (by rw [ht']; exact fm.mono)
  apply (hgrind 65536 0 tr2 fmsg).bind
  intro choice tr3 _
  cases choice with
  | none => trivial
  | some pair =>
      rcases pair with ⟨c, ds⟩
      apply (fxOpening_chunkBacked skWord prfWord role priv k hsk loc k.layout.depth Fxmss.root tr3
        (by simp [Fxmss.root]; omega)).bind
      intro authOpt tr4 _
      cases authOpt with
      | none => trivial
      | some auth =>
          apply (chains_chunkBacked skWord prfWord k.publicKey.seed (sfChainPred k.publicKey.seed loc.position)
            (fun ch p => sfSecret_chunkBacked skWord prfWord role priv p k hsk loc.position ch)
            (fun ch j p v fv => sfStep_chunkBacked skWord prfWord role priv p k.publicKey.seed loc.position ch j v fv)
            ds 0 tr4).bind
          intro _ _ _; trivial

private def forsPred (seed : Node) (s : Stateless.Site) : Nat → Nat → Bytes → Prop
  | 0, i, inp => ∃ v0 : Node,
      inp = paddedSeed seed ++ statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 0 i.toUInt32) ++ v0.val
  | h + 1, i, inp => ∃ l0 r0 : Node,
      inp = paddedSeed seed ++ statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 (h + 1).toUInt32 i.toUInt32) ++ (l0.val ++ r0.val)

private theorem forsHash_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (s : Stateless.Site) (i : Nat) (v : Node)
    (fv : FromPastWith seed past v (fun inp => ∃ sk : Node,
      inp = paddedSeed seed ++ statelessAddressBytes s.position (.forsPrf s.keypair.toUInt32 i.toUInt32) ++ sk.val)) :
    (Oracle.forsHash (query role) seed s 0 i v.val).ChunkBackedPost skWord prfWord seed past
      (fun node tr => FromPastWith seed tr node (forsPred seed s 0 i) ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.forsHash Oracle.tweak
  have hpre : (paddedSeed seed ++
      statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 0 i.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 0 i.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  have hnc : ¬ IsControlOrRootInput seed
      (paddedSeed seed ++ statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 0 i.toUInt32) ++ v.val) :=
    not_controlOrRoot_addressed _ _ _ rfl (by simp [v.property])
      (by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields])
      (fun h' => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h')
      (fun h' => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h')
  refine ⟨fun _ => StopChunkBacked.of_fromPastWith fv (by
      simpa using mem_stopChunks_at86 _ v [] hpre) (fun _ hp => .forsLeaf s i v hp rfl rfl),
    fun d => ⟨FromPastWith.last seed _ role _ d priv hnc ⟨v, rfl⟩, ⟨[_], rfl⟩⟩⟩

private theorem forsParent_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (s : Stateless.Site) (h i : Nat) (hpos : 0 < h) (l r : Node)
    (fl : FromPastWith seed past l (forsPred seed s (h - 1) (2 * i))) :
    (Oracle.forsParent (query role) seed s h i l r).ChunkBackedPost skWord prfWord seed past
      (fun node tr => FromPastWith seed tr node (forsPred seed s h i) ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.forsParent Oracle.forsHash Oracle.tweak
  have hpre : (paddedSeed seed ++
      statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  have hnc : ¬ IsControlOrRootInput seed
      (paddedSeed seed ++ statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32) ++ (l.val ++ r.val)) :=
    not_controlOrRoot_addressed _ _ _ rfl (by simp [l.property, r.property])
      (by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields])
      (fun h' => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h')
      (fun h' => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h')
  cases h with
  | zero => omega
  | succ h' =>
      refine ⟨fun _ => StopChunkBacked.of_fromPastWith fl (by
          simpa [List.append_assoc] using mem_stopChunks_at86 _ l r.val hpre)
          (fun _ hp => by
            refine .forsParent s (h' + 1) i l r ?_ rfl rfl
            cases h' with
            | zero => exact Or.inl ⟨rfl, hp⟩
            | succ h'' => exact Or.inr ⟨by omega, hp⟩),
        fun d => ⟨FromPastWith.last seed _ role _ d priv hnc ⟨l, r, rfl⟩, ⟨[_], rfl⟩⟩⟩

private theorem forsOpen_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (s : Stateless.Site) (i : Nat) :
    (Oracle.forsOpen (query role) seed (seedNode skWord) s i).ChunkBackedPost skWord prfWord seed past
      (fun nodes tr => nodes.length = Params.forsHeight + 1 ∧
        (∀ (hv : 0 < nodes.length), FromPastWith seed tr (nodes[0]'hv) (fun inp => ∃ sk : Node,
          inp = paddedSeed seed ++ statelessAddressBytes s.position (.forsPrf s.keypair.toUInt32 i.toUInt32) ++ sk.val)) ∧
        (∀ k (_hk : k < Params.forsHeight) (hb : 1 + k < nodes.length),
          FromPastWith seed tr (nodes[1 + k]'hb)
            (forsPred seed s k (if (i / 2 ^ k) % 2 = 0 then (i / 2 ^ k) + 1 else (i / 2 ^ k) - 1))) ∧
        ∃ extra, tr = past ++ extra) := by
  unfold Oracle.forsOpen
  dsimp only
  have hsec : ∀ (j : Nat) (p : Trace),
      (Oracle.tweak (query role) seed s.position (.forsPrf s.keypair.toUInt32 j.toUInt32)
        (seedNode skWord).val).ChunkBackedPost skWord prfWord seed p
        (fun node tr => FromPastWith seed tr node (fun inp => ∃ sk : Node,
          inp = paddedSeed seed ++ statelessAddressBytes s.position (.forsPrf s.keypair.toUInt32 j.toUInt32) ++ sk.val) ∧
          ∃ extra, tr = p ++ extra) := by
    intro j p
    unfold Oracle.tweak
    have hpre : (paddedSeed seed ++
        statelessAddressBytes s.position (.forsPrf s.keypair.toUInt32 j.toUInt32)).length = 86 := by
      have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
      have ha : (statelessAddressBytes s.position (.forsPrf s.keypair.toUInt32 j.toUInt32)).length = 22 := rfl
      simp [hp, ha]
    have hnc : ¬ IsControlOrRootInput seed
        (paddedSeed seed ++ statelessAddressBytes s.position (.forsPrf s.keypair.toUInt32 j.toUInt32) ++ (seedNode skWord).val) :=
      not_controlOrRoot_addressed _ _ _ rfl (by simp [(seedNode skWord).property])
        (by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields])
        (fun h' => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h')
        (fun h' => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h')
    refine ⟨fun _ => Or.inl (seedSkQueryMatch_addressed skWord _ hpre),
      fun d => ⟨FromPastWith.last seed _ role _ d priv hnc ⟨seedNode skWord, rfl⟩, ⟨[_], rfl⟩⟩⟩
  have hleaf : ∀ (j : Nat) (p : Trace),
      ((Oracle.tweak (query role) seed s.position (.forsPrf s.keypair.toUInt32 j.toUInt32)
          (seedNode skWord).val) >>= fun v =>
        Oracle.forsHash (query role) seed s 0 j v.val).ChunkBackedPost skWord prfWord seed p
        (fun node tr => FromPastWith seed tr node (forsPred seed s 0 j) ∧ ∃ extra, tr = p ++ extra) := by
    intro j p
    apply (hsec j p).bind
    intro v tr1 ⟨fv, e1, ht1⟩
    apply (forsHash_chunkBacked skWord prfWord role priv tr1 seed s j v fv).mono
    intro node tr2 ⟨fn, e2, ht2⟩
    exact ⟨fn, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
  apply (hsec i past).bind
  intro v tr1 ⟨fv, e1, ht1⟩
  apply (path_chunkBacked skWord prfWord seed Params.forsHeight (forsPred seed s) hleaf
    (fun h j p l r hpos _ fl _ => forsParent_chunkBacked skWord prfWord role priv p seed s h j hpos l r fl)
    Params.forsHeight 0 i tr1 (by omega)).bind
  intro auth tr2 ⟨hlen, fauth, e2, ht2⟩
  refine ⟨by simp [hlen], ?_, ?_,
    ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
  · intro _; rw [ht2]; exact fv.mono
  · intro k _hb1 _hb2
    simp only [Nat.add_comm 1 k, List.getElem_cons_succ, Nat.zero_add] at fauth ⊢
    exact fauth k (by omega)

private def ForsFlatInv (seed : Node) (s : Stateless.Site) (past : Trace) :
    List Nat → List Node → Prop
  | [], [] => True
  | i :: is, vs =>
      Params.forsHeight + 1 ≤ vs.length ∧
      (∀ (hv : 0 < vs.length), FromPastWith seed past (vs[0]'hv) (fun inp => ∃ sk : Node,
        inp = paddedSeed seed ++ statelessAddressBytes s.position (.forsPrf s.keypair.toUInt32 i.toUInt32) ++ sk.val)) ∧
      (∀ k (_hk : k < Params.forsHeight),
        ∀ (hb : 1 + k < vs.length),
          FromPastWith seed past (vs[1 + k]'hb)
            (forsPred seed s k (if (i / 2 ^ k) % 2 = 0 then (i / 2 ^ k) + 1 else (i / 2 ^ k) - 1))) ∧
      ForsFlatInv seed s past is (vs.drop (Params.forsHeight + 1))
  | _, _ => False

private theorem forsFlatInv_mono {seed : Node} {s : Stateless.Site} {past extra : Trace} :
    ∀ {is : List Nat} {vs : List Node},
      ForsFlatInv seed s past is vs → ForsFlatInv seed s (past ++ extra) is vs
  | [], [], h => h
  | [], _ :: _, h => by unfold ForsFlatInv at h; exact False.elim h
  | _ :: _, [], h => by unfold ForsFlatInv at h; simp at h
  | i :: is, v :: vs, ⟨hlen, hv0, hauth, hrest⟩ =>
      ⟨hlen, fun hv => (hv0 hv).mono, fun k hk hb => (hauth k hk hb).mono, forsFlatInv_mono hrest⟩

private theorem forest_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (seed : Node) (s : Stateless.Site) :
    ∀ (is : List Nat) (vs : List Node) (past : Trace),
      ForsFlatInv seed s past is vs →
      (Oracle.forest (query role) seed s is vs).ChunkBackedPost skWord prfWord seed past
        (fun roots tr => roots.length = is.length ∧
          (∀ r ∈ roots, FromPastWith seed tr r (fun inp => ∃ (i : Nat) (l r' : Node),
            inp = paddedSeed seed ++
              statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 Params.forsHeight.toUInt32 i.toUInt32) ++
              (l.val ++ r'.val))) ∧
          ∃ extra, tr = past ++ extra)
  | [], [], past, _ => ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), ⟨[], by simp⟩⟩
  | [], _ :: _, _, h => by unfold ForsFlatInv at h; exact False.elim h
  | _ :: _, [], _, h => by unfold ForsFlatInv at h; simp at h
  | i :: is, v :: vs, past, ⟨hlen, hv0, hauth, hrest⟩ => by
      simp only [Oracle.forest]
      have fv : FromPastWith seed past v (fun inp => ∃ sk : Node,
          inp = paddedSeed seed ++ statelessAddressBytes s.position (.forsPrf s.keypair.toUInt32 i.toUInt32) ++ sk.val) :=
        hv0 (Nat.succ_pos _)
      apply (forsHash_chunkBacked skWord prfWord role priv past seed s i v fv).bind
      intro leaf tr1 ⟨fleaf, e1, ht1⟩
      have fauth : ∀ k (hk : k < (vs.take Params.forsHeight).length),
          FromPastWith seed tr1 ((vs.take Params.forsHeight)[k]'hk)
            (forsPred seed s (0 + k) (if (i / 2 ^ k) % 2 = 0 then (i / 2 ^ k) + 1 else (i / 2 ^ k) - 1)) := by
        intro k hk
        have hk' : k < Params.forsHeight := by
          have := List.length_take_le Params.forsHeight vs; omega
        rw [List.getElem_take, ht1]
        have hidx : vs[k]'(by simp at hlen ⊢; omega) = (v :: vs)[1 + k]'(by simp at hlen ⊢; omega) := by
          simp only [Nat.add_comm 1 k, List.getElem_cons_succ]
        rw [hidx]
        simpa only [Nat.zero_add] using (hauth k hk' (by simp at hlen ⊢; omega)).mono
      apply (climb_chunkBacked skWord prfWord seed (forsPred seed s)
        (fun h j p l r hpos fl _ => forsParent_chunkBacked skWord prfWord role priv p seed s h j hpos l r fl)
        (vs.take Params.forsHeight) 0 i tr1 leaf fleaf fauth).bind
      intro root tr2 ⟨froot, e2, ht2⟩
      have hdrop : ForsFlatInv seed s tr2 is (vs.drop Params.forsHeight) := by
        have hdrop' : (v :: vs).drop (Params.forsHeight + 1) = vs.drop Params.forsHeight := rfl
        rw [← hdrop', ht2, ht1]
        exact forsFlatInv_mono (forsFlatInv_mono hrest)
      apply (forest_chunkBacked skWord prfWord role priv seed s is (vs.drop Params.forsHeight) tr2 hdrop).bind
      intro roots tr3 ⟨hrlen, froots, e3, ht3⟩
      refine ⟨by simp [hrlen], ?_,
        ⟨e1 ++ e2 ++ e3, by rw [ht3, ht2, ht1]; simp [List.append_assoc]⟩⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hmem
      · rw [ht3]
        have froot' : FromPastWith seed tr2 u (fun inp => ∃ (i : Nat) (l r' : Node),
            inp = paddedSeed seed ++
              statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 Params.forsHeight.toUInt32 i.toUInt32) ++
              (l.val ++ r'.val)) := by
          apply froot.weaken
          intro inp hp
          have hlen13 : 0 + (vs.take Params.forsHeight).length = Params.forsHeight := by
            rw [Nat.zero_add, List.length_take_of_le (by simp at hlen; omega)]
          rw [hlen13] at hp
          exact ⟨i / 2 ^ (vs.take Params.forsHeight).length, hp⟩
        exact froot'.mono
      · exact froots u hmem

private theorem recoverForest_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (sel : Stateless.Selection) (sig : List Node)
    (hnonempty : 0 < sel.indices.length)
    (hinv : ForsFlatInv seed sel.bottom past sel.indices sig) :
    (Oracle.recoverForest (query role) seed sel sig).ChunkBackedPost skWord prfWord seed past
      (fun _ tr => ∃ extra, tr = past ++ extra) := by
  unfold Oracle.recoverForest Oracle.tweak
  apply (forest_chunkBacked skWord prfWord role priv seed sel.bottom sel.indices sig past hinv).bind
  intro roots tr1 ⟨hrlen, froots, e1, ht1⟩
  have hpre : (paddedSeed seed ++
      statelessAddressBytes sel.bottom.position (.forsRoots sel.bottom.keypair.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes sel.bottom.position (.forsRoots sel.bottom.keypair.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  have hpos : 0 < roots.length := by omega
  have hr0 := froots roots[0] (List.getElem_mem hpos)
  refine ⟨fun _ => StopChunkBacked.of_fromPastWith hr0 (mem_stopChunks_at86_list _ roots hpre hpos)
      (fun _ hp => .forsRoots sel.bottom.position sel.bottom.keypair.toUInt32 roots hp rfl),
    fun _ => ⟨e1 ++ [_], by rw [ht1, List.append_assoc]⟩⟩

private theorem selection_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (past : Trace)
    (pk : StatefulPublicKey) (r : Node) (framed : Bytes)
    (fr : FromPastWith pk.seed past r (fun inp => ∃ (prf : Node) (inner : Digest),
      inp = (((prf.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++ inner.val))) :
    (Oracle.selection (query role) pk r framed).ChunkBackedPost skWord prfWord pk.seed past
      (fun sel tr => sel.indices.length = Params.forsTrees ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.selection
  simp only [query, Bind.bind, Functor.map, Query.bind]
  refine ⟨fun _ => StopChunkBacked.of_fromPastWith fr (by
      simpa [List.append_assoc] using mem_stopChunks_head r _)
      (fun _ hp => .slSelInner r pk.slRoot framed hp rfl (by simp [List.append_assoc])),
    fun inner => ?_⟩
  dsimp only
  have fr' := fr.mono (extra := [⟨role, r.val ++ pk.seed.val ++ pk.slRoot.val ++ framed, inner⟩])
  refine ⟨fun _ => StopChunkBacked.of_fromPastWith fr' (by
      simpa [List.append_assoc] using mem_stopChunks_head r _)
      (fun _ hp => .slSelOuter r inner hp rfl (by simp [List.append_assoc])),
    fun d => ⟨by simp [Stateless.selectDigest, Stateless.digits, Params.forsTrees],
      ⟨[_, _], by rw [List.append_assoc]; rfl⟩⟩⟩

private theorem twDigits_le (msg : Node) : ∀ d ∈ Stateless.twDigits msg, d ≤ 15 := by
  intro d hd
  unfold Stateless.twDigits Stateless.digits at hd
  simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_range] at hd
  rcases hd with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> omega

private theorem xmss_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (s : Stateless.Site) (msg : Node) (sig : List Node)
    (hlen : sig.length = 35 + Params.xmssHeight)
    (hchains : ∀ k (hk : k < 35),
      FromPastWith seed past (sig[k]'(by omega)) (slChainPred seed s k ((Stateless.twDigits msg)[k]'(by
        have := Stateless.twDigits_length msg; omega))))
    (hauth : ∀ k (hk : k < Params.xmssHeight),
      FromPastWith seed past (sig[35 + k]'(by omega))
        (slXmssAtPred seed s.position k (if (s.keypair / 2 ^ k) % 2 = 0 then (s.keypair / 2 ^ k) + 1 else (s.keypair / 2 ^ k) - 1))) :
    (Oracle.xmss (query role) seed s msg sig).ChunkBackedPost skWord prfWord seed past
      (fun _ tr => ∃ extra, tr = past ++ extra) := by
  unfold Oracle.xmss Oracle.tweak
  have htw : (Stateless.twDigits msg).length = 35 := Stateless.twDigits_length msg
  have ftake : ∀ k (hk : k < min (Stateless.twDigits msg).length (sig.take 35).length),
      FromPastWith seed past ((sig.take 35)[k]'(by omega))
        (slChainPred seed s (0 + k) ((Stateless.twDigits msg)[k]'(by omega))) := by
    intro k hk
    rw [List.getElem_take]
    simpa using hchains k (by rw [htw] at hk; omega)
  apply (endpoints_chunkBacked skWord prfWord seed (slChainPred seed s)
    (fun c j p v fv => slStep_chunkBacked skWord prfWord role priv p seed s c j v fv)
    (Stateless.twDigits msg) (sig.take 35) 0 past (twDigits_le msg) ftake).bind
  intro tips tr1 ⟨htlen, ftips, e1, ht1⟩
  have hpos : 0 < tips.length := by
    have : (sig.take 35).length = 35 := List.length_take_of_le (by omega)
    omega
  have htipsLen : tips.length = 35 := by
    have : (sig.take 35).length = 35 := List.length_take_of_le (by omega)
    omega
  have hpre : (paddedSeed seed ++
      statelessAddressBytes s.position (.wotsPk s.keypair.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes s.position (.wotsPk s.keypair.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  have ht0 : FromPastWith seed tr1 tips[0] (slChainPred seed s 0 15) := by
    simpa using ftips 0 hpos
  have hnc : ¬ IsControlOrRootInput seed
      (paddedSeed seed ++ statelessAddressBytes s.position (.wotsPk s.keypair.toUInt32) ++ tips.flatMap Subtype.val) :=
    not_controlOrRoot_addressed _ _ _ rfl (by rw [flatMap_nodes_length]; omega)
      (by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields])
      (fun h' => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h')
      (fun h' => by simp [statelessAddressBytes, packAddress_get9, StatelessRole.fields] at h')
  simp only [query, Bind.bind, Functor.map, Query.bind]
  refine ⟨fun _ => StopChunkBacked.of_fromPastWith ht0 (mem_stopChunks_at86_list _ tips hpre hpos)
      (fun _ hp => .slWotsPk s.position s.keypair tips htipsLen hp rfl),
    fun d => ?_⟩
  let row := Entry.mk role (paddedSeed seed ++ statelessAddressBytes s.position (.wotsPk s.keypair.toUInt32) ++ tips.flatMap Subtype.val) d
  have fleaf : FromPastWith seed (tr1 ++ [row]) (truncate16 d) (slXmssAtPred seed s.position 0 s.keypair) :=
    FromPastWith.last seed _ role _ d priv hnc ⟨tips, htipsLen, rfl⟩
  have fdrop : ∀ k (hk : k < (sig.drop 35).length),
      FromPastWith seed (tr1 ++ [row]) ((sig.drop 35)[k]'hk)
        (slXmssAtPred seed s.position (0 + k) (if (s.keypair / 2 ^ k) % 2 = 0 then (s.keypair / 2 ^ k) + 1 else (s.keypair / 2 ^ k) - 1)) := by
    intro k hk
    have hk' : k < Params.xmssHeight := by simp only [List.length_drop, hlen] at hk; omega
    rw [List.getElem_drop, ht1]
    simpa using ((hauth k hk').mono).mono
  apply (climb_chunkBacked_top skWord prfWord seed Params.xmssHeight (slXmssAtPred seed s.position)
    (fun h j p l r hpos hlt fl _ => slParent_chunkBacked skWord prfWord role priv p seed s.position h j hpos hlt l r fl)
    (fun j p l r fl _ => slParent_chunkBacked_top skWord prfWord role p seed s.position Params.xmssHeight j (by decide) l r fl)
    (sig.drop 35) 0 s.keypair (tr1 ++ [row]) (truncate16 d) (by simp [hlen]) fleaf fdrop).mono
  intro _ tr2 ⟨e2, ht2⟩
  exact ⟨e1 ++ [row] ++ e2, by rw [ht2, ht1]; simp [List.append_assoc]⟩

private theorem signLayers_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (seed : Node) :
    ∀ (sites : List Stateless.Site) (msg : Node) (past : Trace),
      (Oracle.signLayers (query role) seed (seedNode skWord) msg sites).ChunkBackedPost
        skWord prfWord seed past (fun _ _ => True)
  | [], _, _ => trivial
  | s :: ss, msg, past => by
      simp only [Oracle.signLayers]
      apply (chains_chunkBacked skWord prfWord seed (slChainPred seed s)
        (fun c p => slSecret_chunkBacked skWord prfWord role priv p seed s c)
        (fun c j p v fv => slStep_chunkBacked skWord prfWord role priv p seed s c j v fv)
        (Stateless.twDigits msg) 0 past).bind
      intro vs tr1 ⟨hvlen, fvs, _, _⟩
      apply (path_chunkBacked skWord prfWord seed (Params.xmssHeight - 1) (slXmssAtPred seed s.position)
        (fun i p => slLeaf_chunkBacked skWord prfWord role priv p seed s.position i)
        (fun h j p l r hpos hle fl _ => slParent_chunkBacked skWord prfWord role priv p seed s.position h j
          hpos (by simp only [Params.xmssHeight] at hle ⊢; omega) l r fl)
        Params.xmssHeight 0 s.keypair tr1 (by simp [Params.xmssHeight])).bind
      intro auth tr2 ⟨halen, fauth, e2, ht2⟩
      have hsigLen : (vs ++ auth).length = 35 + Params.xmssHeight := by
        have htw : (Stateless.twDigits msg).length = 35 := Stateless.twDigits_length msg
        simp [hvlen, htw, halen]
      have hchains : ∀ k (hk : k < 35),
          FromPastWith seed tr2 ((vs ++ auth)[k]'(by omega))
            (slChainPred seed s k ((Stateless.twDigits msg)[k]'(by
              have := Stateless.twDigits_length msg; omega))) := by
        intro k hk
        have hkv : k < vs.length := by
          have := Stateless.twDigits_length msg; omega
        rw [List.getElem_append_left hkv, ht2]
        simpa using (fvs k hkv (by omega)).mono
      have hauth' : ∀ k (hk : k < Params.xmssHeight),
          FromPastWith seed tr2 ((vs ++ auth)[35 + k]'(by omega))
            (slXmssAtPred seed s.position k (if (s.keypair / 2 ^ k) % 2 = 0 then (s.keypair / 2 ^ k) + 1 else (s.keypair / 2 ^ k) - 1)) := by
        intro k hk
        have hvs35 : vs.length = 35 := by
          have := Stateless.twDigits_length msg; omega
        have hka : k < auth.length := by omega
        rw [List.getElem_append_right (by omega)]
        simp only [hvs35, Nat.add_sub_cancel_left]
        simpa using fauth k hka
      apply (xmss_chunkBacked skWord prfWord role priv tr2 seed s msg (vs ++ auth) hsigLen hchains hauth').bind
      intro root tr3 _
      exact (signLayers_chunkBacked skWord prfWord role priv seed ss root tr3).bind
        (fun _ _ _ => trivial)

private theorem slSign_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (k : StatefulSecretKey) (hsk : k.skSeed = seedNode skWord) (hprf : k.skPrf = seedNode prfWord)
    (f : Bytes) (hf : 18 ≤ f.length) (rand : Option Node) :
    (Oracle.slSign (query role) k f rand).ChunkBackedPost skWord prfWord k.publicKey.seed past
      (fun _ _ => True) := by
  unfold Oracle.slSign
  have hmin : 25 ≤ ((rand.getD k.publicKey.seed).val ++ f).length := by
    simp [(rand.getD k.publicKey.seed).property]; omega
  rw [hprf, hsk]
  apply (hmac_chunkBacked skWord prfWord k.publicKey.seed role priv past 0 (Or.inl rfl) _ hmin).bind
  intro r tr1 ⟨fr, _, _⟩
  apply (selection_chunkBacked skWord prfWord role tr1 k.publicKey r f fr).bind
  intro sel tr2 ⟨hsel, _, _⟩
  have hmap : ∀ (is : List Nat) (p : Trace),
      (is.mapM (Oracle.forsOpen (query role) k.publicKey.seed (seedNode skWord) sel.bottom)).ChunkBackedPost
        skWord prfWord k.publicKey.seed p
        (fun fs tr => ForsFlatInv k.publicKey.seed sel.bottom tr is fs.flatten ∧ ∃ extra, tr = p ++ extra) := by
    intro is
    induction is with
    | nil => intro p; exact ⟨trivial, ⟨[], by simp⟩⟩
    | cons idx rest ih =>
        intro p
        simp only [List.mapM_cons]
        apply (forsOpen_chunkBacked skWord prfWord role priv p k.publicKey.seed sel.bottom idx).bind
        intro one trA ⟨h1, hv0, hauth, e1, ht1⟩
        apply (ih trA).bind
        intro more trB ⟨hrest, e2, ht2⟩
        refine ⟨?_, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
        rw [List.flatten_cons]
        have hlen : Params.forsHeight + 1 ≤ (one ++ more.flatten).length := by
          simp [h1]
        have hdrop : (one ++ more.flatten).drop (Params.forsHeight + 1) = more.flatten := by
          rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
        refine ⟨hlen, ?_, ?_, ?_⟩
        · intro hv
          rw [List.getElem_append_left (by omega), ht2]
          exact (hv0 (by omega)).mono
        · intro k' hk' hb
          rw [List.getElem_append_left (by omega), ht2]
          exact (hauth k' hk' (by omega)).mono
        · rw [hdrop]; exact hrest
  apply (hmap sel.indices tr2).bind
  intro fs tr3 ⟨hfinv, _, _⟩
  have hpos : 0 < sel.indices.length := by rw [hsel]; decide
  apply (recoverForest_chunkBacked skWord prfWord role priv tr3 k.publicKey.seed sel fs.flatten hpos hfinv).bind
  intro root tr4 _
  exact (signLayers_chunkBacked skWord prfWord role priv k.publicKey.seed sel.sites root tr4).bind
    (fun _ _ _ => trivial)

private theorem boundMessage_length {ctx : Bytes} {root : Node} {msg f : Bytes}
    (hok : boundMessage ctx root msg = .ok f) : 18 ≤ f.length := by
  unfold boundMessage at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · cases hok
      simp [root.property]; omega

private theorem sign_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (msg ctx : Bytes) (k : StatefulSecretKey)
    (hsk : k.skSeed = seedNode skWord) (hprf : k.skPrf = seedNode prfWord)
    (hdepth : k.layout.depth < 255)
    (counter : Option UInt64) (rand : Option Node) :
    (Oracle.sign (query role) msg ctx k counter rand).ChunkBackedPost skWord prfWord k.publicKey.seed past
      (fun _ _ => True) := by
  unfold Oracle.sign
  split
  · trivial
  · cases counter.bind (fun q => k.layout.select q.toNat) with
    | some loc =>
      cases hbm : boundMessage ctx k.publicKey.slRoot msg with
      | error _ => trivial
      | ok f =>
          exact sfSign_chunkBacked skWord prfWord role priv past k hsk hprf hdepth loc f
            (boundMessage_length hbm)
    | none =>
      cases hbm : boundMessage ctx k.publicKey.sfRoot msg with
      | error _ => trivial
      | ok f =>
          exact (slSign_chunkBacked skWord prfWord role priv past k hsk hprf f
            (boundMessage_length hbm) rand).bind (fun _ _ _ => trivial)

private theorem generateKey_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (l : Layout) (hdepth : l.depth < 255) :
    (Oracle.generateKey (query role) (seedNode skWord) (seedNode prfWord) seed l).ChunkBackedPost
      skWord prfWord seed past
      (fun k _ => k.skSeed = seedNode skWord ∧ k.skPrf = seedNode prfWord ∧
        k.publicKey.seed = seed ∧ k.layout = l) := by
  unfold Oracle.generateKey
  have hslTree : (Oracle.tree
      (fun i => Oracle.slLeaf (query role) seed (seedNode skWord) ⟨4, 0⟩ i)
      (Oracle.slParent (query role) seed ⟨4, 0⟩) Params.xmssHeight 0).ChunkBackedPost
      skWord prfWord seed past (fun _ _ => True) := by
    change (Oracle.tree
      (fun i => Oracle.slLeaf (query role) seed (seedNode skWord) ⟨4, 0⟩ i)
      (Oracle.slParent (query role) seed ⟨4, 0⟩) (8 + 1) 0).ChunkBackedPost
      skWord prfWord seed past (fun _ _ => True)
    simp only [Oracle.tree]
    apply (tree_chunkBacked skWord prfWord seed 8 (slXmssAtPred seed ⟨4, 0⟩)
      (fun i p => slLeaf_chunkBacked skWord prfWord role priv p seed ⟨4, 0⟩ i)
      (fun h j p l' r' hpos hle fl _ => slParent_chunkBacked skWord prfWord role priv p seed ⟨4, 0⟩ h j
        hpos (by simp only [Params.xmssHeight]; omega) l' r' fl)
      8 0 past (by omega)).bind
    intro l' tr1 ⟨fl, _, _⟩
    apply (tree_chunkBacked skWord prfWord seed 8 (slXmssAtPred seed ⟨4, 0⟩)
      (fun i p => slLeaf_chunkBacked skWord prfWord role priv p seed ⟨4, 0⟩ i)
      (fun h j p l'' r'' hpos hle fl'' _ => slParent_chunkBacked skWord prfWord role priv p seed ⟨4, 0⟩ h j
        hpos (by simp only [Params.xmssHeight]; omega) l'' r'' fl'')
      8 1 tr1 (by omega)).bind
    intro r' tr2 ⟨_, _, ht2⟩
    have fl' : FromPastWith seed tr2 l' (slXmssAtPred seed ⟨4, 0⟩ (9 - 1) (2 * 0)) := by
      rw [ht2]; exact fl.mono
    exact (slParent_chunkBacked_top skWord prfWord role tr2 seed ⟨4, 0⟩ 9 0 (by decide) l' r' fl').mono
      (fun _ _ _ => trivial)
  apply hslTree.bind
  intro sl tr1 _
  let base : StatefulSecretKey := ⟨seedNode skWord, seedNode prfWord, l, ⟨seed, sl, seed⟩⟩
  have hfxTop : (Oracle.fxValue (query role) base Fxmss.root l.depth).ChunkBackedPost
      skWord prfWord seed tr1 (fun _ _ => True) := by
    cases hd : l.depth with
    | zero =>
        exact (sfLeaf_chunkBacked skWord prfWord role priv tr1 base rfl Fxmss.root).mono
          (fun _ _ _ => trivial)
    | succ m =>
        simp only [Oracle.fxValue]
        split
        · exact (sfLeaf_chunkBacked skWord prfWord role priv tr1 base rfl Fxmss.root).mono
            (fun _ _ _ => trivial)
        · apply (fxValue_chunkBacked skWord prfWord role priv base rfl m (Fxmss.child Fxmss.root 0) tr1
              (by simp [Fxmss.child, Fxmss.root]) (by simp [Fxmss.child, Fxmss.root]; omega)).bind
          intro l' tr2 ⟨fl, _, _⟩
          apply (fxValue_chunkBacked skWord prfWord role priv base rfl m (Fxmss.child Fxmss.root 1) tr2
              (by simp [Fxmss.child, Fxmss.root]) (by simp [Fxmss.child, Fxmss.root]; omega)).bind
          intro r' tr3 ⟨_, _, ht3⟩
          have fl' : FromPastWith seed tr3 l' (sfFxPred seed (Fxmss.child Fxmss.root 0)) := by
            rw [ht3]; exact fl.mono
          exact (parentHash_chunkBacked_top skWord prfWord role tr3 seed Fxmss.root l' r' fl').mono
            (fun _ _ _ => trivial)
  apply hfxTop.bind
  intro _ _ _
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem interact_chunkBacked (skWord prfWord : Fin SeedRange)
    (k : StatefulSecretKey) (hsk : k.skSeed = seedNode skWord) (hprf : k.skPrf = seedNode prfWord)
    (hdepth : k.layout.depth < 255) (b : Budget) :
    ∀ (fuel : Nat) (t : Transcript) (prog : Program) (past : Trace),
      (interact k b fuel t prog).ChunkBackedPost skWord prfWord k.publicKey.seed past (fun _ _ => True)
  | 0, _, _, _ => trivial
  | n + 1, t, .finish x, past => by
      simp only [interact]
      exact (Query.ChunkBackedPost.of_ordOnly (ordOnly_verify x.message x.signature x.context k.publicKey.bytes)).bind
        (fun _ _ _ => trivial)
  | n + 1, t, .hash bs next, past => by
      simp only [interact]
      split
      · trivial
      · exact (Query.ChunkBackedPost.of_ordOnly (OrdOnly.ask rfl (fun _ => .done _))).bind
          (fun d tr _ => interact_chunkBacked skWord prfWord k hsk hprf hdepth b n _ (next d) tr)
  | n + 1, t, .sign req next, past => by
      simp only [interact]
      split
      all_goals
        split
        · trivial
        · exact (sign_chunkBacked skWord prfWord .signing rfl _ req.message req.context k hsk hprf hdepth _ req.randomness).bind
            (fun ans tr _ => interact_chunkBacked skWord prfWord k hsk hprf hdepth b n _ (next ans) tr)

attribute [local irreducible] Oracle.generateKey

/-- Every private hash call in the full Bitcoin security game is backed by
    `skSeed`, `skPrf`, or an aligned `stopChunks` slice of an earlier non-control,
    non-root private reply. -/
theorem game_chunkBacked
    (l : Layout) (hdepth : l.depth < 255) (b : Budget) (A : Adversary n) (e : Fin (2^384)) (r : Fin n) :
    (game l b A e r).ChunkBackedPost (splitSeed e).1 (splitSeed e).2.1 (seedNode (splitSeed e).2.2) [] (fun _ _ => True) := by
  rw [← join_split_seed e, game_joinSeed_eq_seedGameProgram, split_join_seed]
  unfold seedGameProgram
  apply (generateKey_chunkBacked (splitSeed e).1 (splitSeed e).2.1 .keygen rfl [] _ l hdepth).bind
  intro k tr1 ⟨hkSk, hkPrf, hkSeed, hkLay⟩
  rw [← hkSeed]
  apply (interact_chunkBacked (splitSeed e).1 (splitSeed e).2.1 k hkSk hkPrf (hkLay ▸ hdepth) b _ _ _ tr1).bind
  intro res tr2 _
  exact Query.ChunkBackedPost.of_ordOnly (ordOnly_finish k.publicKey res)

/-- Extract `StopChunkBacked` for every private row of any sampled run of a
    `ChunkBackedPost` program. -/
theorem sampled_chunkBacked_row {skWord prfWord : Fin SeedRange} {seed : Node}
    {P : α → Trace → Prop} {p : Query α} {start last : Table}
    {out : α} {tr past : Trace}
    (backed : p.ChunkBackedPost skWord prfWord seed past P)
    (run : p.sample start = some (out, tr, last)) :
    ∀ {i : Nat} (hi : i < tr.length),
      ordinary tr[i].phase = false →
      StopChunkBacked skWord prfWord seed (past ++ tr.take i) tr[i].input := by
  induction p generalizing start past tr with
  | done v =>
      simp only [Query.sample, Option.some.injEq, Prod.mk.injEq] at run
      rcases run with ⟨_, rfl, _⟩
      intro i hi; simp at hi
  | ask role a next ih =>
      simp only [Query.sample] at run
      cases hans : start.answer a with
      | none => simp [hans] at run
      | some pair =>
          rcases pair with ⟨d, mid⟩
          simp only [hans, Bind.bind, Option.bind] at run
          cases htail : (next d).sample mid with
          | none => simp [htail] at run
          | some res =>
              rcases res with ⟨out', rest, last'⟩
              simp only [htail, Pure.pure, Option.some.injEq, Prod.mk.injEq] at run
              rcases run with ⟨rfl, rfl, rfl⟩
              intro i hi hpriv
              cases i with
              | zero =>
                  simpa using backed.1 hpriv
              | succ j =>
                  have hj : j < rest.length := by simpa using hi
                  have hrec := ih d (backed.2 d) htail hj hpriv
                  simpa [List.take_succ_cons, List.append_assoc] using hrec

/-- Every private row of a sampled Bitcoin game is `StopChunkBacked` at its
    exact chronological prefix. -/
theorem sampled_game_private_row_stopChunkBacked
    {l : Layout} (hdepth : l.depth < 255) {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some (out, tr, last))
    {i : Nat} (hi : i < tr.length)
    (priv : ordinary tr[i].phase = false) :
    StopChunkBacked (splitSeed e).1 (splitSeed e).2.1 (seedNode (splitSeed e).2.2) (tr.take i) tr[i].input := by
  simpa using sampled_chunkBacked_row (game_chunkBacked l hdepth b A e r) run hi priv

end Shrincs.Security.ROM.FirstHidden
