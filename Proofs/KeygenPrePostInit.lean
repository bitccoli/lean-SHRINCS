import Proofs.PreOrPostDispatch
import Proofs.Depth8PatchedPublic

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Stateless Work

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-! ### 1. Initial `PreDrawInv` on `insertAt idx dL rest` vs `insertAt idx dR rest` -/

private theorem insertAt_split {α : Type} :
    ∀ (idx : Nat) (d : α) (rest : List α), idx ≤ rest.length →
      insertAt idx d rest = rest.take idx ++ d :: rest.drop idx
  | 0, _, rest, _ => by cases rest <;> simp [insertAt]
  | k + 1, d, [], h => by simp at h
  | k + 1, d, x :: xs, h => by
      simp only [insertAt, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (insertAt_split k d xs (by simp at h; omega))

theorem preDrawInv_initial (rest : List Digest) (idx : Nat) (hidx : idx ≤ rest.length)
    (dL dR : Digest) :
    PreDrawInv (rest.length - idx + 1) rest dL dR ⟨[], insertAt idx dL rest⟩ ⟨[], insertAt idx dR rest⟩ [] [] := by
  refine ⟨rfl, rfl, cacheTraceExact_empty _,
    ⟨rest.take idx, rest.drop idx, insertAt_split idx dL rest hidx, insertAt_split idx dR rest hidx,
      by simp, fun d hd => List.mem_of_mem_take hd, fun d hd => List.mem_of_mem_drop hd⟩,
    fun _ _ h => by simp [List.lookup] at h,
    fun _ h _ => by simp [List.lookup] at h,
    fun _ h _ => by simp [List.lookup] at h⟩

/-! ### 2. `Oracle.generateKey` coupling under `PhaseInv` -/

private theorem addressed_swap_pair_kg {e : Fin (2^384)} {rest : List Digest} {dL dR : Digest} {b : Bool}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (seed : Node) (addr : Bytes) (haddr : addr.length = 22)
    (nsL nsR : List Node) (hns : ListNodeRelAt rest dL dR b nsL nsR) :
    paddedSeed seed ++ addr ++ nsR.flatMap Subtype.val =
      swapDraw dL dR (paddedSeed seed ++ addr ++ nsL.flatMap Subtype.val) ∧
    paddedSeed seed ++ addr ++ nsL.flatMap Subtype.val =
      swapDraw dR dL (paddedSeed seed ++ addr ++ nsR.flatMap Subtype.val) ∧
    (b = false → paddedSeed seed ++ addr ++ nsL.flatMap Subtype.val =
      paddedSeed seed ++ addr ++ nsR.flatMap Subtype.val) := by
  have ⟨h1, h2⟩ := hns.to_strict.swap_map goodL goodR
  refine ⟨?_, ?_, ?_⟩
  · rw [swapDraw_addressed_nodes dL dR seed addr haddr nsL, h1]
  · rw [swapDraw_addressed_nodes dR dL seed addr haddr nsR, h2]
  · intro hb; subst hb
    have heq : nsL = nsR := by
      clear h1 h2
      induction nsL generalizing nsR with
      | nil => cases nsR with | nil => rfl | cons _ _ => exact False.elim hns
      | cons x xs ih =>
          cases nsR with
          | nil => exact False.elim hns
          | cons y ys =>
              rcases hns with ⟨hx, hxs⟩
              rcases hx with ⟨rfl, _⟩ | ⟨hc, _⟩
              · exact congrArg (x :: ·) (ih (nsR := ys) hxs)
              · cases hc
    rw [heq]

private theorem addressed_secret_swap_kg {e : Fin (2^384)} {rest : List Digest} {dL dR : Digest}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (seed : Node) (addr : Bytes) (haddr : addr.length = 22) :
    paddedSeed seed ++ addr ++ (seedNode (splitSeed e).1).val =
      swapDraw dL dR (paddedSeed seed ++ addr ++ (seedNode (splitSeed e).1).val) ∧
    paddedSeed seed ++ addr ++ (seedNode (splitSeed e).1).val =
      swapDraw dR dL (paddedSeed seed ++ addr ++ (seedNode (splitSeed e).1).val) := by
  have hL : seedNode (splitSeed e).1 ≠ truncate16 dL := by
    intro h
    have hm : truncate16 dL ∈ badDrawTargets e rest := by rw [← h]; simp [badDrawTargets]
    simp [badDrawBool, hm] at goodL
  have hR : seedNode (splitSeed e).1 ≠ truncate16 dR := by
    intro h
    have hm : truncate16 dR ∈ badDrawTargets e rest := by rw [← h]; simp [badDrawTargets]
    simp [badDrawBool, hm] at goodR
  have h1 := swapDraw_addressed_nodes dL dR seed addr haddr [seedNode (splitSeed e).1]
  have h2 := swapDraw_addressed_nodes dR dL seed addr haddr [seedNode (splitSeed e).1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    beq_eq_false_iff_ne.mpr hL, beq_eq_false_iff_ne.mpr hR, Bool.false_eq_true, ↓reduceIte] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

private theorem mapM_nodeRelAt_kg
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {gL gR : α → Query Node}
    (hg : ∀ x b f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (gL x) (gR x) sL sR pastL pastR) :
    ∀ (xs : List α) b f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (ListNodeRelAt rest dL dR) f p
        (xs.mapM gL) (xs.mapM gR) sL sR pastL pastR
  | [], _, _, _, _, _, _, _, inv => PhaseCoupled.done trivial inv
  | x :: xs, b, f, p, sL, sR, pastL, pastR, inv => by
      simp only [List.mapM_cons]
      apply (hg x b f p sL sR pastL pastR inv).bind
      intro b1 vL vR f1 p1 s1L s1R p1L p1R _ hv inv1
      apply (mapM_nodeRelAt_kg hg xs b1 f1 p1 s1L s1R p1L p1R inv1).bind
      intro b2 vsL vsR f2 p2 s2L s2R p2L p2R hle2 hvs inv2
      exact PhaseCoupled.done ⟨hv.mono hle2, hvs⟩ inv2

private theorem slLeaf_kg_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (seed : Node) (pos : Position) (idx : Nat)
    {b : Bool} {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
      (Oracle.slLeaf (query .keygen) seed (seedNode (splitSeed e).1) pos idx)
      (Oracle.slLeaf (query .keygen) seed (seedNode (splitSeed e).1) pos idx) sL sR pastL pastR := by
  unfold Oracle.slLeaf
  have hchain : ∀ c b' f' p' uL uR qL qR,
      PhaseInv BadAnchor targetLen rest dL dR b' f' p' uL uR qL qR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b' (NodeRelAt rest dL dR) f' p'
        (Oracle.slSecret (query .keygen) seed (seedNode (splitSeed e).1) ⟨pos, idx⟩ c >>= fun v =>
          WotsC.walk (Oracle.slStep (query .keygen) seed ⟨pos, idx⟩ c) 0 v 15)
        (Oracle.slSecret (query .keygen) seed (seedNode (splitSeed e).1) ⟨pos, idx⟩ c >>= fun v =>
          WotsC.walk (Oracle.slStep (query .keygen) seed ⟨pos, idx⟩ c) 0 v 15) uL uR qL qR := by
    intro c b' f' p' uL uR qL qR inv'
    have ⟨hs1, hs2⟩ := addressed_secret_swap_kg goodL goodR seed
      (statelessAddressBytes pos (.wotsPrf idx.toUInt32 c.toUInt32)) rfl
    apply (inv'.coupled_priv_node releaseL releaseR .keygen rfl _ _ hs1 hs2 (fun _ => rfl)).bind
    intro b1 vL vR f1 p1 s1L s1R p1L p1R _ hv inv1
    exact PhaseCoupled.walk
      (fun j b2 wL wR f2 p2 s2L s2R p2L p2R hw inv2 => by
        unfold Oracle.slStep Oracle.tweak
        have ⟨h1, h2, h3⟩ := addressed_swap_pair_kg goodL goodR seed
          (statelessAddressBytes pos (.chain idx.toUInt32 c.toUInt32 j.toUInt32)) rfl [wL] [wR] ⟨hw, trivial⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1 h2 h3
        exact inv2.coupled_priv_node releaseL releaseR .keygen rfl _ _ h1 h2 h3)
      15 0 b1 vL vR f1 p1 s1L s1R p1L p1R hv inv1
  apply (mapM_nodeRelAt_kg hchain (List.range 35) b f p sL sR pastL pastR inv).bind
  intro b1 tsL tsR f1 p1 s1L s1R p1L p1R _ hts inv1
  unfold Oracle.tweak
  have ⟨h1, h2, h3⟩ := addressed_swap_pair_kg goodL goodR seed
    (statelessAddressBytes pos (.wotsPk idx.toUInt32)) rfl tsL tsR hts
  exact inv1.coupled_priv_node releaseL releaseR .keygen rfl _ _ h1 h2 h3

private theorem sfLeaf_kg_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (kL kR : StatefulSecretKey)
    (hskL : kL.skSeed = seedNode (splitSeed e).1) (hskR : kR.skSeed = seedNode (splitSeed e).1)
    (hseed : kL.publicKey.seed = kR.publicKey.seed) (hlay : kL.layout = kR.layout)
    (loc : Location) {b : Bool} {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
      (Oracle.sfLeaf (query .keygen) kL loc)
      (Oracle.sfLeaf (query .keygen) kR loc) sL sR pastL pastR := by
  unfold Oracle.sfLeaf
  have hchain : ∀ c b' f' p' sL' sR' pL' pR',
      PhaseInv BadAnchor targetLen rest dL dR b' f' p' sL' sR' pL' pR' →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b' (NodeRelAt rest dL dR) f' p'
        (Oracle.sfSecret (query .keygen) kL loc.position c >>= fun v =>
          WotsC.walk (Oracle.sfStep (query .keygen) kL.publicKey.seed loc.position c) 0 v 15)
        (Oracle.sfSecret (query .keygen) kR loc.position c >>= fun v =>
          WotsC.walk (Oracle.sfStep (query .keygen) kR.publicKey.seed loc.position c) 0 v 15)
        sL' sR' pL' pR' := by
    intro c b' f' p' sL' sR' pL' pR' inv'
    have hsec : Oracle.sfSecret (query .keygen) kL loc.position c =
        Oracle.sfSecret (query .keygen) kR loc.position c := by
      simp [Oracle.sfSecret, hskL, hskR, hseed, hlay]
    rw [hsec]
    have ⟨hs1, hs2⟩ := addressed_secret_swap_kg goodL goodR kR.publicKey.seed
      (addressBytes loc.position (.prf kR.layout.shape.tag kR.layout.depth.toUInt8 c.toUInt32)) rfl
    have hsecStep : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b' (NodeRelAt rest dL dR) f' p'
        (Oracle.sfSecret (query .keygen) kR loc.position c)
        (Oracle.sfSecret (query .keygen) kR loc.position c) sL' sR' pL' pR' := by
      unfold Oracle.sfSecret; rw [hskR]
      exact inv'.coupled_priv_node releaseL releaseR .keygen rfl _ _ hs1 hs2 (fun _ => rfl)
    apply hsecStep.bind
    intro b1 vL vR f1 p1 s1L s1R p1L p1R _ hv inv1
    rw [hseed]
    exact PhaseCoupled.walk
      (fun j b2 uL uR f2 p2 s2L s2R p2L p2R hu inv2 => by
        unfold Oracle.sfStep chainHash
        have ⟨h1, h2, h3⟩ := addressed_swap_pair_kg goodL goodR kR.publicKey.seed
          (addressBytes loc.position (.chain c.toUInt32 j.toUInt32)) rfl [uL] [uR] ⟨hu, trivial⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1 h2 h3
        exact inv2.coupled_priv_node releaseL releaseR .keygen rfl _ _ h1 h2 h3)
      15 0 b1 vL vR f1 p1 s1L s1R p1L p1R hv inv1
  apply (mapM_nodeRelAt_kg hchain (List.range 32) b f p sL sR pastL pastR inv).bind
  intro b1 tsL tsR f1 p1 s1L s1R p1L p1R _ hts inv1
  rw [hseed]
  have ⟨h1, h2, h3⟩ := addressed_swap_pair_kg goodL goodR kR.publicKey.seed
    (addressBytes loc.position .wotsPk) rfl tsL tsR hts
  exact inv1.coupled_priv_node releaseL releaseR .keygen rfl _ _ h1 h2 h3

private theorem fxValue_kg_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (kL kR : StatefulSecretKey)
    (hskL : kL.skSeed = seedNode (splitSeed e).1) (hskR : kR.skSeed = seedNode (splitSeed e).1)
    (hseed : kL.publicKey.seed = kR.publicKey.seed) (hlay : kL.layout = kR.layout) :
    ∀ (n : Nat) (loc : Location) b f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (Oracle.fxValue (query .keygen) kL loc n)
        (Oracle.fxValue (query .keygen) kR loc n) sL sR pastL pastR
  | 0, loc, _, _, _, _, _, _, _, inv =>
      sfLeaf_kg_coupled goodL goodR kL kR hskL hskR hseed hlay loc inv
  | n + 1, loc, b, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.fxValue, hlay]
      split
      · exact sfLeaf_kg_coupled goodL goodR kL kR hskL hskR hseed hlay loc inv
      · apply (fxValue_kg_coupled goodL goodR kL kR hskL hskR hseed hlay n (Fxmss.child loc 0)
          b f p sL sR pastL pastR inv).bind
        intro b1 lL lR f1 p1 s1L s1R p1L p1R _ hl inv1
        apply (fxValue_kg_coupled goodL goodR kL kR hskL hskR hseed hlay n (Fxmss.child loc 1)
          b1 f1 p1 s1L s1R p1L p1R inv1).bind
        intro b2 rL rR f2 p2 s2L s2R p2L p2R hle2 hr inv2
        rw [hseed]; unfold parentHash
        have ⟨h1, h2, h3⟩ := addressed_swap_pair_kg goodL goodR kR.publicKey.seed
          (addressBytes loc.position .tree) rfl [lL, rL] [lR, rR] ⟨hl.mono hle2, hr, trivial⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at h1 h2 h3
        exact inv2.coupled_priv_node releaseL releaseR .keygen rfl _ _
          (by simpa [List.append_assoc] using h1)
          (by simpa [List.append_assoc] using h2)
          (fun hb => by simpa [List.append_assoc] using h3 hb)

/-- Unified `Oracle.generateKey` coupling under `PhaseInv`: initializes `PreOrPostInv`
    at the end of keygen for BOTH `idx < depth8KeygenDraws` and `idx ≥ depth8KeygenDraws`,
    and proves `kL.publicKey = kR.publicKey` with both roots in `rest.map truncate16`. -/
theorem generateKey_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (hbad : ∀ a, IsControlOrRootInput (seedNode (splitSeed e).2.2) a → BadAnchor a)
    (layout : Layout) (hpos : 0 < layout.depth) (idx : Nat) (hidx : idx ≤ rest.length) :
    PrePostCoupled BadAnchor (rest.length - idx + 1) rest dL dR releaseL releaseR
      (fun kL kR => kL.skSeed = seedNode (splitSeed e).1 ∧ kR.skSeed = seedNode (splitSeed e).1 ∧
        kL.skPrf = seedNode (splitSeed e).2.1 ∧ kR.skPrf = seedNode (splitSeed e).2.1 ∧
        kL.publicKey = kR.publicKey ∧
        kR.publicKey.seed = seedNode (splitSeed e).2.2 ∧
        kR.publicKey.slRoot ∈ rest.map truncate16 ∧
        kR.publicKey.sfRoot ∈ rest.map truncate16 ∧
        kL.layout = layout ∧ kR.layout = layout) [] []
      (Oracle.generateKey (query .keygen)
        (seedNode (splitSeed e).1) (seedNode (splitSeed e).2.1) (seedNode (splitSeed e).2.2) layout)
      (Oracle.generateKey (query .keygen)
        (seedNode (splitSeed e).1) (seedNode (splitSeed e).2.1) (seedNode (splitSeed e).2.2) layout)
      ⟨[], insertAt idx dL rest⟩ ⟨[], insertAt idx dR rest⟩ [] [] := by
  let sk := seedNode (splitSeed e).1
  let prf := seedNode (splitSeed e).2.1
  let seed := seedNode (splitSeed e).2.2
  let tLen := rest.length - idx + 1
  have hinit : PhaseInv BadAnchor tLen rest dL dR false [] [] ⟨[], insertAt idx dL rest⟩ ⟨[], insertAt idx dR rest⟩ [] [] :=
    preDrawInv_initial rest idx hidx dL dR
  have hgen : PhaseCoupled BadAnchor tLen rest dL dR releaseL releaseR false
      (fun _ kL kR => kL.skSeed = sk ∧ kR.skSeed = sk ∧ kL.skPrf = prf ∧ kR.skPrf = prf ∧
        kL.publicKey = kR.publicKey ∧ kR.publicKey.seed = seed ∧
        kR.publicKey.slRoot ∈ rest.map truncate16 ∧ kR.publicKey.sfRoot ∈ rest.map truncate16 ∧
        kL.layout = layout ∧ kR.layout = layout)
      [] []
      (Oracle.generateKey (query .keygen) sk prf seed layout)
      (Oracle.generateKey (query .keygen) sk prf seed layout)
      ⟨[], insertAt idx dL rest⟩ ⟨[], insertAt idx dR rest⟩ [] [] := by
    unfold Oracle.generateKey
    have hslPar : ∀ h j b' lL lR rL rR f' p' uL uR qL qR,
        NodeRelAt rest dL dR b' lL lR → NodeRelAt rest dL dR b' rL rR →
        PhaseInv BadAnchor tLen rest dL dR b' f' p' uL uR qL qR →
        PhaseCoupled BadAnchor tLen rest dL dR releaseL releaseR b' (NodeRelAt rest dL dR) f' p'
          (Oracle.slParent (query .keygen) seed ⟨4, 0⟩ h j lL rL)
          (Oracle.slParent (query .keygen) seed ⟨4, 0⟩ h j lR rR) uL uR qL qR := by
      intro h j b' lL lR rL rR f' p' uL uR qL qR hl hr inv'
      unfold Oracle.slParent Oracle.tweak
      have ⟨hp1, hp2, hp3⟩ := addressed_swap_pair_kg goodL goodR seed
        (statelessAddressBytes ⟨4, 0⟩ (.xmss h.toUInt32 j.toUInt32)) rfl [lL, rL] [lR, rR] ⟨hl, hr, trivial⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at hp1 hp2 hp3
      exact inv'.coupled_priv_node releaseL releaseR .keygen rfl _ _
        (by simpa [List.append_assoc] using hp1) (by simpa [List.append_assoc] using hp2)
        (fun hb => by simpa [List.append_assoc] using hp3 hb)
    have hslTop : PhaseCoupled BadAnchor tLen rest dL dR releaseL releaseR false
        (fun _ slL slR => slL = slR ∧ slR ∈ rest.map truncate16) [] []
        (Oracle.tree (fun i => Oracle.slLeaf (query .keygen) seed sk ⟨4, 0⟩ i)
          (Oracle.slParent (query .keygen) seed ⟨4, 0⟩) Params.xmssHeight 0)
        (Oracle.tree (fun i => Oracle.slLeaf (query .keygen) seed sk ⟨4, 0⟩ i)
          (Oracle.slParent (query .keygen) seed ⟨4, 0⟩) Params.xmssHeight 0)
        ⟨[], insertAt idx dL rest⟩ ⟨[], insertAt idx dR rest⟩ [] [] := by
      change PhaseCoupled BadAnchor tLen rest dL dR releaseL releaseR false
        (fun _ slL slR => slL = slR ∧ slR ∈ rest.map truncate16) [] []
        (Oracle.tree (fun i => Oracle.slLeaf (query .keygen) seed sk ⟨4, 0⟩ i)
          (Oracle.slParent (query .keygen) seed ⟨4, 0⟩) (8 + 1) 0)
        (Oracle.tree (fun i => Oracle.slLeaf (query .keygen) seed sk ⟨4, 0⟩ i)
          (Oracle.slParent (query .keygen) seed ⟨4, 0⟩) (8 + 1) 0)
        ⟨[], insertAt idx dL rest⟩ ⟨[], insertAt idx dR rest⟩ [] []
      simp only [Oracle.tree]
      apply (PhaseCoupled.tree
        (fun i b' f' p' uL uR qL qR inv' => slLeaf_kg_coupled goodL goodR seed ⟨4, 0⟩ i inv')
        hslPar 8 0 false [] [] ⟨[], insertAt idx dL rest⟩ ⟨[], insertAt idx dR rest⟩ [] [] hinit).bind
      intro b1 lL lR f1 p1 s1L s1R p1L p1R _ hl inv1
      apply (PhaseCoupled.tree
        (fun i b' f' p' uL uR qL qR inv' => slLeaf_kg_coupled goodL goodR seed ⟨4, 0⟩ i inv')
        hslPar 8 1 b1 f1 p1 s1L s1R p1L p1R inv1).bind
      intro b2 rL rR f2 p2 s2L s2R p2L p2R hle2 hr inv2
      unfold Oracle.slParent Oracle.tweak
      let inL := paddedSeed seed ++ statelessAddressBytes ⟨4, 0⟩ (.xmss (9 : Nat).toUInt32 (0 : Nat).toUInt32) ++ (lL.val ++ rL.val)
      let inR := paddedSeed seed ++ statelessAddressBytes ⟨4, 0⟩ (.xmss (9 : Nat).toUInt32 (0 : Nat).toUInt32) ++ (lR.val ++ rR.val)
      change PhaseCoupled BadAnchor tLen rest dL dR releaseL releaseR b2
        (fun _ slL slR => slL = slR ∧ slR ∈ rest.map truncate16) f2 p2
        (query .keygen inL >>= fun d => .done (truncate16 d))
        (query .keygen inR >>= fun d => .done (truncate16 d)) s2L s2R p2L p2R
      have ⟨hp1, hp2, hp3⟩ := addressed_swap_pair_kg goodL goodR seed
        (statelessAddressBytes ⟨4, 0⟩ (.xmss (9 : Nat).toUInt32 (0 : Nat).toUInt32)) rfl [lL, rL] [lR, rR] ⟨hl.mono hle2, hr, trivial⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at hp1 hp2 hp3
      have hq := inv2.coupled_priv_eq releaseL releaseR .keygen rfl inL inR
        (by simpa [inL, inR, List.append_assoc] using hp1)
        (by simpa [inL, inR, List.append_assoc] using hp2)
        (fun hb => by simpa [inL, inR, List.append_assoc] using hp3 hb)
        (hbad _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨4, 0⟩, (0 : Nat).toUInt32, lL, rL, rfl⟩)))))
      apply hq.bind
      intro b3 dL' dR' f3 p3 s3L s3R p3L p3R _ ⟨hd, hmem⟩ inv3
      subst hd
      exact PhaseCoupled.done ⟨rfl, List.mem_map_of_mem hmem⟩ inv3
    apply hslTop.bind
    intro b1 slL slR f1 p1 s1L s1R p1L p1R _ ⟨hslEq, hslMem⟩ inv1
    subst hslEq
    let base : StatefulSecretKey := ⟨sk, prf, layout, ⟨seed, slL, seed⟩⟩
    have hfxTop : PhaseCoupled BadAnchor tLen rest dL dR releaseL releaseR b1
        (fun _ sfL sfR => sfL = sfR ∧ sfR ∈ rest.map truncate16) f1 p1
        (Oracle.fxValue (query .keygen) base Fxmss.root layout.depth)
        (Oracle.fxValue (query .keygen) base Fxmss.root layout.depth) s1L s1R p1L p1R := by
      cases hd : layout.depth with
      | zero => omega
      | succ m =>
          simp only [Oracle.fxValue, Fxmss.root]
          have hne : ¬ (base.layout.shape = .ux ∧ (0 : Nat) = 1) := by simp
          simp only [hne, ↓reduceIte]
          apply (fxValue_kg_coupled goodL goodR base base rfl rfl rfl rfl m (Fxmss.child ⟨0, 0⟩ 0)
            b1 f1 p1 s1L s1R p1L p1R inv1).bind
          intro b2 lL lR f2 p2 s2L s2R p2L p2R _ hl inv2
          apply (fxValue_kg_coupled goodL goodR base base rfl rfl rfl rfl m (Fxmss.child ⟨0, 0⟩ 1)
            b2 f2 p2 s2L s2R p2L p2R inv2).bind
          intro b3 rL rR f3 p3 s3L s3R p3L p3R hle3 hr inv3
          unfold parentHash
          let inL := paddedSeed seed ++ addressBytes Fxmss.root.position .tree ++ (lL.val ++ rL.val)
          let inR := paddedSeed seed ++ addressBytes Fxmss.root.position .tree ++ (lR.val ++ rR.val)
          change PhaseCoupled BadAnchor tLen rest dL dR releaseL releaseR b3
            (fun _ sfL sfR => sfL = sfR ∧ sfR ∈ rest.map truncate16) f3 p3
            (query .keygen inL >>= fun d => .done (truncate16 d))
            (query .keygen inR >>= fun d => .done (truncate16 d)) s3L s3R p3L p3R
          have ⟨hp1, hp2, hp3⟩ := addressed_swap_pair_kg goodL goodR seed
            (addressBytes Fxmss.root.position .tree) rfl [lL, rL] [lR, rR] ⟨hl.mono hle3, hr, trivial⟩
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at hp1 hp2 hp3
          have hq := inv3.coupled_priv_eq releaseL releaseR .keygen rfl inL inR
            (by simpa [inL, inR, List.append_assoc] using hp1)
            (by simpa [inL, inR, List.append_assoc] using hp2)
            (fun hb => by simpa [inL, inR, List.append_assoc] using hp3 hb)
            (hbad _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨lL, rL, rfl⟩)))))
          apply hq.bind
          intro b4 dL' dR' f4 p4 s4L s4R p4L p4R _ ⟨hd', hmem'⟩ inv4
          subst hd'
          exact PhaseCoupled.done ⟨rfl, List.mem_map_of_mem hmem'⟩ inv4
    apply hfxTop.bind
    intro b2 sfL sfR f2 p2 s2L s2R p2L p2R _ ⟨hsfEq, hsfMem⟩ inv2
    subst hsfEq
    exact PhaseCoupled.done ⟨rfl, rfl, rfl, rfl, rfl, rfl, hslMem, hsfMem, rfl, rfl⟩ inv2
  exact hgen.to_prePostCoupled

end Shrincs.Security.ROM.FirstHidden
