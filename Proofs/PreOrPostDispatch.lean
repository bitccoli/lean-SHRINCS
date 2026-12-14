import Proofs.PreOrPostSign
import Proofs.GameChunkBacked

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Stateless

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Public-seed exclusion: `seed` is not `0^16`, `0x5c^16`, or `0xa3^16`. -/
def goodPubSeed (e : Fin (2^384)) : Prop :=
  let s := (seedNode (splitSeed e).2.2).val
  s ≠ List.replicate 16 0 ∧ s ≠ List.replicate 16 92 ∧ s ≠ List.replicate 16 163

private theorem badDraw_not_mem_target {e : Fin (2^384)} {rest : List Digest} {d : Digest}
    (good : badDrawBool e rest d = false) {v : Node} (hv : v ∈ badDrawTargets e rest) :
    v ≠ truncate16 d := by
  intro heq
  rw [heq] at hv
  simp [badDrawBool, hv] at good

private theorem goodDraw_sk_ne {e : Fin (2^384)} {rest : List Digest} {d : Digest}
    (good : badDrawBool e rest d = false) :
    seedNode (splitSeed e).1 ≠ truncate16 d :=
  badDraw_not_mem_target good (by simp [badDrawTargets])

private theorem goodDraw_hmacInner_ne {e : Fin (2^384)} {rest : List Digest} {d : Digest}
    (good : badDrawBool e rest d = false) (padByte : UInt8) (hpad : padByte = 0 ∨ padByte = 255) :
    ⟨(seedNode (splitSeed e).2.1).val.map (· ^^^ 0x36), by simp [(seedNode (splitSeed e).2.1).property]⟩ ≠ truncate16 d ∧
    ⟨List.replicate 16 (padByte ^^^ 0x36), by simp⟩ ≠ truncate16 d := by
  constructor
  · exact badDraw_not_mem_target good (by simp [badDrawTargets]; right; right; right; right; left; rfl)
  · rcases hpad with rfl | rfl
    · exact badDraw_not_mem_target good (by simp [badDrawTargets]; right; right; right; right; right; right; right; left; rfl)
    · exact badDraw_not_mem_target good (by simp [badDrawTargets]; right; right; right; right; right; right; right; right; right; left; rfl)

private theorem sigPublishes_of_mem_flatMap' {v : Node} {ns : List Node} {pre suf : Bytes}
    (hmem : v ∈ ns) :
    SigPublishesNode v (pre ++ ns.flatMap Subtype.val ++ suf) := by
  obtain ⟨ns1, ns2, rfl⟩ := List.append_of_mem hmem
  refine ⟨pre ++ ns1.flatMap Subtype.val, ns2.flatMap Subtype.val ++ suf, ?_⟩
  simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]

private theorem listNodeRelAt_eq_or_anchor {rest : List Digest} {dL dR : Digest} {b : Bool}
    {xs ys : List Node} (h : ListNodeRelAt rest dL dR b xs ys) :
    xs = ys ∨ (truncate16 dL ∈ xs ∧ truncate16 dR ∈ ys) :=
  h.to_strict.to_listNodeRel.eq_or_anchor

private theorem nodeRelAt_eq_of_false {rest : List Digest} {dL dR : Digest} {vL vR : Node}
    (h : NodeRelAt rest dL dR false vL vR) : vL = vR := by
  rcases h with ⟨rfl, _⟩ | ⟨hb, _⟩
  · rfl
  · cases hb

private theorem listNodeRelAt_eq_of_false {rest : List Digest} {dL dR : Digest} :
    ∀ {xs ys}, ListNodeRelAt rest dL dR false xs ys → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h, hr⟩ => by rw [nodeRelAt_eq_of_false h, listNodeRelAt_eq_of_false hr]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem addressed_swap_pair {e : Fin (2^384)} {rest : List Digest} {dL dR : Digest} {b : Bool}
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
  · intro hb; subst hb; rw [listNodeRelAt_eq_of_false hns]

private theorem addressed_secret_swap {e : Fin (2^384)} {rest : List Digest} {dL dR : Digest}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (seed : Node) (addr : Bytes) (haddr : addr.length = 22) :
    paddedSeed seed ++ addr ++ (seedNode (splitSeed e).1).val =
      swapDraw dL dR (paddedSeed seed ++ addr ++ (seedNode (splitSeed e).1).val) ∧
    paddedSeed seed ++ addr ++ (seedNode (splitSeed e).1).val =
      swapDraw dR dL (paddedSeed seed ++ addr ++ (seedNode (splitSeed e).1).val) := by
  have hL : seedNode (splitSeed e).1 ≠ truncate16 dL := goodDraw_sk_ne goodL
  have hR : seedNode (splitSeed e).1 ≠ truncate16 dR := goodDraw_sk_ne goodR
  have h1 := swapDraw_addressed_nodes dL dR seed addr haddr [seedNode (splitSeed e).1]
  have h2 := swapDraw_addressed_nodes dR dL seed addr haddr [seedNode (splitSeed e).1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    beq_eq_false_iff_ne.mpr hL, beq_eq_false_iff_ne.mpr hR, Bool.false_eq_true, ↓reduceIte] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

private theorem hmac_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (padByte : UInt8) (hpad : padByte = 0 ∨ padByte = 255) (payload : Bytes)
    {b : Bool} {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
      (Oracle.hmac (query .signing) ((seedNode (splitSeed e).2.1).val ++ List.replicate 48 padByte) payload)
      (Oracle.hmac (query .signing) ((seedNode (splitSeed e).2.1).val ++ List.replicate 48 padByte) payload)
      sL sR pastL pastR := by
  unfold Oracle.hmac
  have ⟨hL1, hL2⟩ := goodDraw_hmacInner_ne goodL padByte hpad
  have ⟨hR1, hR2⟩ := goodDraw_hmacInner_ne goodR padByte hpad
  have hInL := swapDraw_hmac_inner dL dR (seedNode (splitSeed e).2.1) padByte hpad payload hL1 hL2
  have hInR := swapDraw_hmac_inner dR dL (seedNode (splitSeed e).2.1) padByte hpad payload hR1 hR2
  apply (inv.coupled_priv releaseL releaseR .signing rfl _ _ hInL.symm hInR.symm (fun _ => rfl)).bind
  intro b1 inL inR f1 p1 s1L s1R p1L p1R _ hin inv1
  have ⟨hs1, hs2⟩ := hin.to_strict.swap_ite goodL goodR
  have hOutL : ((seedNode (splitSeed e).2.1).val ++ List.replicate 48 padByte).map (· ^^^ 0x5c) ++ inR.val =
      swapDraw dL dR (((seedNode (splitSeed e).2.1).val ++ List.replicate 48 padByte).map (· ^^^ 0x5c) ++ inL.val) := by
    rw [swapDraw_hmac_outer dL dR _ padByte hpad inL, hs1]
  have hOutR : ((seedNode (splitSeed e).2.1).val ++ List.replicate 48 padByte).map (· ^^^ 0x5c) ++ inL.val =
      swapDraw dR dL (((seedNode (splitSeed e).2.1).val ++ List.replicate 48 padByte).map (· ^^^ 0x5c) ++ inR.val) := by
    rw [swapDraw_hmac_outer dR dL _ padByte hpad inR, hs2]
  exact inv1.coupled_priv_node releaseL releaseR .signing rfl _ _ hOutL hOutR (fun hb => by
    subst hb; rcases hin with ⟨rfl, _⟩ | ⟨hc, _⟩; rfl; cases hc)

private theorem sfStep_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (seed : Node) (pos : Position) (c j : Nat) {b : Bool} (vL vR : Node)
    (hv : NodeRelAt rest dL dR b vL vR)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
      (Oracle.sfStep (query .signing) seed pos c j vL)
      (Oracle.sfStep (query .signing) seed pos c j vR) sL sR pastL pastR := by
  unfold Oracle.sfStep chainHash
  have ⟨h1, h2, h3⟩ := addressed_swap_pair goodL goodR seed
    (addressBytes pos (.chain c.toUInt32 j.toUInt32)) rfl [vL] [vR] ⟨hv, trivial⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1 h2 h3
  exact inv.coupled_priv_node releaseL releaseR .signing rfl _ _ h1 h2 h3

private theorem slStep_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (seed : Node) (site : Stateless.Site) (c j : Nat) {b : Bool} (vL vR : Node)
    (hv : NodeRelAt rest dL dR b vL vR)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
      (Oracle.slStep (query .signing) seed site c j vL)
      (Oracle.slStep (query .signing) seed site c j vR) sL sR pastL pastR := by
  unfold Oracle.slStep Oracle.tweak
  have ⟨h1, h2, h3⟩ := addressed_swap_pair goodL goodR seed
    (statelessAddressBytes site.position (.chain site.keypair.toUInt32 c.toUInt32 j.toUInt32))
    rfl [vL] [vR] ⟨hv, trivial⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1 h2 h3
  exact inv.coupled_priv_node releaseL releaseR .signing rfl _ _ h1 h2 h3

private theorem mapM_nodeRelAt_coupled
    {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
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
      apply (mapM_nodeRelAt_coupled hg xs b1 f1 p1 s1L s1R p1L p1R inv1).bind
      intro b2 vsL vsR f2 p2 s2L s2R p2L p2R hle2 hvs inv2
      exact PhaseCoupled.done ⟨hv.mono hle2, hvs⟩ inv2

private theorem sfLeaf_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (kL kR : StatefulSecretKey)
    (hskL : kL.skSeed = seedNode (splitSeed e).1) (hskR : kR.skSeed = seedNode (splitSeed e).1)
    (hseed : kL.publicKey.seed = kR.publicKey.seed) (hlay : kL.layout = kR.layout)
    (loc : Location) {b : Bool} {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
      (Oracle.sfLeaf (query .signing) kL loc)
      (Oracle.sfLeaf (query .signing) kR loc) sL sR pastL pastR := by
  unfold Oracle.sfLeaf
  have hchain : ∀ c b' f' p' sL' sR' pL' pR',
      PhaseInv BadAnchor targetLen rest dL dR b' f' p' sL' sR' pL' pR' →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b' (NodeRelAt rest dL dR) f' p'
        (Oracle.sfSecret (query .signing) kL loc.position c >>= fun v =>
          WotsC.walk (Oracle.sfStep (query .signing) kL.publicKey.seed loc.position c) 0 v 15)
        (Oracle.sfSecret (query .signing) kR loc.position c >>= fun v =>
          WotsC.walk (Oracle.sfStep (query .signing) kR.publicKey.seed loc.position c) 0 v 15)
        sL' sR' pL' pR' := by
    intro c b' f' p' sL' sR' pL' pR' inv'
    have hsec : Oracle.sfSecret (query .signing) kL loc.position c =
        Oracle.sfSecret (query .signing) kR loc.position c := by
      simp [Oracle.sfSecret, hskL, hskR, hseed, hlay]
    rw [hsec]
    have ⟨hs1, hs2⟩ := addressed_secret_swap goodL goodR kR.publicKey.seed
      (addressBytes loc.position (.prf kR.layout.shape.tag kR.layout.depth.toUInt8 c.toUInt32)) rfl
    have hsecStep : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b' (NodeRelAt rest dL dR) f' p'
        (Oracle.sfSecret (query .signing) kR loc.position c)
        (Oracle.sfSecret (query .signing) kR loc.position c) sL' sR' pL' pR' := by
      unfold Oracle.sfSecret; rw [hskR]
      exact inv'.coupled_priv_node releaseL releaseR .signing rfl _ _ hs1 hs2 (fun _ => rfl)
    apply hsecStep.bind
    intro b1 vL vR f1 p1 s1L s1R p1L p1R _ hv inv1
    rw [hseed]
    exact PhaseCoupled.walk
      (fun j b2 uL uR f2 p2 s2L s2R p2L p2R hu inv2 =>
        sfStep_phase_coupled goodL goodR kR.publicKey.seed loc.position c j uL uR hu inv2)
      15 0 b1 vL vR f1 p1 s1L s1R p1L p1R hv inv1
  apply (mapM_nodeRelAt_coupled hchain (List.range 32) b f p sL sR pastL pastR inv).bind
  intro b1 tsL tsR f1 p1 s1L s1R p1L p1R _ hts inv1
  rw [hseed]
  have ⟨h1, h2, h3⟩ := addressed_swap_pair goodL goodR kR.publicKey.seed
    (addressBytes loc.position .wotsPk) rfl tsL tsR hts
  exact inv1.coupled_priv_node releaseL releaseR .signing rfl _ _ h1 h2 h3

private theorem fxValue_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (kL kR : StatefulSecretKey)
    (hskL : kL.skSeed = seedNode (splitSeed e).1) (hskR : kR.skSeed = seedNode (splitSeed e).1)
    (hseed : kL.publicKey.seed = kR.publicKey.seed) (hlay : kL.layout = kR.layout) :
    ∀ (n : Nat) (loc : Location) b f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (Oracle.fxValue (query .signing) kL loc n)
        (Oracle.fxValue (query .signing) kR loc n) sL sR pastL pastR
  | 0, loc, _, _, _, _, _, _, _, inv =>
      sfLeaf_phase_coupled goodL goodR kL kR hskL hskR hseed hlay loc inv
  | n + 1, loc, b, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.fxValue, hlay]
      split
      · exact sfLeaf_phase_coupled goodL goodR kL kR hskL hskR hseed hlay loc inv
      · apply (fxValue_phase_coupled goodL goodR kL kR hskL hskR hseed hlay n (Fxmss.child loc 0)
          b f p sL sR pastL pastR inv).bind
        intro b1 lL lR f1 p1 s1L s1R p1L p1R _ hl inv1
        apply (fxValue_phase_coupled goodL goodR kL kR hskL hskR hseed hlay n (Fxmss.child loc 1)
          b1 f1 p1 s1L s1R p1L p1R inv1).bind
        intro b2 rL rR f2 p2 s2L s2R p2L p2R hle2 hr inv2
        rw [hseed]; unfold parentHash
        have ⟨h1, h2, h3⟩ := addressed_swap_pair goodL goodR kR.publicKey.seed
          (addressBytes loc.position .tree) rfl [lL, rL] [lR, rR] ⟨hl.mono hle2, hr, trivial⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at h1 h2 h3
        exact inv2.coupled_priv_node releaseL releaseR .signing rfl _ _
          (by simpa [List.append_assoc] using h1)
          (by simpa [List.append_assoc] using h2)
          (fun hb => by simpa [List.append_assoc] using h3 hb)

private theorem listNodeRelAt_length {rest : List Digest} {dL dR : Digest} {b : Bool} :
    ∀ {xs ys}, ListNodeRelAt rest dL dR b xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (listNodeRelAt_length h)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem fxOpening_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (kL kR : StatefulSecretKey)
    (hskL : kL.skSeed = seedNode (splitSeed e).1) (hskR : kR.skSeed = seedNode (splitSeed e).1)
    (hseed : kL.publicKey.seed = kR.publicKey.seed) (hlay : kL.layout = kR.layout) (target : Location) :
    ∀ (n : Nat) (loc : Location) b f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b
        (fun b' oL oR => (oL = none ∧ oR = none) ∨
          ∃ aL aR, oL = some aL ∧ oR = some aR ∧ ListNodeRelAt rest dL dR b' aL aR ∧
            aL.length + loc.depth = target.depth) f p
        (Oracle.fxOpening (query .signing) kL target loc n)
        (Oracle.fxOpening (query .signing) kR target loc n) sL sR pastL pastR
  | 0, loc, _, _, _, _, _, _, _, inv => by
      simp only [Oracle.fxOpening]
      split
      · rename_i heq; subst heq
        exact PhaseCoupled.done (Or.inr ⟨[], [], rfl, rfl, trivial, by simp⟩) inv
      · exact PhaseCoupled.done (Or.inl ⟨rfl, rfl⟩) inv
  | n + 1, loc, b, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.fxOpening, hlay]
      split
      · split
        · rename_i heq; subst heq
          exact PhaseCoupled.done (Or.inr ⟨[], [], rfl, rfl, trivial, by simp⟩) inv
        · exact PhaseCoupled.done (Or.inl ⟨rfl, rfl⟩) inv
      · apply (fxOpening_phase_coupled goodL goodR kL kR hskL hskR hseed hlay target n _
          b f p sL sR pastL pastR inv).bind
        intro b1 oL oR f1 p1 s1L s1R p1L p1R _ ho inv1
        rcases ho with ⟨rfl, rfl⟩ | ⟨aL, aR, rfl, rfl, ha, hlen⟩
        · exact PhaseCoupled.done (Or.inl ⟨rfl, rfl⟩) inv1
        · apply (fxValue_phase_coupled goodL goodR kL kR hskL hskR hseed hlay n _
            b1 f1 p1 s1L s1R p1L p1R inv1).bind
          intro b2 vL vR f2 p2 s2L s2R p2L p2R hle2 hv inv2
          exact PhaseCoupled.done (Or.inr ⟨aL ++ [vL], aR ++ [vR], rfl, rfl,
            (ha.mono hle2).append ⟨hv, trivial⟩,
            by simp only [List.length_append, List.length_singleton]; simp only [Fxmss.child] at hlen; omega⟩) inv2

private theorem grind_phase_coupled
    {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {testL testR : UInt16 → Query (Option (List Nat))}
    (htest : ∀ j b f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (fun _ x y => x = y) f p (testL j) (testR j) sL sR pastL pastR) :
    ∀ (n start : Nat) b f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (fun _ x y => x = y) f p
        (Oracle.grind testL start n) (Oracle.grind testR start n) sL sR pastL pastR
  | 0, _, _, _, _, _, _, _, _, inv => PhaseCoupled.done rfl inv
  | n + 1, start, b, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.grind]
      apply (htest start.toUInt16 b f p sL sR pastL pastR inv).bind
      intro b1 oL oR f1 p1 s1L s1R p1L p1R _ ho inv1
      subst ho
      cases oL with
      | some ds => exact PhaseCoupled.done rfl inv1
      | none => exact grind_phase_coupled htest n (start + 1) b1 f1 p1 s1L s1R p1L p1R inv1

/-- Unconditional stateful signing coupling under `PhaseInv` (zero `DrawSignerSafe` premise). -/
theorem sfSign_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (hseedGood : goodPubSeed e)
    (kL kR : StatefulSecretKey)
    (hskL : kL.skSeed = seedNode (splitSeed e).1) (hskR : kR.skSeed = seedNode (splitSeed e).1)
    (hprfL : kL.skPrf = seedNode (splitSeed e).2.1) (hprfR : kR.skPrf = seedNode (splitSeed e).2.1)
    (hpk : kL.publicKey = kR.publicKey)
    (hpub : kR.publicKey.seed = seedNode (splitSeed e).2.2)
    (hsfRoot : kR.publicKey.sfRoot ∈ rest.map truncate16)
    (hlay : kL.layout = kR.layout)
    (loc : Location) (hsel : ∃ q, kR.layout.select q = some loc) (framed : Bytes) (hfrLen : 16 ≤ framed.length)
    {b : Bool} {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR)
    (hbad : ∀ a, IsControlOrRootInput kR.publicKey.seed a → BadAnchor a) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (fun _ x y => SigFieldRel dL dR x y) f p
      (Oracle.sfSign (query .signing) kL loc framed)
      (Oracle.sfSign (query .signing) kR loc framed) sL sR pastL pastR := by
  unfold Oracle.sfSign
  rw [hprfL, hprfR, hpk]
  apply (hmac_phase_coupled (e := e) goodL goodR 255 (Or.inr rfl)
    (kR.publicKey.seed.val ++ loc.position.bytes ++ framed) inv).bind
  intro b1 rL rR f1 p1 s1L s1R p1L p1R _ hr inv1
  -- messageHash
  have hs0 : kR.publicKey.seed.val ≠ List.replicate 16 0 := hpub ▸ hseedGood.1
  have hs92 : kR.publicKey.seed.val ≠ List.replicate 16 92 := hpub ▸ hseedGood.2.1
  have hs163 : kR.publicKey.seed.val ≠ List.replicate 16 163 := hpub ▸ hseedGood.2.2
  have hrootL : kR.publicKey.sfRoot ≠ truncate16 dL := fun h => not_mem_rest_of_goodDraw goodL (h ▸ hsfRoot)
  have hrootR : kR.publicKey.sfRoot ≠ truncate16 dR := fun h => not_mem_rest_of_goodDraw goodR (h ▸ hsfRoot)
  have hmsg : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b1 (DigestRelAt rest dL dR) f1 p1
      (messageHash (query .signing) rL kR.publicKey.seed kR.publicKey.sfRoot loc.position framed)
      (messageHash (query .signing) rR kR.publicKey.seed kR.publicKey.sfRoot loc.position framed)
      s1L s1R p1L p1R := by
    unfold messageHash
    have ⟨hr1, hr2⟩ := hr.to_strict.swap_ite goodL goodR
    have htailLen : 16 ≤ (loc.position.bytes ++ framed).length := by simp; omega
    have hInL : rR.val ++ kR.publicKey.seed.val ++ kR.publicKey.sfRoot.val ++ loc.position.bytes ++ framed =
        swapDraw dL dR (rL.val ++ kR.publicKey.seed.val ++ kR.publicKey.sfRoot.val ++ loc.position.bytes ++ framed) := by
      have h := swapDraw_r_seed_root dL dR rL kR.publicKey.seed kR.publicKey.sfRoot
        (loc.position.bytes ++ framed) htailLen hs0 hs92 hs163 hrootL
      rw [hr1] at h
      simpa [List.append_assoc] using h.symm
    have hInR : rL.val ++ kR.publicKey.seed.val ++ kR.publicKey.sfRoot.val ++ loc.position.bytes ++ framed =
        swapDraw dR dL (rR.val ++ kR.publicKey.seed.val ++ kR.publicKey.sfRoot.val ++ loc.position.bytes ++ framed) := by
      have h := swapDraw_r_seed_root dR dL rR kR.publicKey.seed kR.publicKey.sfRoot
        (loc.position.bytes ++ framed) htailLen hs0 hs92 hs163 hrootR
      rw [hr2] at h
      simpa [List.append_assoc] using h.symm
    apply (inv1.coupled_priv releaseL releaseR .signing rfl _ _ hInL hInR (fun hb => by
      subst hb; rw [nodeRelAt_eq_of_false hr])).bind
    intro b2 inL inR f2 p2 s2L s2R p2L p2R hle2 hin inv2
    have ⟨hi1, hi2⟩ := hin.to_strict.swap_ite goodL goodR
    have hOutL : rR.val ++ kR.publicKey.seed.val ++ inR.val ++ loc.position.bytes =
        swapDraw dL dR (rL.val ++ kR.publicKey.seed.val ++ inL.val ++ loc.position.bytes) := by
      have h := swapDraw_r_seed_mid dL dR rL kR.publicKey.seed inL loc.position.bytes hs0 hs92 hs163
      rw [hr1, hi1] at h
      simpa [List.append_assoc] using h.symm
    have hOutR : rL.val ++ kR.publicKey.seed.val ++ inL.val ++ loc.position.bytes =
        swapDraw dR dL (rR.val ++ kR.publicKey.seed.val ++ inR.val ++ loc.position.bytes) := by
      have h := swapDraw_r_seed_mid dR dL rR kR.publicKey.seed inR loc.position.bytes hs0 hs92 hs163
      rw [hr2, hi2] at h
      simpa [List.append_assoc] using h.symm
    exact inv2.coupled_priv releaseL releaseR .signing rfl _ _ hOutL hOutR (fun hb => by
      subst hb
      have hb1 : b1 = false := by cases b1 with | false => rfl | true => cases hle2 rfl
      subst hb1
      rw [nodeRelAt_eq_of_false hr]
      rcases hin with ⟨rfl, _⟩ | ⟨hc, _⟩
      · rfl
      · cases hc)
  apply hmsg.bind
  intro b2 mL mR f2 p2 s2L s2R p2L p2R hle2 hm inv2
  have hgrindTest : ∀ j b' f' p' uL uR qL qR,
      (b2 = true → b' = true) →
      PhaseInv BadAnchor targetLen rest dL dR b' f' p' uL uR qL qR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b'
        (fun _ x y => x = y ∧ ∀ ds, x = some ds → ds.length = 32) f' p'
        (wotsDigits <$> grindHash (query .signing) kR.publicKey.seed loc.position mL j)
        (wotsDigits <$> grindHash (query .signing) kR.publicKey.seed loc.position mR j) uL uR qL qR := by
    intro j b' f' p' uL uR qL qR hle' inv'
    unfold grindHash
    change PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b'
        (fun _ x y => x = y ∧ ∀ ds, x = some ds → ds.length = 32) f' p'
      ((query .signing (grindInput kR.publicKey.seed loc.position mL j) >>= fun d => .done (truncate16 d)) >>=
        fun n => .done (wotsDigits n))
      ((query .signing (grindInput kR.publicKey.seed loc.position mR j) >>= fun d => .done (truncate16 d)) >>=
        fun n => .done (wotsDigits n)) uL uR qL qR
    have ⟨hm1, hm2⟩ := hm.to_strict.swap_ite goodL goodR
    have hGL : grindInput kR.publicKey.seed loc.position mR j =
        swapDraw dL dR (grindInput kR.publicKey.seed loc.position mL j) := by
      rw [swapDraw_grindInput, hm1]
    have hGR : grindInput kR.publicKey.seed loc.position mL j =
        swapDraw dR dL (grindInput kR.publicKey.seed loc.position mR j) := by
      rw [swapDraw_grindInput, hm2]
    have hq := inv'.coupled_priv_eq releaseL releaseR .signing rfl _ _ hGL hGR
      (fun hb' => by
        subst hb'
        have hb2 : b2 = false := by cases b2 with | false => rfl | true => cases hle' rfl
        subst hb2
        rcases hm with ⟨rfl, _⟩ | ⟨hc, _⟩
        · rfl
        · cases hc)
      (hbad _ (Or.inl ⟨loc.position, mL, j, rfl⟩))
    have hnode : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b' (fun _ x y => x = y) f' p'
        (query .signing (grindInput kR.publicKey.seed loc.position mL j) >>= fun d => .done (truncate16 d))
        (query .signing (grindInput kR.publicKey.seed loc.position mR j) >>= fun d => .done (truncate16 d))
        uL uR qL qR := by
      apply hq.bind
      intro b'' vL vR f'' p'' u2L u2R q2L q2R _ ⟨hv, _⟩ inv''
      subst hv; exact PhaseCoupled.done rfl inv''
    apply hnode.bind
    intro b'' nL nR f'' p'' u2L u2R q2L q2R _ hn inv''
    subst hn
    refine PhaseCoupled.done ⟨rfl, fun ds hds => (WotsC.digit_facts hds).1⟩ inv''
  have hgrindLoop : ∀ (n start : Nat) b' f' p' uL uR qL qR,
      (b2 = true → b' = true) →
      PhaseInv BadAnchor targetLen rest dL dR b' f' p' uL uR qL qR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b'
        (fun _ x y => x = y ∧ ∀ c ds, x = some (c, ds) → ds.length = 32) f' p'
        (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) kR.publicKey.seed loc.position mL j) start n)
        (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) kR.publicKey.seed loc.position mR j) start n)
        uL uR qL qR := by
    intro n
    induction n with
    | zero => intro start b' f' p' uL uR qL qR _ inv'; exact PhaseCoupled.done ⟨rfl, fun _ _ h => by cases h⟩ inv'
    | succ n ih =>
        intro start b' f' p' uL uR qL qR hle' inv'
        simp only [Oracle.grind]
        apply (hgrindTest start.toUInt16 b' f' p' uL uR qL qR hle' inv').bind
        intro b'' oL oR f'' p'' u2L u2R q2L q2R hle'' ⟨ho, hdsLen⟩ inv''
        subst ho
        cases oL with
        | some ds =>
            exact PhaseCoupled.done ⟨rfl, fun _ ds' h => by cases h; exact hdsLen ds rfl⟩ inv''
        | none => exact ih (start + 1) b'' f'' p'' u2L u2R q2L q2R (fun h => hle'' (hle' h)) inv''
  apply (hgrindLoop 65536 0 b2 f2 p2 s2L s2R p2L p2R id inv2).bind
  intro b3 gL gR f3 p3 s3L s3R p3L p3R hle3 ⟨hg, hgLen⟩ inv3
  subst hg
  cases gL with
  | none => exact PhaseCoupled.done (Or.inl rfl) inv3
  | some pcd =>
    rcases pcd with ⟨c, ds⟩
    have hds32 : ds.length = 32 := hgLen c ds rfl
    rw [hlay]
    apply (fxOpening_phase_coupled goodL goodR kL kR hskL hskR (congrArg StatefulPublicKey.seed hpk) hlay
      loc kR.layout.depth Fxmss.root b3 f3 p3 s3L s3R p3L p3R inv3).bind
    intro b4 oL oR f4 p4 s4L s4R p4L p4R hle4 ho inv4
    rcases ho with ⟨rfl, rfl⟩ | ⟨authL, authR, rfl, rfl, hauth, hauthLen⟩
    · exact PhaseCoupled.done (Or.inl rfl) inv4
    · have hsec : ∀ idx b' f' p' uL uR qL qR,
          PhaseInv BadAnchor targetLen rest dL dR b' f' p' uL uR qL qR →
          PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b' (NodeRelAt rest dL dR) f' p'
            (Oracle.sfSecret (query .signing) kL loc.position idx)
            (Oracle.sfSecret (query .signing) kR loc.position idx) uL uR qL qR := by
        intro idx b' f' p' uL uR qL qR inv'
        have heq : Oracle.sfSecret (query .signing) kL loc.position idx =
            Oracle.sfSecret (query .signing) kR loc.position idx := by
          simp [Oracle.sfSecret, hskL, hskR, hpk, hlay]
        rw [heq]
        have ⟨hs1, hs2⟩ := addressed_secret_swap goodL goodR kR.publicKey.seed
          (addressBytes loc.position (.prf kR.layout.shape.tag kR.layout.depth.toUInt8 idx.toUInt32)) rfl
        unfold Oracle.sfSecret; rw [hskR]
        exact inv'.coupled_priv_node releaseL releaseR .signing rfl _ _ hs1 hs2 (fun _ => rfl)
      apply (PhaseCoupled.chains hsec
        (fun idx j b' vL vR f' p' uL uR qL qR hv inv' =>
          sfStep_phase_coupled goodL goodR kR.publicKey.seed loc.position idx j vL vR hv inv')
        ds 0 b4 f4 p4 s4L s4R p4L p4R inv4).bind
      intro b5 vsL vsR f5 p5 s5L s5R p5L p5R _ ⟨hvs, hvsLen⟩ inv5
      refine PhaseCoupled.done ?_ inv5
      obtain ⟨q, hqsel⟩ := hsel
      have bounds := kR.layout.select_bounds hqsel
      have locEq := kR.layout.selected_location hqsel
      have hidxEq : loc.position.index.toNat = loc.index := congrArg Location.index locEq
      have hvsR : vsR.length = 32 := by rw [← listNodeRelAt_length hvs, hvsLen, hds32]
      have hauthL : authL.length = loc.depth := by simpa [Fxmss.root] using hauthLen
      have hauthR : authR.length = loc.depth := by rw [← listNodeRelAt_length hauth, hauthL]
      have hwfL : (Signature.stateful ⟨loc.position, rL, c, vsL, authL⟩).WellFormed := by
        change 0 < loc.position.location.depth ∧ loc.position.index.toNat < 2^loc.position.location.depth ∧
          vsL.length = 32 ∧ authL.length = loc.position.location.depth
        rw [locEq, hidxEq]
        exact ⟨bounds.1, bounds.2.2.1, hvsLen.trans hds32, hauthL⟩
      have hwfR : (Signature.stateful ⟨loc.position, rR, c, vsR, authR⟩).WellFormed := by
        change 0 < loc.position.location.depth ∧ loc.position.index.toNat < 2^loc.position.location.depth ∧
          vsR.length = 32 ∧ authR.length = loc.position.location.depth
        rw [locEq, hidxEq]
        exact ⟨bounds.1, bounds.2.2.1, hvsR, hauthR⟩
      have hnodesL : sigNodes (StatefulSignature.mk loc.position rL c vsL authL).bytes = rL :: vsL ++ authL := by
        change sigNodes (Signature.stateful ⟨loc.position, rL, c, vsL, authL⟩).bytes = _
        simp [sigNodes, decode_encode _ hwfL]
      have hnodesR : sigNodes (StatefulSignature.mk loc.position rR c vsR authR).bytes = rR :: vsR ++ authR := by
        change sigNodes (Signature.stateful ⟨loc.position, rR, c, vsR, authR⟩).bytes = _
        simp [sigNodes, decode_encode _ hwfR]
      rcases hr.to_strict.to_nodeRel with rfl | ⟨rfl, rfl⟩
      · rcases listNodeRelAt_eq_or_anchor hvs with rfl | ⟨hvL, hvR⟩
        · rcases listNodeRelAt_eq_or_anchor hauth with rfl | ⟨haL, haR⟩
          · exact Or.inl rfl
          · right
            refine ⟨_, _, rfl, rfl, ?_, ?_⟩
            · rw [hnodesL]; exact List.mem_cons_of_mem _ (List.mem_append_right _ haL)
            · rw [hnodesR]; exact List.mem_cons_of_mem _ (List.mem_append_right _ haR)
        · right
          refine ⟨_, _, rfl, rfl, ?_, ?_⟩
          · rw [hnodesL]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hvL)
          · rw [hnodesR]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hvR)
      · right
        refine ⟨_, _, rfl, rfl, ?_, ?_⟩
        · rw [hnodesL]; exact List.mem_cons_self
        · rw [hnodesR]; exact List.mem_cons_self

private theorem selection_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (hseedGood : goodPubSeed e)
    (pk : StatefulPublicKey)
    (hpub : pk.seed = seedNode (splitSeed e).2.2)
    (hslRoot : pk.slRoot ∈ rest.map truncate16)
    {b : Bool} (rL rR : Node) (framed : Bytes) (hfrLen : 16 ≤ framed.length)
    (hr : NodeRelAt rest dL dR b rL rR)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR)
    (hbad : ∀ a, IsControlOrRootInput pk.seed a → BadAnchor a) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b
      (fun _ x y => x = y ∧ x.indices.length = 10 ∧ x.sites.length = 5) f p
      (Oracle.selection (query .signing) pk rL framed)
      (Oracle.selection (query .signing) pk rR framed) sL sR pastL pastR := by
  unfold Oracle.selection
  have hs0 : pk.seed.val ≠ List.replicate 16 0 := hpub ▸ hseedGood.1
  have hs92 : pk.seed.val ≠ List.replicate 16 92 := hpub ▸ hseedGood.2.1
  have hs163 : pk.seed.val ≠ List.replicate 16 163 := hpub ▸ hseedGood.2.2
  have hrootL : pk.slRoot ≠ truncate16 dL := fun h => not_mem_rest_of_goodDraw goodL (h ▸ hslRoot)
  have hrootR : pk.slRoot ≠ truncate16 dR := fun h => not_mem_rest_of_goodDraw goodR (h ▸ hslRoot)
  have ⟨hr1, hr2⟩ := hr.to_strict.swap_ite goodL goodR
  have hInL : (rR.val ++ pk.seed.val) ++ pk.slRoot.val ++ framed =
      swapDraw dL dR ((rL.val ++ pk.seed.val) ++ pk.slRoot.val ++ framed) := by
    have h := swapDraw_r_seed_root dL dR rL pk.seed pk.slRoot framed hfrLen hs0 hs92 hs163 hrootL
    rw [hr1] at h
    simpa [List.append_assoc] using h.symm
  have hInR : (rL.val ++ pk.seed.val) ++ pk.slRoot.val ++ framed =
      swapDraw dR dL ((rR.val ++ pk.seed.val) ++ pk.slRoot.val ++ framed) := by
    have h := swapDraw_r_seed_root dR dL rR pk.seed pk.slRoot framed hfrLen hs0 hs92 hs163 hrootR
    rw [hr2] at h
    simpa [List.append_assoc] using h.symm
  apply (inv.coupled_priv releaseL releaseR .signing rfl _ _ hInL hInR (fun hb => by
    subst hb; rw [nodeRelAt_eq_of_false hr])).bind
  intro b1 inL inR f1 p1 s1L s1R p1L p1R hle1 hin inv1
  change PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b1
    (fun _ x y => x = y ∧ x.indices.length = 10 ∧ x.sites.length = 5) f1 p1
    (query .signing _ >>= fun d => .done (selectDigest d))
    (query .signing _ >>= fun d => .done (selectDigest d)) s1L s1R p1L p1R
  have ⟨hi1, hi2⟩ := hin.to_strict.swap_ite goodL goodR
  have hOutL : (rR.val ++ pk.seed.val) ++ inR.val ++ [0, 0, 0, 0] =
      swapDraw dL dR ((rL.val ++ pk.seed.val) ++ inL.val ++ [0, 0, 0, 0]) := by
    have h := swapDraw_r_seed_mid dL dR rL pk.seed inL [0, 0, 0, 0] hs0 hs92 hs163
    rw [hr1, hi1] at h
    simpa [List.append_assoc] using h.symm
  have hOutR : (rL.val ++ pk.seed.val) ++ inL.val ++ [0, 0, 0, 0] =
      swapDraw dR dL ((rR.val ++ pk.seed.val) ++ inR.val ++ [0, 0, 0, 0]) := by
    have h := swapDraw_r_seed_mid dR dL rR pk.seed inR [0, 0, 0, 0] hs0 hs92 hs163
    rw [hr2, hi2] at h
    simpa [List.append_assoc] using h.symm
  have hq := inv1.coupled_priv_eq releaseL releaseR .signing rfl _ _ hOutL hOutR
    (fun hb1 => by
      subst hb1
      have hb : b = false := by cases b with | false => rfl | true => cases hle1 rfl
      subst hb
      rw [nodeRelAt_eq_of_false hr]
      rcases hin with ⟨rfl, _⟩ | ⟨hc, _⟩
      · rfl
      · cases hc)
    (hbad _ (Or.inr (Or.inl ⟨rL.val, inL.val, rL.property, inL.property, by simp [List.append_assoc]⟩)))
  apply hq.bind
  intro b2 vL vR f2 p2 s2L s2R p2L p2R _ ⟨hv, _⟩ inv2
  subst hv
  exact PhaseCoupled.done ⟨rfl, by simp [selectDigest], by simp [Stateless.Selection.sites, Params.layers]⟩ inv2

private theorem listNodeRelAt_length_eq {rest : List Digest} {dL dR : Digest} {b : Bool} :
    ∀ {l₁ l₂ : List Node}, ListNodeRelAt rest dL dR b l₁ l₂ → l₁.length = l₂.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (listNodeRelAt_length_eq h)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem forsOpen_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (seed : Node) (site : Stateless.Site) (idx : Nat)
    {b : Bool} {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b
      (fun b' x y => ListNodeRelAt rest dL dR b' x y ∧ x.length = 14 ∧ y.length = 14) f p
      (Oracle.forsOpen (query .signing) seed (seedNode (splitSeed e).1) site idx)
      (Oracle.forsOpen (query .signing) seed (seedNode (splitSeed e).1) site idx) sL sR pastL pastR := by
  unfold Oracle.forsOpen
  have ⟨hs1, hs2⟩ := addressed_secret_swap goodL goodR seed
    (statelessAddressBytes site.position (.forsPrf site.keypair.toUInt32 idx.toUInt32)) rfl
  apply (inv.coupled_priv_node releaseL releaseR .signing rfl _ _ hs1 hs2 (fun _ => rfl)).bind
  intro b1 vL vR f1 p1 s1L s1R p1L p1R _ hv inv1
  have hleaf : ∀ j b' f' p' uL uR qL qR,
      PhaseInv BadAnchor targetLen rest dL dR b' f' p' uL uR qL qR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b' (NodeRelAt rest dL dR) f' p'
        (Oracle.tweak (query .signing) seed site.position
          (.forsPrf site.keypair.toUInt32 j.toUInt32) (seedNode (splitSeed e).1).val >>= fun w =>
          Oracle.forsHash (query .signing) seed site 0 j w.val)
        (Oracle.tweak (query .signing) seed site.position
          (.forsPrf site.keypair.toUInt32 j.toUInt32) (seedNode (splitSeed e).1).val >>= fun w =>
          Oracle.forsHash (query .signing) seed site 0 j w.val) uL uR qL qR := by
    intro j b' f' p' uL uR qL qR inv'
    have ⟨hsp1, hsp2⟩ := addressed_secret_swap goodL goodR seed
      (statelessAddressBytes site.position (.forsPrf site.keypair.toUInt32 j.toUInt32)) rfl
    apply (inv'.coupled_priv_node releaseL releaseR .signing rfl _ _ hsp1 hsp2 (fun _ => rfl)).bind
    intro b2 wL wR f2 p2 s2L s2R p2L p2R _ hw inv2
    unfold Oracle.forsHash Oracle.tweak
    have ⟨hf1, hf2, hf3⟩ := addressed_swap_pair goodL goodR seed
      (statelessAddressBytes site.position (.forsTree site.keypair.toUInt32 (0 : Nat).toUInt32 j.toUInt32))
      rfl [wL] [wR] ⟨hw, trivial⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hf1 hf2 hf3
    exact inv2.coupled_priv_node releaseL releaseR .signing rfl _ _ hf1 hf2 hf3
  have hpar : ∀ h j b' lL lR rL rR f' p' uL uR qL qR,
      NodeRelAt rest dL dR b' lL lR → NodeRelAt rest dL dR b' rL rR →
      PhaseInv BadAnchor targetLen rest dL dR b' f' p' uL uR qL qR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b' (NodeRelAt rest dL dR) f' p'
        (Oracle.forsParent (query .signing) seed site h j lL rL)
        (Oracle.forsParent (query .signing) seed site h j lR rR) uL uR qL qR := by
    intro h j b' lL lR rL rR f' p' uL uR qL qR hl hr inv'
    unfold Oracle.forsParent Oracle.forsHash Oracle.tweak
    have ⟨hp1, hp2, hp3⟩ := addressed_swap_pair goodL goodR seed
      (statelessAddressBytes site.position (.forsTree site.keypair.toUInt32 h.toUInt32 j.toUInt32))
      rfl [lL, rL] [lR, rR] ⟨hl, hr, trivial⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at hp1 hp2 hp3
    exact inv'.coupled_priv_node releaseL releaseR .signing rfl _ _
      (by simpa [List.append_assoc] using hp1) (by simpa [List.append_assoc] using hp2)
      (fun hb => by simpa [List.append_assoc] using hp3 hb)
  apply (PhaseCoupled.path hleaf hpar Params.forsHeight 0 idx b1 f1 p1 s1L s1R p1L p1R inv1).bind
  intro b2 authL authR f2 p2 s2L s2R p2L p2R hle2 ⟨hauth, hauthLen⟩ inv2
  have hauthLenR : authR.length = Params.forsHeight := (listNodeRelAt_length_eq hauth).symm.trans hauthLen
  exact PhaseCoupled.done ⟨⟨hv.mono hle2, hauth⟩, by simp [hauthLen, Params.forsHeight], by simp [hauthLenR, Params.forsHeight]⟩ inv2

private theorem mapM_listNodeRelAt_coupled
    {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {gL gR : α → Query (List Node)} (n : Nat)
    (hg : ∀ x b f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b
        (fun b' a b => ListNodeRelAt rest dL dR b' a b ∧ a.length = n ∧ b.length = n) f p (gL x) (gR x) sL sR pastL pastR) :
    ∀ (xs : List α) b f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b
        (fun b' a b => ListNodeRelAt rest dL dR b' a.flatten b.flatten ∧
          a.flatten.length = xs.length * n ∧ b.flatten.length = xs.length * n) f p
        (xs.mapM gL) (xs.mapM gR) sL sR pastL pastR
  | [], _, _, _, _, _, _, _, inv => PhaseCoupled.done ⟨trivial, by simp, by simp⟩ inv
  | x :: xs, b, f, p, sL, sR, pastL, pastR, inv => by
      simp only [List.mapM_cons]
      apply (hg x b f p sL sR pastL pastR inv).bind
      intro b1 vL vR f1 p1 s1L s1R p1L p1R _ ⟨hv, hvL, hvR⟩ inv1
      apply (mapM_listNodeRelAt_coupled n hg xs b1 f1 p1 s1L s1R p1L p1R inv1).bind
      intro b2 vsL vsR f2 p2 s2L s2R p2L p2R hle2 ⟨hvs, hvsL, hvsR⟩ inv2
      exact PhaseCoupled.done ⟨by simpa [List.flatten_cons] using (hv.mono hle2).append hvs,
        by simp [List.flatten_cons, hvL, hvsL, Nat.succ_mul]; omega,
        by simp [List.flatten_cons, hvR, hvsR, Nat.succ_mul]; omega⟩ inv2

private theorem forest_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (seed : Node) (site : Stateless.Site) :
    ∀ (idxs : List Nat) (sigL sigR : List Node) b f p sL sR pastL pastR,
      ListNodeRelAt rest dL dR b sigL sigR →
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (ListNodeRelAt rest dL dR) f p
        (Oracle.forest (query .signing) seed site idxs sigL)
        (Oracle.forest (query .signing) seed site idxs sigR) sL sR pastL pastR
  | [], _, _, _, _, _, _, _, _, _, _, inv => PhaseCoupled.done trivial inv
  | _ :: _, [], [], _, _, _, _, _, _, _, _, inv => PhaseCoupled.done trivial inv
  | _ :: _, [], _ :: _, _, _, _, _, _, _, _, h, _ => False.elim h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, h, _ => False.elim h
  | i :: is, vL :: vsL, vR :: vsR, b, f, p, sL, sR, pastL, pastR, ⟨hv, hvs⟩, inv => by
      simp only [Oracle.forest]
      have hleaf : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
          (Oracle.forsHash (query .signing) seed site 0 i vL.val)
          (Oracle.forsHash (query .signing) seed site 0 i vR.val) sL sR pastL pastR := by
        unfold Oracle.forsHash Oracle.tweak
        have ⟨hf1, hf2, hf3⟩ := addressed_swap_pair goodL goodR seed
          (statelessAddressBytes site.position (.forsTree site.keypair.toUInt32 (0 : Nat).toUInt32 i.toUInt32))
          rfl [vL] [vR] ⟨hv, trivial⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hf1 hf2 hf3
        exact inv.coupled_priv_node releaseL releaseR .signing rfl _ _ hf1 hf2 hf3
      apply hleaf.bind
      intro b1 lL lR f1 p1 s1L s1R p1L p1R hle1 hl inv1
      have hpar : ∀ h j b' aL aR cL cR f' p' uL uR qL qR,
          NodeRelAt rest dL dR b' aL aR → NodeRelAt rest dL dR b' cL cR →
          PhaseInv BadAnchor targetLen rest dL dR b' f' p' uL uR qL qR →
          PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b' (NodeRelAt rest dL dR) f' p'
            (Oracle.forsParent (query .signing) seed site h j aL cL)
            (Oracle.forsParent (query .signing) seed site h j aR cR) uL uR qL qR := by
        intro h j b' aL aR cL cR f' p' uL uR qL qR ha hc inv'
        unfold Oracle.forsParent Oracle.forsHash Oracle.tweak
        have ⟨hp1, hp2, hp3⟩ := addressed_swap_pair goodL goodR seed
          (statelessAddressBytes site.position (.forsTree site.keypair.toUInt32 h.toUInt32 j.toUInt32))
          rfl [aL, cL] [aR, cR] ⟨ha, hc, trivial⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at hp1 hp2 hp3
        exact inv'.coupled_priv_node releaseL releaseR .signing rfl _ _
          (by simpa [List.append_assoc] using hp1) (by simpa [List.append_assoc] using hp2)
          (fun hb => by simpa [List.append_assoc] using hp3 hb)
      apply (PhaseCoupled.climb hpar (vsL.take Params.forsHeight) (vsR.take Params.forsHeight)
        0 i b1 lL lR f1 p1 s1L s1R p1L p1R hl ((hvs.mono hle1).take Params.forsHeight) inv1).bind
      intro b2 rL rR f2 p2 s2L s2R p2L p2R hle2 hr inv2
      apply (forest_phase_coupled goodL goodR seed site is
        (vsL.drop Params.forsHeight) (vsR.drop Params.forsHeight)
        b2 f2 p2 s2L s2R p2L p2R (((hvs.mono hle1).mono hle2).drop Params.forsHeight) inv2).bind
      intro b3 rsL rsR f3 p3 s3L s3R p3L p3R hle3 hrs inv3
      exact PhaseCoupled.done ⟨hr.mono hle3, hrs⟩ inv3

private theorem slLeaf_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (seed : Node) (pos : Position) (idx : Nat)
    {b : Bool} {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
      (Oracle.slLeaf (query .signing) seed (seedNode (splitSeed e).1) pos idx)
      (Oracle.slLeaf (query .signing) seed (seedNode (splitSeed e).1) pos idx) sL sR pastL pastR := by
  unfold Oracle.slLeaf
  have hchain : ∀ c b' f' p' uL uR qL qR,
      PhaseInv BadAnchor targetLen rest dL dR b' f' p' uL uR qL qR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b' (NodeRelAt rest dL dR) f' p'
        (Oracle.slSecret (query .signing) seed (seedNode (splitSeed e).1) ⟨pos, idx⟩ c >>= fun v =>
          WotsC.walk (Oracle.slStep (query .signing) seed ⟨pos, idx⟩ c) 0 v 15)
        (Oracle.slSecret (query .signing) seed (seedNode (splitSeed e).1) ⟨pos, idx⟩ c >>= fun v =>
          WotsC.walk (Oracle.slStep (query .signing) seed ⟨pos, idx⟩ c) 0 v 15) uL uR qL qR := by
    intro c b' f' p' uL uR qL qR inv'
    have ⟨hs1, hs2⟩ := addressed_secret_swap goodL goodR seed
      (statelessAddressBytes pos (.wotsPrf idx.toUInt32 c.toUInt32)) rfl
    apply (inv'.coupled_priv_node releaseL releaseR .signing rfl _ _ hs1 hs2 (fun _ => rfl)).bind
    intro b1 vL vR f1 p1 s1L s1R p1L p1R _ hv inv1
    exact PhaseCoupled.walk
      (fun j b2 wL wR f2 p2 s2L s2R p2L p2R hw inv2 =>
        slStep_phase_coupled goodL goodR seed ⟨pos, idx⟩ c j wL wR hw inv2)
      15 0 b1 vL vR f1 p1 s1L s1R p1L p1R hv inv1
  apply (mapM_nodeRelAt_coupled hchain (List.range 35) b f p sL sR pastL pastR inv).bind
  intro b1 tsL tsR f1 p1 s1L s1R p1L p1R _ hts inv1
  unfold Oracle.tweak
  have ⟨h1, h2, h3⟩ := addressed_swap_pair goodL goodR seed
    (statelessAddressBytes pos (.wotsPk idx.toUInt32)) rfl tsL tsR hts
  exact inv1.coupled_priv_node releaseL releaseR .signing rfl _ _ h1 h2 h3

private theorem slParent_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (seed : Node) (pos : Position) (h j : Nat) {b : Bool} (lL lR rL rR : Node)
    (hl : NodeRelAt rest dL dR b lL lR) (hr : NodeRelAt rest dL dR b rL rR)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
      (Oracle.slParent (query .signing) seed pos h j lL rL)
      (Oracle.slParent (query .signing) seed pos h j lR rR) sL sR pastL pastR := by
  unfold Oracle.slParent Oracle.tweak
  have ⟨hp1, hp2, hp3⟩ := addressed_swap_pair goodL goodR seed
    (statelessAddressBytes pos (.xmss h.toUInt32 j.toUInt32)) rfl [lL, rL] [lR, rR] ⟨hl, hr, trivial⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at hp1 hp2 hp3
  exact inv.coupled_priv_node releaseL releaseR .signing rfl _ _
    (by simpa [List.append_assoc] using hp1) (by simpa [List.append_assoc] using hp2)
    (fun hb => by simpa [List.append_assoc] using hp3 hb)

private theorem climb_phase_eq_last
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (seed : Node) (pos : Position)
    (hbad : ∀ a, IsControlOrRootInput seed a → BadAnchor a) :
    ∀ (xsL xsR : List Node) (h i : Nat) (b : Bool) (vL vR : Node) f p sL sR pastL pastR,
      h + xsL.length = Params.xmssHeight → xsL ≠ [] →
      NodeRelAt rest dL dR b vL vR → ListNodeRelAt rest dL dR b xsL xsR →
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (fun _ x y => x = y) f p
        (Oracle.climb (Oracle.slParent (query .signing) seed pos) h i vL xsL)
        (Oracle.climb (Oracle.slParent (query .signing) seed pos) h i vR xsR) sL sR pastL pastR
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, hne, _, _, _ => False.elim (hne rfl)
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrel, _ => False.elim hrel
  | [xL], [xR], h, i, b, vL, vR, f, p, sL, sR, pastL, pastR, hht, _, hv, ⟨hx, _⟩, inv => by
      simp only [Oracle.climb]
      have htop : h + 1 = Params.xmssHeight := by simpa using hht
      split
      · unfold Oracle.slParent Oracle.tweak
        let inL := paddedSeed seed ++ statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (vL.val ++ xL.val)
        let inR := paddedSeed seed ++ statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (vR.val ++ xR.val)
        change PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (fun _ x y => x = y) f p
          ((query .signing inL >>= fun d => .done (truncate16 d)) >>= fun n => .done n)
          ((query .signing inR >>= fun d => .done (truncate16 d)) >>= fun n => .done n) sL sR pastL pastR
        have ⟨hp1, hp2, hp3⟩ := addressed_swap_pair goodL goodR seed
          (statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32)) rfl [vL, xL] [vR, xR] ⟨hv, hx, trivial⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at hp1 hp2 hp3
        have hq : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (fun _ x y => x = y ∧ x ∈ rest) f p
            (query .signing inL) (query .signing inR) sL sR pastL pastR :=
          inv.coupled_priv_eq releaseL releaseR .signing rfl inL inR
            (by simpa [inL, inR, List.append_assoc] using hp1)
            (by simpa [inL, inR, List.append_assoc] using hp2)
            (fun hb => by simpa [inL, inR, List.append_assoc] using hp3 hb)
            (hbad _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨pos, (i / 2).toUInt32, vL, xL, by simp [inL, htop]⟩)))))
        have hnode : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (fun _ x y => x = y) f p
            (query .signing inL >>= fun d => .done (truncate16 d))
            (query .signing inR >>= fun d => .done (truncate16 d)) sL sR pastL pastR := by
          apply hq.bind
          intro b1 dL' dR' f1 p1 s1L s1R p1L p1R _ ⟨hd, _⟩ inv1
          subst hd; exact PhaseCoupled.done rfl inv1
        apply hnode.bind
        intro b2 nL nR f2 p2 s2L s2R p2L p2R _ hn inv2
        subst hn; exact PhaseCoupled.done rfl inv2
      · unfold Oracle.slParent Oracle.tweak
        let inL := paddedSeed seed ++ statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (xL.val ++ vL.val)
        let inR := paddedSeed seed ++ statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (xR.val ++ vR.val)
        change PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (fun _ x y => x = y) f p
          ((query .signing inL >>= fun d => .done (truncate16 d)) >>= fun n => .done n)
          ((query .signing inR >>= fun d => .done (truncate16 d)) >>= fun n => .done n) sL sR pastL pastR
        have ⟨hp1, hp2, hp3⟩ := addressed_swap_pair goodL goodR seed
          (statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32)) rfl [xL, vL] [xR, vR] ⟨hx, hv, trivial⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at hp1 hp2 hp3
        have hq : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (fun _ x y => x = y ∧ x ∈ rest) f p
            (query .signing inL) (query .signing inR) sL sR pastL pastR :=
          inv.coupled_priv_eq releaseL releaseR .signing rfl inL inR
            (by simpa [inL, inR, List.append_assoc] using hp1)
            (by simpa [inL, inR, List.append_assoc] using hp2)
            (fun hb => by simpa [inL, inR, List.append_assoc] using hp3 hb)
            (hbad _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨pos, (i / 2).toUInt32, xL, vL, by simp [inL, htop]⟩)))))
        have hnode : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (fun _ x y => x = y) f p
            (query .signing inL >>= fun d => .done (truncate16 d))
            (query .signing inR >>= fun d => .done (truncate16 d)) sL sR pastL pastR := by
          apply hq.bind
          intro b1 dL' dR' f1 p1 s1L s1R p1L p1R _ ⟨hd, _⟩ inv1
          subst hd; exact PhaseCoupled.done rfl inv1
        apply hnode.bind
        intro b2 nL nR f2 p2 s2L s2R p2L p2R _ hn inv2
        subst hn; exact PhaseCoupled.done rfl inv2
  | xL :: yL :: xsL, xR :: yR :: xsR, h, i, b, vL, vR, f, p, sL, sR, pastL, pastR, hht, _, hv, ⟨hx, hxs⟩, inv => by
      simp only [Oracle.climb]
      have hht' : h + 1 + (yL :: xsL).length = Params.xmssHeight := by simp at hht ⊢; omega
      split
      · apply (slParent_phase_coupled goodL goodR seed pos (h + 1) (i / 2) vL vR xL xR hv hx inv).bind
        intro b1 nL nR f1 p1 s1L s1R p1L p1R hle1 hn inv1
        exact climb_phase_eq_last goodL goodR seed pos hbad
          (yL :: xsL) (yR :: xsR) (h + 1) (i / 2) b1 nL nR f1 p1 s1L s1R p1L p1R
          hht' (List.cons_ne_nil _ _) hn (hxs.mono hle1) inv1
      · apply (slParent_phase_coupled goodL goodR seed pos (h + 1) (i / 2) xL xR vL vR hx hv inv).bind
        intro b1 nL nR f1 p1 s1L s1R p1L p1R hle1 hn inv1
        exact climb_phase_eq_last goodL goodR seed pos hbad
          (yL :: xsL) (yR :: xsR) (h + 1) (i / 2) b1 nL nR f1 p1 s1L s1R p1L p1R
          hht' (List.cons_ne_nil _ _) hn (hxs.mono hle1) inv1
  | [_], _ :: _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, h⟩, _ => False.elim h
  | _ :: _ :: _, [_], _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, h⟩, _ => False.elim h

private theorem signLayers_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (seed : Node)
    (hbad : ∀ a, IsControlOrRootInput seed a → BadAnchor a) :
    ∀ (sites : List Stateless.Site) (msg : Node) b f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b
        (fun b' x y => ListNodeRelAt rest dL dR b' x y ∧ x.length = sites.length * 44 ∧ y.length = sites.length * 44) f p
        (Oracle.signLayers (query .signing) seed (seedNode (splitSeed e).1) msg sites)
        (Oracle.signLayers (query .signing) seed (seedNode (splitSeed e).1) msg sites) sL sR pastL pastR
  | [], _, _, _, _, _, _, _, _, inv => PhaseCoupled.done ⟨trivial, rfl, rfl⟩ inv
  | s :: ss, msg, b, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.signLayers]
      have hsec : ∀ c b' f' p' uL uR qL qR,
          PhaseInv BadAnchor targetLen rest dL dR b' f' p' uL uR qL qR →
          PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b' (NodeRelAt rest dL dR) f' p'
            (Oracle.slSecret (query .signing) seed (seedNode (splitSeed e).1) s c)
            (Oracle.slSecret (query .signing) seed (seedNode (splitSeed e).1) s c) uL uR qL qR := by
        intro c b' f' p' uL uR qL qR inv'
        have ⟨hs1, hs2⟩ := addressed_secret_swap goodL goodR seed
          (statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 c.toUInt32)) rfl
        exact inv'.coupled_priv_node releaseL releaseR .signing rfl _ _ hs1 hs2 (fun _ => rfl)
      apply (PhaseCoupled.chains hsec
        (fun c j b' vL vR f' p' uL uR qL qR hv inv' =>
          slStep_phase_coupled goodL goodR seed s c j vL vR hv inv')
        (twDigits msg) 0 b f p sL sR pastL pastR inv).bind
      intro b1 vsL vsR f1 p1 s1L s1R p1L p1R _ ⟨hvs, hvsLen⟩ inv1
      have hvs35 : vsL.length = 35 := hvsLen.trans (twDigits_length msg)
      apply (PhaseCoupled.path
        (fun i b' f' p' uL uR qL qR inv' => slLeaf_phase_coupled goodL goodR seed s.position i inv')
        (fun h j b' lL lR rL rR f' p' uL uR qL qR hl hr inv' =>
          slParent_phase_coupled goodL goodR seed s.position h j lL lR rL rR hl hr inv')
        Params.xmssHeight 0 s.keypair b1 f1 p1 s1L s1R p1L p1R inv1).bind
      intro b2 authL authR f2 p2 s2L s2R p2L p2R hle2 ⟨hauth, hauthLen⟩ inv2
      have hsigRel : ListNodeRelAt rest dL dR b2 (vsL ++ authL) (vsR ++ authR) :=
        (hvs.mono hle2).append hauth
      have hdrop : ((vsL ++ authL).drop 35).length = Params.xmssHeight := by simp [hvs35, hauthLen]
      have hxmss : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b2 (fun _ x y => x = y) f2 p2
          (Oracle.xmss (query .signing) seed s msg (vsL ++ authL))
          (Oracle.xmss (query .signing) seed s msg (vsR ++ authR)) s2L s2R p2L p2R := by
        unfold Oracle.xmss
        apply (PhaseCoupled.endpoints
          (fun c j b' vL vR f' p' uL uR qL qR hv inv' =>
            slStep_phase_coupled goodL goodR seed s c j vL vR hv inv')
          (twDigits msg) ((vsL ++ authL).take 35) ((vsR ++ authR).take 35) 0 b2 f2 p2 s2L s2R p2L p2R
          (hsigRel.take 35) inv2).bind
        intro b3 tsL tsR f3 p3 s3L s3R p3L p3R hle3 hts inv3
        have hleaf : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b3 (NodeRelAt rest dL dR) f3 p3
            (Oracle.tweak (query .signing) seed s.position (.wotsPk s.keypair.toUInt32) (tsL.flatMap Subtype.val))
            (Oracle.tweak (query .signing) seed s.position (.wotsPk s.keypair.toUInt32) (tsR.flatMap Subtype.val))
            s3L s3R p3L p3R := by
          unfold Oracle.tweak
          have ⟨h1, h2, h3⟩ := addressed_swap_pair goodL goodR seed
            (statelessAddressBytes s.position (.wotsPk s.keypair.toUInt32)) rfl tsL tsR hts
          exact inv3.coupled_priv_node releaseL releaseR .signing rfl _ _ h1 h2 h3
        apply hleaf.bind
        intro b4 lL lR f4 p4 s4L s4R p4L p4R hle4 hl inv4
        have hne : (vsL ++ authL).drop 35 ≠ [] := by
          intro h; rw [h] at hdrop; simp [Params.xmssHeight] at hdrop
        exact climb_phase_eq_last goodL goodR seed s.position hbad
          ((vsL ++ authL).drop 35) ((vsR ++ authR).drop 35) 0 s.keypair b4 lL lR f4 p4 s4L s4R p4L p4R
          (by omega) hne hl (((hsigRel.mono hle3).mono hle4).drop 35) inv4
      apply hxmss.bind
      intro b3 rootL rootR f3 p3 s3L s3R p3L p3R hle3 hroot inv3
      subst hroot
      apply (signLayers_phase_coupled goodL goodR seed hbad ss rootL
        b3 f3 p3 s3L s3R p3L p3R inv3).bind
      intro b4 restL restR f4 p4 s4L s4R p4L p4R hle4 ⟨hrest, hrestL, hrestR⟩ inv4
      have hsigLenL : (vsL ++ authL).length = 44 := by simp [hvs35, hauthLen, Params.xmssHeight]
      have hsigLenR : (vsR ++ authR).length = 44 := (listNodeRelAt_length_eq hsigRel).symm.trans hsigLenL
      exact PhaseCoupled.done ⟨((hsigRel.mono hle3).mono hle4).append hrest,
        by rw [List.length_append, hsigLenL, hrestL, List.length_cons, Nat.succ_mul]; omega,
        by rw [List.length_append, hsigLenR, hrestR, List.length_cons, Nat.succ_mul]; omega⟩ inv4

/-- Unconditional stateless signing coupling under `PhaseInv` (zero `DrawSignerSafe` premise). -/
theorem slSign_phase_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (hseedGood : goodPubSeed e)
    (kL kR : StatefulSecretKey)
    (hskL : kL.skSeed = seedNode (splitSeed e).1) (hskR : kR.skSeed = seedNode (splitSeed e).1)
    (hprfL : kL.skPrf = seedNode (splitSeed e).2.1) (hprfR : kR.skPrf = seedNode (splitSeed e).2.1)
    (hpk : kL.publicKey = kR.publicKey)
    (hpub : kR.publicKey.seed = seedNode (splitSeed e).2.2)
    (hslRoot : kR.publicKey.slRoot ∈ rest.map truncate16)
    (framed : Bytes) (hfrLen : 16 ≤ framed.length) (rand : Option Node)
    {b : Bool} {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR)
    (hbad : ∀ a, IsControlOrRootInput kR.publicKey.seed a → BadAnchor a) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (fun _ x y => SigFieldRel dL dR x y) f p
      (Except.ok <$> Oracle.slSign (query .signing) kL framed rand)
      (Except.ok <$> Oracle.slSign (query .signing) kR framed rand) sL sR pastL pastR := by
  change PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (fun _ x y => SigFieldRel dL dR x y) f p
    (Oracle.slSign (query .signing) kL framed rand >>= fun bs => .done (.ok bs))
    (Oracle.slSign (query .signing) kR framed rand >>= fun bs => .done (.ok bs)) sL sR pastL pastR
  have hraw : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b
      (fun _ bL bR => bL = bR ∨ truncate16 dL ∈ sigNodes bL ∧ truncate16 dR ∈ sigNodes bR) f p
      (Oracle.slSign (query .signing) kL framed rand)
      (Oracle.slSign (query .signing) kR framed rand) sL sR pastL pastR := by
    unfold Oracle.slSign
    rw [hskL, hskR, hprfL, hprfR, hpk]
    apply (hmac_phase_coupled (e := e) goodL goodR 0 (Or.inl rfl)
      ((rand.getD kR.publicKey.seed).val ++ framed) inv).bind
    intro b1 rL rR f1 p1 s1L s1R p1L p1R _ hr inv1
    apply (selection_phase_coupled goodL goodR hseedGood kR.publicKey hpub hslRoot
      rL rR framed hfrLen hr inv1 hbad).bind
    intro b2 selL selR f2 p2 s2L s2R p2L p2R _ ⟨hsel, hidxLen, hsitesLen⟩ inv2
    subst hsel
    apply (mapM_listNodeRelAt_coupled 14
      (fun idx b' f' p' uL uR qL qR inv' =>
        forsOpen_phase_coupled goodL goodR kR.publicKey.seed selL.bottom idx inv')
      selL.indices b2 f2 p2 s2L s2R p2L p2R inv2).bind
    intro b3 fsL fsR f3 p3 s3L s3R p3L p3R _ ⟨hfs, hfsLenL, hfsLenR⟩ inv3
    have hrec : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b3 (fun _ x y => x = y) f3 p3
        (Oracle.recoverForest (query .signing) kR.publicKey.seed selL fsL.flatten)
        (Oracle.recoverForest (query .signing) kR.publicKey.seed selL fsR.flatten) s3L s3R p3L p3R := by
      unfold Oracle.recoverForest
      apply (forest_phase_coupled goodL goodR kR.publicKey.seed selL.bottom selL.indices
        fsL.flatten fsR.flatten b3 f3 p3 s3L s3R p3L p3R hfs inv3).bind
      intro b4 rsL rsR f4 p4 s4L s4R p4L p4R _ hrs inv4
      unfold Oracle.tweak
      change PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b4 (fun _ x y => x = y) f4 p4
        (query .signing _ >>= fun d => .done (truncate16 d))
        (query .signing _ >>= fun d => .done (truncate16 d)) s4L s4R p4L p4R
      have ⟨h1, h2, h3⟩ := addressed_swap_pair goodL goodR kR.publicKey.seed
        (statelessAddressBytes selL.bottom.position (.forsRoots selL.bottom.keypair.toUInt32)) rfl rsL rsR hrs
      have hq := inv4.coupled_priv_eq releaseL releaseR .signing rfl _ _ h1 h2 h3
        (hbad _ (Or.inr (Or.inr (Or.inl ⟨selL.bottom.position, selL.bottom.keypair.toUInt32, rsL, rfl⟩))))
      apply hq.bind
      intro b5 vL vR f5 p5 s5L s5R p5L p5R _ ⟨hv, _⟩ inv5
      subst hv; exact PhaseCoupled.done rfl inv5
    apply hrec.bind
    intro b4 rootL rootR f4 p4 s4L s4R p4L p4R _ hroot inv4
    subst hroot
    apply (signLayers_phase_coupled goodL goodR kR.publicKey.seed hbad
      selL.sites rootL b4 f4 p4 s4L s4R p4L p4R inv4).bind
    intro b5 htL htR f5 p5 s5L s5R p5L p5R _ ⟨hht, hhtLenL, hhtLenR⟩ inv5
    refine PhaseCoupled.done ?_ inv5
    let sigL : Stateless.Signature :=
      ⟨rL, ⟨fsL.flatten, by omega⟩, ⟨htL, by omega⟩⟩
    let sigR : Stateless.Signature :=
      ⟨rR, ⟨fsR.flatten, by omega⟩, ⟨htR, by omega⟩⟩
    have hnodesL : sigNodes (255 :: (rL.val ++ (fsL.flatten.flatMap Subtype.val ++ htL.flatMap Subtype.val))) =
        rL :: fsL.flatten ++ htL := by
      have hbytes : 255 :: (rL.val ++ (fsL.flatten.flatMap Subtype.val ++ htL.flatMap Subtype.val)) =
          (Signature.stateless sigL).bytes := by
        simp [sigL, Signature.bytes, Stateless.Signature.bytes]
      rw [hbytes, sigNodes, decode_encode (.stateless sigL) trivial]
    have hnodesR : sigNodes (255 :: (rR.val ++ (fsR.flatten.flatMap Subtype.val ++ htR.flatMap Subtype.val))) =
        rR :: fsR.flatten ++ htR := by
      have hbytes : 255 :: (rR.val ++ (fsR.flatten.flatMap Subtype.val ++ htR.flatMap Subtype.val)) =
          (Signature.stateless sigR).bytes := by
        simp [sigR, Signature.bytes, Stateless.Signature.bytes]
      rw [hbytes, sigNodes, decode_encode (.stateless sigR) trivial]
    rcases hr.to_strict.to_nodeRel with rfl | ⟨rfl, rfl⟩
    · rcases listNodeRelAt_eq_or_anchor hfs with hfsEq | ⟨hfL, hfR⟩
      · rcases listNodeRelAt_eq_or_anchor hht with rfl | ⟨hhL, hhR⟩
        · exact Or.inl (by simp [hfsEq])
        · right
          refine ⟨?_, ?_⟩
          · rw [hnodesL]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hhL)
          · rw [hnodesR]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hhR)
      · right
        refine ⟨?_, ?_⟩
        · rw [hnodesL]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hfL)
        · rw [hnodesR]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hfR)
    · right
      refine ⟨?_, ?_⟩
      · rw [hnodesL]; exact List.mem_cons_self
      · rw [hnodesR]; exact List.mem_cons_self
  apply hraw.bind
  intro b' xL xR f' p' uL uR qL qR _ hx inv'
  refine PhaseCoupled.done ?_ inv'
  rcases hx with rfl | ⟨hL, hR⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨xL, xR, rfl, rfl, hL, hR⟩

/-- Full `Oracle.sign` coupling under `PreOrPostInv` (zero `DrawSignerSafe` premise). -/
theorem sign_prepost_coupled
    {e : Fin (2^384)} {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (hseedGood : goodPubSeed e)
    (kL kR : StatefulSecretKey)
    (hskL : kL.skSeed = seedNode (splitSeed e).1) (hskR : kR.skSeed = seedNode (splitSeed e).1)
    (hprfL : kL.skPrf = seedNode (splitSeed e).2.1) (hprfR : kR.skPrf = seedNode (splitSeed e).2.1)
    (hpk : kL.publicKey = kR.publicKey)
    (hpub : kR.publicKey.seed = seedNode (splitSeed e).2.2)
    (hsfRoot : kR.publicKey.sfRoot ∈ rest.map truncate16)
    (hslRoot : kR.publicKey.slRoot ∈ rest.map truncate16)
    (hlay : kL.layout = kR.layout)
    (msg ctx : Bytes) (counter : Option UInt64) (rand : Option Node)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PreOrPostInv BadAnchor targetLen rest dL dR f p sL sR pastL pastR)
    (hbad : ∀ a, IsControlOrRootInput kR.publicKey.seed a → BadAnchor a) :
    PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR (SigFieldRel dL dR) f p
      (Oracle.sign (query .signing) msg ctx kL counter rand)
      (Oracle.sign (query .signing) msg ctx kR counter rand) sL sR pastL pastR := by
  have hphase : ∀ (b : Bool), PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (fun _ x y => SigFieldRel dL dR x y) f p
        (Oracle.sign (query .signing) msg ctx kL counter rand)
        (Oracle.sign (query .signing) msg ctx kR counter rand) sL sR pastL pastR := by
    intro b pinv
    unfold Oracle.sign
    rw [hlay, hpk]
    split
    · exact PhaseCoupled.done (Or.inl rfl) pinv
    · cases hsel : counter.bind (fun q => kR.layout.select q.toNat) with
      | some loc =>
        have hloc : ∃ q, kR.layout.select q = some loc := by
          cases counter with
          | none => cases hsel
          | some q => exact ⟨q.toNat, hsel⟩
        cases hbm : boundMessage ctx kR.publicKey.slRoot msg with
        | error e => exact PhaseCoupled.done (Or.inl rfl) pinv
        | ok framed =>
          have hlen : 16 ≤ framed.length := by
            unfold boundMessage at hbm
            split at hbm
            · cases hbm
            · split at hbm
              · cases hbm
              · cases hbm; simp [kR.publicKey.slRoot.property]; omega
          exact sfSign_phase_coupled goodL goodR hseedGood kL kR hskL hskR hprfL hprfR hpk hpub hsfRoot hlay
            loc hloc framed hlen pinv hbad
      | none =>
        cases hbm : boundMessage ctx kR.publicKey.sfRoot msg with
        | error e => exact PhaseCoupled.done (Or.inl rfl) pinv
        | ok framed =>
          have hlen : 16 ≤ framed.length := by
            unfold boundMessage at hbm
            split at hbm
            · cases hbm
            · split at hbm
              · cases hbm
              · cases hbm; simp [kR.publicKey.sfRoot.property]; omega
          simpa [Functor.map] using slSign_phase_coupled goodL goodR hseedGood kL kR hskL hskR hprfL hprfR
            hpk hpub hslRoot framed hlen rand pinv hbad
  rcases inv with preInv | postInv
  · exact (hphase false preInv).to_prePostCoupled
  · exact (hphase true postInv).to_prePostCoupled

end Shrincs.Security.ROM.FirstHidden
