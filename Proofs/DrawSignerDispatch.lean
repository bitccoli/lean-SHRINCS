import Proofs.DrawSignerCoupling

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Stateless

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- A signing call's paired private inputs satisfy `DrawQueryStep` whenever
    neither side has triggered `prequeryReuse`. -/
def DrawSignerSafe (a₀ : Bytes) (dL dR : Digest) : Prop :=
  ∀ (f : List Bytes) (p : List (Bytes × Bytes))
    (sL sR : Table) (pastL pastR : Trace),
    DrawSignInv a₀ dL dR f p sL sR pastL pastR →
    ∀ (aL aR : Bytes),
      (aL = aR ∨
        ∃ pre suf : Bytes,
          (aL = pre ++ (truncate16 dL).val ++ suf ∧ aR = pre ++ (truncate16 dR).val ++ suf) ∨
          (aL = pre ++ dL.val ++ suf ∧ aR = pre ++ dR.val ++ suf) ∨
          (∃ pre₂ suf₂ : Bytes,
            aL = pre ++ (truncate16 dL).val ++ pre₂ ++ (truncate16 dL).val ++ suf₂ ∧
            aR = pre ++ (truncate16 dR).val ++ pre₂ ++ (truncate16 dR).val ++ suf₂) ∨
          (∃ (pre' : Bytes) (nsL nsR : List Node),
            ListNodeRel dL dR nsL nsR ∧
            aL = pre' ++ nsL.flatMap Subtype.val ∧
            aR = pre' ++ nsR.flatMap Subtype.val)) →
      prequeryReuse pastL .signing aL = false →
      prequeryReuse pastR .signing aR = false →
      DrawQueryStep a₀ f p sL sR aL aR

private theorem coupled_priv_of_safe
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (safe : DrawSignerSafe a₀ dL dR)
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR)
    (aL aR : Bytes)
    (hrel : aL = aR ∨
      ∃ pre suf : Bytes,
        (aL = pre ++ (truncate16 dL).val ++ suf ∧ aR = pre ++ (truncate16 dR).val ++ suf) ∨
        (aL = pre ++ dL.val ++ suf ∧ aR = pre ++ dR.val ++ suf) ∨
        (∃ pre₂ suf₂ : Bytes,
          aL = pre ++ (truncate16 dL).val ++ pre₂ ++ (truncate16 dL).val ++ suf₂ ∧
          aR = pre ++ (truncate16 dR).val ++ pre₂ ++ (truncate16 dR).val ++ suf₂) ∨
        (∃ (pre' : Bytes) (nsL nsR : List Node),
          ListNodeRel dL dR nsL nsR ∧
          aL = pre' ++ nsL.flatMap Subtype.val ∧
          aR = pre' ++ nsR.flatMap Subtype.val)) :
    DrawCoupled a₀ dL dR releaseL releaseR (DigestRel dL dR) f p
      (query .signing aL) (query .signing aR) sL sR pastL pastR := by
  by_cases rL : prequeryReuse pastL .signing aL = true
  · exact Or.inr (Or.inl (by simp [query, jointStopped, hidden, ordinary, rL, JointOutcome.isStop]))
  by_cases rR : prequeryReuse pastR .signing aR = true
  · exact Or.inr (Or.inr (Or.inl (by simp [query, jointStopped, hidden, ordinary, rR, JointOutcome.isStop])))
  have noL : prequeryReuse pastL .signing aL = false := Bool.eq_false_iff.mpr rL
  have noR : prequeryReuse pastR .signing aR = false := Bool.eq_false_iff.mpr rR
  exact inv.coupled_priv_step releaseL releaseR .signing rfl aL aR
    (safe f p sL sR pastL pastR inv aL aR hrel noL noR)

/-- Non-anchor private step returning `Eq` when `aL ≠ a₀ ∨ aR ≠ a₀`. -/
private theorem coupled_priv_eq_of_safe
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (safe : DrawSignerSafe a₀ dL dR)
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR)
    (aL aR : Bytes)
    (hne : aL ≠ a₀ ∨ aR ≠ a₀)
    (hrel : aL = aR ∨
      ∃ pre suf : Bytes,
        (aL = pre ++ (truncate16 dL).val ++ suf ∧ aR = pre ++ (truncate16 dR).val ++ suf) ∨
        (aL = pre ++ dL.val ++ suf ∧ aR = pre ++ dR.val ++ suf) ∨
        (∃ pre₂ suf₂ : Bytes,
          aL = pre ++ (truncate16 dL).val ++ pre₂ ++ (truncate16 dL).val ++ suf₂ ∧
          aR = pre ++ (truncate16 dR).val ++ pre₂ ++ (truncate16 dR).val ++ suf₂) ∨
        (∃ (pre' : Bytes) (nsL nsR : List Node),
          ListNodeRel dL dR nsL nsR ∧
          aL = pre' ++ nsL.flatMap Subtype.val ∧
          aR = pre' ++ nsR.flatMap Subtype.val)) :
    DrawCoupled a₀ dL dR releaseL releaseR Eq f p
      (query .signing aL) (query .signing aR) sL sR pastL pastR := by
  by_cases rL : prequeryReuse pastL .signing aL = true
  · exact Or.inr (Or.inl (by simp [query, jointStopped, hidden, ordinary, rL, JointOutcome.isStop]))
  by_cases rR : prequeryReuse pastR .signing aR = true
  · exact Or.inr (Or.inr (Or.inl (by simp [query, jointStopped, hidden, ordinary, rR, JointOutcome.isStop])))
  have noL : prequeryReuse pastL .signing aL = false := Bool.eq_false_iff.mpr rL
  have noR : prequeryReuse pastR .signing aR = false := Bool.eq_false_iff.mpr rR
  have hstep := safe f p sL sR pastL pastR inv aL aR hrel noL noR
  rcases hstep with h1 | ⟨hL, hR⟩ | h3 | h4
  · exact inv.coupled_priv_eq_step releaseL releaseR .signing rfl aL aR (Or.inl h1)
  · rcases hne with h | h
    · exact absurd hL h
    · exact absurd hR h
  · exact inv.coupled_priv_eq_step releaseL releaseR .signing rfl aL aR (Or.inr (Or.inl h3))
  · exact inv.coupled_priv_eq_step releaseL releaseR .signing rfl aL aR (Or.inr (Or.inr h4))

private theorem ne_anchor_of_ne {a₀ aL aR : Bytes} (h : aL ≠ aR) : aL ≠ a₀ ∨ aR ≠ a₀ := by
  by_cases hL : aL = a₀
  · exact Or.inr (fun hR => h (hL.trans hR.symm))
  · exact Or.inl hL

private theorem coupled_node_of_safe
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (safe : DrawSignerSafe a₀ dL dR)
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR)
    (aL aR : Bytes)
    (hrel : aL = aR ∨
      ∃ pre suf : Bytes,
        (aL = pre ++ (truncate16 dL).val ++ suf ∧ aR = pre ++ (truncate16 dR).val ++ suf) ∨
        (aL = pre ++ dL.val ++ suf ∧ aR = pre ++ dR.val ++ suf) ∨
        (∃ pre₂ suf₂ : Bytes,
          aL = pre ++ (truncate16 dL).val ++ pre₂ ++ (truncate16 dL).val ++ suf₂ ∧
          aR = pre ++ (truncate16 dR).val ++ pre₂ ++ (truncate16 dR).val ++ suf₂) ∨
        (∃ (pre' : Bytes) (nsL nsR : List Node),
          ListNodeRel dL dR nsL nsR ∧
          aL = pre' ++ nsL.flatMap Subtype.val ∧
          aR = pre' ++ nsR.flatMap Subtype.val)) :
    DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
      (truncate16 <$> query .signing aL) (truncate16 <$> query .signing aR) sL sR pastL pastR := by
  change DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
    (query .signing aL >>= fun d => .done (truncate16 d))
    (query .signing aR >>= fun d => .done (truncate16 d)) sL sR pastL pastR
  apply (coupled_priv_of_safe safe inv aL aR hrel).bind
  intro vL vR f' p' uL uR npL npR hv inv'
  refine DrawCoupled.done ?_ inv'
  rcases hv with rfl | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, rfl⟩

private theorem sigPublishes_of_mem_flatMap {v : Node} {ns : List Node} {pre suf : Bytes}
    (hmem : v ∈ ns) :
    SigPublishesNode v (pre ++ ns.flatMap Subtype.val ++ suf) := by
  obtain ⟨ns1, ns2, rfl⟩ := List.append_of_mem hmem
  refine ⟨pre ++ ns1.flatMap Subtype.val, ns2.flatMap Subtype.val ++ suf, ?_⟩
  simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]

private theorem sigPublishes_sub {v : Node} {pre mid suf : Bytes}
    (h : SigPublishesNode v mid) :
    SigPublishesNode v (pre ++ mid ++ suf) := by
  obtain ⟨p1, s1, rfl⟩ := h
  exact ⟨pre ++ p1, s1 ++ suf, by simp [List.append_assoc]⟩

private theorem hmac_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (key payload : Bytes)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR) :
    DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
      (Oracle.hmac (query .signing) key payload)
      (Oracle.hmac (query .signing) key payload) sL sR pastL pastR := by
  unfold Oracle.hmac
  apply (coupled_priv_of_safe safe inv _ _ (Or.inl rfl)).bind
  intro iL iR f1 p1 s1L s1R past1L past1R hi inv1
  apply coupled_node_of_safe safe inv1
  rcases hi with rfl | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨key.map (· ^^^ 0x5c), [], Or.inr (Or.inl ⟨by simp, by simp⟩)⟩

private theorem sfStep_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (seed : Node) (pos : Position) (c j : Nat) (vL vR : Node)
    (hv : NodeRel dL dR vL vR)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR) :
    DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
      (Oracle.sfStep (query .signing) seed pos c j vL)
      (Oracle.sfStep (query .signing) seed pos c j vR) sL sR pastL pastR := by
  unfold Oracle.sfStep chainHash
  apply coupled_node_of_safe safe inv
  rcases hv with rfl | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨paddedSeed seed ++ addressBytes pos (.chain c.toUInt32 j.toUInt32), [],
      Or.inl ⟨by simp, by simp⟩⟩

private theorem slStep_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (seed : Node) (site : Stateless.Site) (c j : Nat) (vL vR : Node)
    (hv : NodeRel dL dR vL vR)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR) :
    DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
      (Oracle.slStep (query .signing) seed site c j vL)
      (Oracle.slStep (query .signing) seed site c j vR) sL sR pastL pastR := by
  unfold Oracle.slStep Oracle.tweak
  apply coupled_node_of_safe safe inv
  rcases hv with rfl | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨paddedSeed seed ++ statelessAddressBytes site.position
      (.chain site.keypair.toUInt32 c.toUInt32 j.toUInt32), [], Or.inl ⟨by simp, by simp⟩⟩

private theorem parent_rel_helper {dL dR : Digest} (pre : Bytes) (lL lR rL rR : Node)
    (hl : NodeRel dL dR lL lR) (hr : NodeRel dL dR rL rR) :
    (pre ++ (lL.val ++ rL.val) = pre ++ (lR.val ++ rR.val)) ∨
    ∃ p1 s1 : Bytes,
      (pre ++ (lL.val ++ rL.val) = p1 ++ (truncate16 dL).val ++ s1 ∧
       pre ++ (lR.val ++ rR.val) = p1 ++ (truncate16 dR).val ++ s1) ∨
      (pre ++ (lL.val ++ rL.val) = p1 ++ dL.val ++ s1 ∧
       pre ++ (lR.val ++ rR.val) = p1 ++ dR.val ++ s1) ∨
      (∃ p2 s2 : Bytes,
        pre ++ (lL.val ++ rL.val) = p1 ++ (truncate16 dL).val ++ p2 ++ (truncate16 dL).val ++ s2 ∧
        pre ++ (lR.val ++ rR.val) = p1 ++ (truncate16 dR).val ++ p2 ++ (truncate16 dR).val ++ s2) ∨
      (∃ (pre' : Bytes) (nsL nsR : List Node),
        ListNodeRel dL dR nsL nsR ∧
        pre ++ (lL.val ++ rL.val) = pre' ++ nsL.flatMap Subtype.val ∧
        pre ++ (lR.val ++ rR.val) = pre' ++ nsR.flatMap Subtype.val) := by
  right
  refine ⟨[], [], Or.inr (Or.inr (Or.inr ⟨pre, [lL, rL], [lR, rR], ⟨hl, hr, trivial⟩, ?_, ?_⟩))⟩ <;>
    simp [List.flatMap_cons]

private theorem mapM_nodeRel_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {gL gR : α → Query Node}
    (hg : ∀ x f p sL sR pastL pastR,
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p (gL x) (gR x) sL sR pastL pastR) :
    ∀ (xs : List α) f p sL sR pastL pastR,
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (ListNodeRel dL dR) f p
        (xs.mapM gL) (xs.mapM gR) sL sR pastL pastR
  | [], _, _, _, _, _, _, inv => DrawCoupled.done trivial inv
  | x :: xs, f, p, sL, sR, pastL, pastR, inv => by
      simp only [List.mapM_cons]
      apply (hg x f p sL sR pastL pastR inv).bind
      intro vL vR f1 p1 s1L s1R past1L past1R hv inv1
      apply (mapM_nodeRel_coupled hg xs f1 p1 s1L s1R past1L past1R inv1).bind
      intro vsL vsR f2 p2 s2L s2R past2L past2R hvs inv2
      exact DrawCoupled.done ⟨hv, hvs⟩ inv2

private theorem sfLeaf_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (kL kR : StatefulSecretKey)
    (hsk : kL.skSeed = kR.skSeed) (hseed : kL.publicKey.seed = kR.publicKey.seed)
    (hlay : kL.layout = kR.layout) (loc : Location)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR) :
    DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
      (Oracle.sfLeaf (query .signing) kL loc)
      (Oracle.sfLeaf (query .signing) kR loc) sL sR pastL pastR := by
  unfold Oracle.sfLeaf
  have hchain : ∀ c f' p' sL' sR' pL' pR',
      DrawSignInv a₀ dL dR f' p' sL' sR' pL' pR' →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f' p'
        (Oracle.sfSecret (query .signing) kL loc.position c >>= fun v =>
          WotsC.walk (Oracle.sfStep (query .signing) kL.publicKey.seed loc.position c) 0 v 15)
        (Oracle.sfSecret (query .signing) kR loc.position c >>= fun v =>
          WotsC.walk (Oracle.sfStep (query .signing) kR.publicKey.seed loc.position c) 0 v 15)
        sL' sR' pL' pR' := by
    intro c f' p' sL' sR' pL' pR' inv'
    have hsec : Oracle.sfSecret (query .signing) kL loc.position c =
        Oracle.sfSecret (query .signing) kR loc.position c := by
      simp [Oracle.sfSecret, hsk, hseed, hlay]
    rw [hsec]
    apply (coupled_node_of_safe safe inv' _ _ (Or.inl rfl)).bind
    intro vL vR f1 p1 s1L s1R p1L p1R hv inv1
    rw [hseed]
    exact DrawCoupled.walk
      (fun j uL uR f2 p2 s2L s2R p2L p2R hu inv2 =>
        sfStep_coupled safe kR.publicKey.seed loc.position c j uL uR hu inv2)
      15 0 vL vR f1 p1 s1L s1R p1L p1R hv inv1
  apply (mapM_nodeRel_coupled hchain (List.range 32) f p sL sR pastL pastR inv).bind
  intro tsL tsR f1 p1 s1L s1R p1L p1R hts inv1
  rw [hseed]
  apply coupled_node_of_safe safe inv1
  exact Or.inr ⟨[], [], Or.inr (Or.inr (Or.inr
    ⟨paddedSeed kR.publicKey.seed ++ addressBytes loc.position .wotsPk, tsL, tsR, hts,
      by simp [List.append_assoc], by simp [List.append_assoc]⟩))⟩

private theorem fxValue_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (kL kR : StatefulSecretKey)
    (hsk : kL.skSeed = kR.skSeed) (hseed : kL.publicKey.seed = kR.publicKey.seed)
    (hlay : kL.layout = kR.layout) :
    ∀ (n : Nat) (loc : Location) f p sL sR pastL pastR,
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
        (Oracle.fxValue (query .signing) kL loc n)
        (Oracle.fxValue (query .signing) kR loc n) sL sR pastL pastR
  | 0, loc, _, _, _, _, _, _, inv => sfLeaf_coupled safe kL kR hsk hseed hlay loc inv
  | n + 1, loc, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.fxValue, hlay]
      split
      · exact sfLeaf_coupled safe kL kR hsk hseed hlay loc inv
      · apply (fxValue_coupled safe kL kR hsk hseed hlay n (Fxmss.child loc 0) f p sL sR pastL pastR inv).bind
        intro lL lR f1 p1 s1L s1R p1L p1R hl inv1
        apply (fxValue_coupled safe kL kR hsk hseed hlay n (Fxmss.child loc 1) f1 p1 s1L s1R p1L p1R inv1).bind
        intro rL rR f2 p2 s2L s2R p2L p2R hr inv2
        rw [hseed]
        unfold parentHash
        exact coupled_node_of_safe safe inv2 _ _ (by
          simpa [List.append_assoc] using parent_rel_helper
            (paddedSeed kR.publicKey.seed ++ addressBytes loc.position .tree) lL lR rL rR hl hr)

private theorem fxOpening_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (kL kR : StatefulSecretKey)
    (hsk : kL.skSeed = kR.skSeed) (hseed : kL.publicKey.seed = kR.publicKey.seed)
    (hlay : kL.layout = kR.layout) (target : Location) :
    ∀ (n : Nat) (loc : Location) f p sL sR pastL pastR,
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR
        (fun oL oR => (oL = none ∧ oR = none) ∨
          ∃ aL aR, oL = some aL ∧ oR = some aR ∧ ListNodeRel dL dR aL aR) f p
        (Oracle.fxOpening (query .signing) kL target loc n)
        (Oracle.fxOpening (query .signing) kR target loc n) sL sR pastL pastR
  | 0, loc, _, _, _, _, _, _, inv => by
      simp only [Oracle.fxOpening]
      split
      · exact DrawCoupled.done (Or.inr ⟨[], [], rfl, rfl, trivial⟩) inv
      · exact DrawCoupled.done (Or.inl ⟨rfl, rfl⟩) inv
  | n + 1, loc, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.fxOpening, hlay]
      split
      · split
        · exact DrawCoupled.done (Or.inr ⟨[], [], rfl, rfl, trivial⟩) inv
        · exact DrawCoupled.done (Or.inl ⟨rfl, rfl⟩) inv
      · apply (fxOpening_coupled safe kL kR hsk hseed hlay target n _ f p sL sR pastL pastR inv).bind
        intro oL oR f1 p1 s1L s1R p1L p1R ho inv1
        rcases ho with ⟨rfl, rfl⟩ | ⟨aL, aR, rfl, rfl, ha⟩
        · exact DrawCoupled.done (Or.inl ⟨rfl, rfl⟩) inv1
        · apply (fxValue_coupled safe kL kR hsk hseed hlay n _ f1 p1 s1L s1R p1L p1R inv1).bind
          intro vL vR f2 p2 s2L s2R p2L p2R hv inv2
          exact DrawCoupled.done (Or.inr ⟨aL ++ [vL], aR ++ [vR], rfl, rfl,
            ha.append ⟨hv, trivial⟩⟩) inv2

private theorem grind_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {testL testR : UInt16 → Query (Option (List Nat))}
    (htest : ∀ (j : UInt16) f p sL sR pastL pastR,
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR Eq f p (testL j) (testR j) sL sR pastL pastR) :
    ∀ (n start : Nat) f p sL sR pastL pastR,
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR Eq f p
        (Oracle.grind testL start n) (Oracle.grind testR start n) sL sR pastL pastR
  | 0, _, _, _, _, _, _, _, inv => DrawCoupled.done rfl inv
  | n + 1, start, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.grind]
      apply (htest start.toUInt16 f p sL sR pastL pastR inv).bind
      intro oL oR f1 p1 s1L s1R p1L p1R ho inv1
      subst ho
      cases oL with
      | some ds => exact DrawCoupled.done rfl inv1
      | none => exact grind_coupled htest n (start + 1) f1 p1 s1L s1R p1L p1R inv1

private theorem grindHash_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (seed : Node) (pos : Position) (mL mR : Digest) (j : UInt16)
    (hm : DigestRel dL dR mL mR)
    (noAnchor : grindInput seed pos mL j ≠ a₀)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR) :
    DrawCoupled a₀ dL dR releaseL releaseR Eq f p
      (wotsDigits <$> grindHash (query .signing) seed pos mL j)
      (wotsDigits <$> grindHash (query .signing) seed pos mR j) sL sR pastL pastR := by
  unfold grindHash
  change DrawCoupled a₀ dL dR releaseL releaseR Eq f p
    ((query .signing (grindInput seed pos mL j) >>= fun d => .done (truncate16 d)) >>= fun n => .done (wotsDigits n))
    ((query .signing (grindInput seed pos mR j) >>= fun d => .done (truncate16 d)) >>= fun n => .done (wotsDigits n))
    sL sR pastL pastR
  have hq : DrawCoupled a₀ dL dR releaseL releaseR Eq f p
      (query .signing (grindInput seed pos mL j))
      (query .signing (grindInput seed pos mR j)) sL sR pastL pastR := by
    apply coupled_priv_eq_of_safe safe inv _ _ (Or.inl noAnchor)
    rcases hm with rfl | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨paddedSeed seed ++ (addressBytes pos .grind).take 10,
        [0, 0, 0, 0, 0, 0, 0, 0, (j >>> 8).toUInt8, j.toUInt8],
        Or.inr (Or.inl ⟨by simp [grindInput, List.append_assoc], by simp [grindInput, List.append_assoc]⟩)⟩
  have hnode : DrawCoupled a₀ dL dR releaseL releaseR Eq f p
      (query .signing (grindInput seed pos mL j) >>= fun d => .done (truncate16 d))
      (query .signing (grindInput seed pos mR j) >>= fun d => .done (truncate16 d)) sL sR pastL pastR := by
    apply hq.bind
    intro vL vR f1 p1 s1L s1R p1L p1R hv inv1
    subst hv
    exact DrawCoupled.done rfl inv1
  apply hnode.bind
  intro nL nR f2 p2 s2L s2R p2L p2R hn inv2
  subst hn
  exact DrawCoupled.done rfl inv2

/-- Stateful signing coupling: under `DrawSignerSafe`, `Oracle.sfSign` is
    `DrawCoupled` with `SigRel dL dR` (either identical wire bytes or both
    signatures publish the patched anchor node) whenever `grindInput ≠ a₀`. -/
theorem sfSign_draw_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (kL kR : StatefulSecretKey)
    (hsk : kL.skSeed = kR.skSeed) (hprf : kL.skPrf = kR.skPrf)
    (hpk : kL.publicKey = kR.publicKey) (hlay : kL.layout = kR.layout)
    (loc : Location) (framed : Bytes)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR)
    (noAnchorGrind : ∀ (j : UInt16) (m : Digest),
      grindInput kR.publicKey.seed loc.position m j ≠ a₀) :
    DrawCoupled a₀ dL dR releaseL releaseR (SigRel dL dR) f p
      (Oracle.sfSign (query .signing) kL loc framed)
      (Oracle.sfSign (query .signing) kR loc framed) sL sR pastL pastR := by
  unfold Oracle.sfSign
  rw [hprf, hpk]
  apply (hmac_coupled safe (kR.skPrf.val ++ List.replicate 48 255)
    (kR.publicKey.seed.val ++ loc.position.bytes ++ framed) inv).bind
  intro rL rR f1 p1 s1L s1R p1L p1R hr inv1
  -- messageHash
  have hmsg : DrawCoupled a₀ dL dR releaseL releaseR (DigestRel dL dR) f1 p1
      (messageHash (query .signing) rL kR.publicKey.seed kR.publicKey.sfRoot loc.position framed)
      (messageHash (query .signing) rR kR.publicKey.seed kR.publicKey.sfRoot loc.position framed)
      s1L s1R p1L p1R := by
    unfold messageHash
    by_cases hreq : rL = rR
    · subst hreq
      apply (coupled_priv_of_safe safe inv1 _ _ (Or.inl rfl)).bind
      intro inL inR f2 p2 s2L s2R p2L p2R hin inv2
      apply coupled_priv_of_safe safe inv2
      rcases hin with rfl | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨rL.val ++ kR.publicKey.seed.val, loc.position.bytes,
          Or.inr (Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩)⟩
    · rcases hr with h | ⟨rfl, rfl⟩
      · exact absurd h hreq
      have hneIn : (truncate16 dL).val ++ kR.publicKey.seed.val ++ kR.publicKey.sfRoot.val ++
            loc.position.bytes ++ framed ≠
          (truncate16 dR).val ++ kR.publicKey.seed.val ++ kR.publicKey.sfRoot.val ++
            loc.position.bytes ++ framed := by
        intro h
        have hlen : (truncate16 dL).val.length = (truncate16 dR).val.length := by
          rw [(truncate16 dL).property, (truncate16 dR).property]
        have h' : (truncate16 dL).val ++ (kR.publicKey.seed.val ++ kR.publicKey.sfRoot.val ++
            loc.position.bytes ++ framed) =
          (truncate16 dR).val ++ (kR.publicKey.seed.val ++ kR.publicKey.sfRoot.val ++
            loc.position.bytes ++ framed) := by
          simpa [List.append_assoc] using h
        have hv : (truncate16 dL).val = (truncate16 dR).val :=
          (List.append_inj h' hlen).1
        exact hreq (Subtype.ext hv)
      apply (coupled_priv_eq_of_safe safe inv1 _ _ (ne_anchor_of_ne hneIn)
        (Or.inr ⟨[], kR.publicKey.seed.val ++ kR.publicKey.sfRoot.val ++
          loc.position.bytes ++ framed,
          Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩)).bind
      intro inL inR f2 p2 s2L s2R p2L p2R hin inv2
      subst hin
      apply coupled_priv_of_safe safe inv2
      exact Or.inr ⟨[], kR.publicKey.seed.val ++ inL.val ++ loc.position.bytes,
        Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
  apply hmsg.bind
  intro mL mR f2 p2 s2L s2R p2L p2R hm inv2
  apply (grind_coupled (fun j f' p' uL uR qL qR inv' =>
    grindHash_coupled safe kR.publicKey.seed loc.position mL mR j hm (noAnchorGrind j mL) inv')
    65536 0 f2 p2 s2L s2R p2L p2R inv2).bind
  intro gL gR f3 p3 s3L s3R p3L p3R hg inv3
  subst hg
  cases gL with
  | none => exact DrawCoupled.done (Or.inl rfl) inv3
  | some pcd =>
    rcases pcd with ⟨c, ds⟩
    rw [hlay]
    apply (fxOpening_coupled safe kL kR hsk (congrArg StatefulPublicKey.seed hpk) hlay
      loc kR.layout.depth Fxmss.root f3 p3 s3L s3R p3L p3R inv3).bind
    intro oL oR f4 p4 s4L s4R p4L p4R ho inv4
    rcases ho with ⟨rfl, rfl⟩ | ⟨authL, authR, rfl, rfl, hauth⟩
    · exact DrawCoupled.done (Or.inl rfl) inv4
    · have hsec : ∀ idx f' p' uL uR qL qR,
          DrawSignInv a₀ dL dR f' p' uL uR qL qR →
          DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f' p'
            (Oracle.sfSecret (query .signing) kL loc.position idx)
            (Oracle.sfSecret (query .signing) kR loc.position idx) uL uR qL qR := by
        intro idx f' p' uL uR qL qR inv'
        have heq : Oracle.sfSecret (query .signing) kL loc.position idx =
            Oracle.sfSecret (query .signing) kR loc.position idx := by
          simp [Oracle.sfSecret, hsk, hpk, hlay]
        rw [heq]
        exact coupled_node_of_safe safe inv' _ _ (Or.inl rfl)
      apply (DrawCoupled.chains hsec
        (fun idx j vL vR f' p' uL uR qL qR hv inv' =>
          sfStep_coupled safe kR.publicKey.seed loc.position idx j vL vR hv inv')
        ds 0 f4 p4 s4L s4R p4L p4R inv4).bind
      intro vsL vsR f5 p5 s5L s5R p5L p5R hvs inv5
      refine DrawCoupled.done ?_ inv5
      rcases hr with rfl | ⟨rfl, rfl⟩
      · rcases hvs.eq_or_anchor with rfl | ⟨hvL, hvR⟩
        · rcases hauth.eq_or_anchor with rfl | ⟨haL, haR⟩
          · exact Or.inl rfl
          · right
            refine ⟨_, _, rfl, rfl, ?_, ?_⟩
            · unfold StatefulSignature.bytes
              simpa [List.append_assoc] using sigPublishes_of_mem_flatMap (pre :=
                [loc.position.height] ++ rL.val ++
                beBytes ((min loc.position.location.depth Params.indexBits + 7) / 8) loc.position.index.toNat ++
                beBytes 2 c.toNat ++ vsL.flatMap Subtype.val) (suf := []) haL
            · unfold StatefulSignature.bytes
              simpa [List.append_assoc] using sigPublishes_of_mem_flatMap (pre :=
                [loc.position.height] ++ rL.val ++
                beBytes ((min loc.position.location.depth Params.indexBits + 7) / 8) loc.position.index.toNat ++
                beBytes 2 c.toNat ++ vsL.flatMap Subtype.val) (suf := []) haR
        · right
          refine ⟨_, _, rfl, rfl, ?_, ?_⟩
          · unfold StatefulSignature.bytes
            simpa [List.append_assoc] using sigPublishes_of_mem_flatMap (pre :=
              [loc.position.height] ++ rL.val ++
              beBytes ((min loc.position.location.depth Params.indexBits + 7) / 8) loc.position.index.toNat ++
              beBytes 2 c.toNat) (suf := authL.flatMap Subtype.val) hvL
          · unfold StatefulSignature.bytes
            simpa [List.append_assoc] using sigPublishes_of_mem_flatMap (pre :=
              [loc.position.height] ++ rL.val ++
              beBytes ((min loc.position.location.depth Params.indexBits + 7) / 8) loc.position.index.toNat ++
              beBytes 2 c.toNat) (suf := authR.flatMap Subtype.val) hvR
      · right
        refine ⟨_, _, rfl, rfl, ?_, ?_⟩
        · unfold StatefulSignature.bytes
          exact ⟨[loc.position.height],
            beBytes ((min loc.position.location.depth Params.indexBits + 7) / 8) loc.position.index.toNat ++
            beBytes 2 c.toNat ++ vsL.flatMap Subtype.val ++ authL.flatMap Subtype.val,
            by simp [List.append_assoc]⟩
        · unfold StatefulSignature.bytes
          exact ⟨[loc.position.height],
            beBytes ((min loc.position.location.depth Params.indexBits + 7) / 8) loc.position.index.toNat ++
            beBytes 2 c.toNat ++ vsR.flatMap Subtype.val ++ authR.flatMap Subtype.val,
            by simp [List.append_assoc]⟩

private theorem selection_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (pk : StatefulPublicKey) (rL rR : Node) (framed : Bytes)
    (hr : NodeRel dL dR rL rR)
    (noAnchorSelect : ∀ (r : Node) (inner : Digest),
      r.val ++ pk.seed.val ++ inner.val ++ [0, 0, 0, 0] ≠ a₀)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR) :
    DrawCoupled a₀ dL dR releaseL releaseR Eq f p
      (Oracle.selection (query .signing) pk rL framed)
      (Oracle.selection (query .signing) pk rR framed) sL sR pastL pastR := by
  unfold Oracle.selection
  have houter : ∀ (inL inR : Digest) f2 p2 s2L s2R p2L p2R,
      (rL = rR → DigestRel dL dR inL inR) →
      (rL ≠ rR → inL = inR) →
      DrawSignInv a₀ dL dR f2 p2 s2L s2R p2L p2R →
      DrawCoupled a₀ dL dR releaseL releaseR Eq f2 p2
        (selectDigest <$> query .signing ((rL.val ++ pk.seed.val) ++ inL.val ++ [0, 0, 0, 0]))
        (selectDigest <$> query .signing ((rR.val ++ pk.seed.val) ++ inR.val ++ [0, 0, 0, 0]))
        s2L s2R p2L p2R := by
    intro inL inR f2 p2 s2L s2R p2L p2R hEq hNe inv2
    change DrawCoupled a₀ dL dR releaseL releaseR Eq f2 p2
      (query .signing _ >>= fun d => .done (selectDigest d))
      (query .signing _ >>= fun d => .done (selectDigest d)) s2L s2R p2L p2R
    have hq : DrawCoupled a₀ dL dR releaseL releaseR Eq f2 p2
        (query .signing ((rL.val ++ pk.seed.val) ++ inL.val ++ [0, 0, 0, 0]))
        (query .signing ((rR.val ++ pk.seed.val) ++ inR.val ++ [0, 0, 0, 0]))
        s2L s2R p2L p2R := by
      apply coupled_priv_eq_of_safe safe inv2 _ _ (Or.inl (by
        simpa [List.append_assoc] using noAnchorSelect rL inL))
      by_cases hreq : rL = rR
      · subst hreq
        rcases hEq rfl with rfl | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨rL.val ++ pk.seed.val, [0, 0, 0, 0],
            Or.inr (Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩)⟩
      · have hin := hNe hreq
        subst hin
        rcases hr with h | ⟨rfl, rfl⟩
        · exact absurd h hreq
        · exact Or.inr ⟨[], pk.seed.val ++ inL.val ++ [0, 0, 0, 0],
            Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
    apply hq.bind
    intro vL vR f3 p3 s3L s3R p3L p3R hv inv3
    subst hv
    exact DrawCoupled.done rfl inv3
  by_cases hreq : rL = rR
  · subst hreq
    apply (coupled_priv_of_safe safe inv _ _ (Or.inl rfl)).bind
    intro inL inR f2 p2 s2L s2R p2L p2R hin inv2
    exact houter inL inR f2 p2 s2L s2R p2L p2R (fun _ => hin) (fun h => absurd rfl h) inv2
  · rcases hr with h | ⟨rfl, rfl⟩
    · exact absurd h hreq
    have hneIn : ((truncate16 dL).val ++ pk.seed.val) ++ pk.slRoot.val ++ framed ≠
        ((truncate16 dR).val ++ pk.seed.val) ++ pk.slRoot.val ++ framed := by
      intro h
      have hlen : (truncate16 dL).val.length = (truncate16 dR).val.length := by
        rw [(truncate16 dL).property, (truncate16 dR).property]
      have h' : (truncate16 dL).val ++ (pk.seed.val ++ pk.slRoot.val ++ framed) =
        (truncate16 dR).val ++ (pk.seed.val ++ pk.slRoot.val ++ framed) := by
        simpa [List.append_assoc] using h
      exact hreq (Subtype.ext (List.append_inj h' hlen).1)
    apply (coupled_priv_eq_of_safe safe inv _ _ (ne_anchor_of_ne hneIn)
      (Or.inr ⟨[], pk.seed.val ++ pk.slRoot.val ++ framed,
        Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩)).bind
    intro inL inR f2 p2 s2L s2R p2L p2R hin inv2
    exact houter inL inR f2 p2 s2L s2R p2L p2R (fun h => absurd h hreq) (fun _ => hin) inv2

private theorem forsOpen_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (seed sk : Node) (site : Stateless.Site) (idx : Nat)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR) :
    DrawCoupled a₀ dL dR releaseL releaseR (ListNodeRel dL dR) f p
      (Oracle.forsOpen (query .signing) seed sk site idx)
      (Oracle.forsOpen (query .signing) seed sk site idx) sL sR pastL pastR := by
  unfold Oracle.forsOpen
  apply (coupled_node_of_safe safe inv _ _ (Or.inl rfl)).bind
  intro vL vR f1 p1 s1L s1R p1L p1R hv inv1
  have hleaf : ∀ j f' p' uL uR qL qR,
      DrawSignInv a₀ dL dR f' p' uL uR qL qR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f' p'
        (Oracle.tweak (query .signing) seed site.position
          (.forsPrf site.keypair.toUInt32 j.toUInt32) sk.val >>= fun w =>
          Oracle.forsHash (query .signing) seed site 0 j w.val)
        (Oracle.tweak (query .signing) seed site.position
          (.forsPrf site.keypair.toUInt32 j.toUInt32) sk.val >>= fun w =>
          Oracle.forsHash (query .signing) seed site 0 j w.val) uL uR qL qR := by
    intro j f' p' uL uR qL qR inv'
    apply (coupled_node_of_safe safe inv' _ _ (Or.inl rfl)).bind
    intro wL wR f2 p2 s2L s2R p2L p2R hw inv2
    unfold Oracle.forsHash Oracle.tweak
    apply coupled_node_of_safe safe inv2
    rcases hw with rfl | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨paddedSeed seed ++ statelessAddressBytes site.position
        (.forsTree site.keypair.toUInt32 (0 : Nat).toUInt32 j.toUInt32), [],
        Or.inl ⟨by simp, by simp⟩⟩
  have hpar : ∀ h j lL lR rL rR f' p' uL uR qL qR,
      NodeRel dL dR lL lR → NodeRel dL dR rL rR →
      DrawSignInv a₀ dL dR f' p' uL uR qL qR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f' p'
        (Oracle.forsParent (query .signing) seed site h j lL rL)
        (Oracle.forsParent (query .signing) seed site h j lR rR) uL uR qL qR := by
    intro h j lL lR rL rR f' p' uL uR qL qR hl hr inv'
    unfold Oracle.forsParent Oracle.forsHash Oracle.tweak
    exact coupled_node_of_safe safe inv' _ _ (by
      simpa [List.append_assoc] using parent_rel_helper
        (paddedSeed seed ++ statelessAddressBytes site.position
          (.forsTree site.keypair.toUInt32 h.toUInt32 j.toUInt32)) lL lR rL rR hl hr)
  apply (DrawCoupled.path hleaf hpar Params.forsHeight 0 idx f1 p1 s1L s1R p1L p1R inv1).bind
  intro authL authR f2 p2 s2L s2R p2L p2R hauth inv2
  exact DrawCoupled.done ⟨hv, hauth⟩ inv2

private theorem listNodeRel_flatten {dL dR : Digest} :
    ∀ {xs ys : List (List Node)},
      (∀ i, ListNodeRel dL dR (xs.getD i []) (ys.getD i [])) →
      xs.length = ys.length →
      ListNodeRel dL dR xs.flatten ys.flatten
  | [], [], _, _ => trivial
  | x :: xs, y :: ys, h, hlen => by
      simp only [List.flatten_cons]
      refine ListNodeRel.append (h 0) (listNodeRel_flatten (fun i => h (i + 1)) (by simpa using hlen))
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen

private theorem mapM_listNodeRel_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {gL gR : α → Query (List Node)}
    (hg : ∀ x f p sL sR pastL pastR,
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (ListNodeRel dL dR) f p (gL x) (gR x) sL sR pastL pastR) :
    ∀ (xs : List α) f p sL sR pastL pastR,
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR
        (fun a b => ListNodeRel dL dR a.flatten b.flatten) f p
        (xs.mapM gL) (xs.mapM gR) sL sR pastL pastR
  | [], _, _, _, _, _, _, inv => DrawCoupled.done trivial inv
  | x :: xs, f, p, sL, sR, pastL, pastR, inv => by
      simp only [List.mapM_cons]
      apply (hg x f p sL sR pastL pastR inv).bind
      intro vL vR f1 p1 s1L s1R p1L p1R hv inv1
      apply (mapM_listNodeRel_coupled hg xs f1 p1 s1L s1R p1L p1R inv1).bind
      intro vsL vsR f2 p2 s2L s2R p2L p2R hvs inv2
      exact DrawCoupled.done (by simpa [List.flatten_cons] using ListNodeRel.append hv hvs) inv2

private theorem forest_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (seed : Node) (site : Stateless.Site) :
    ∀ (idxs : List Nat) (sigL sigR : List Node) f p sL sR pastL pastR,
      ListNodeRel dL dR sigL sigR →
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (ListNodeRel dL dR) f p
        (Oracle.forest (query .signing) seed site idxs sigL)
        (Oracle.forest (query .signing) seed site idxs sigR) sL sR pastL pastR
  | [], _, _, _, _, _, _, _, _, _, inv => DrawCoupled.done trivial inv
  | _ :: _, [], [], _, _, _, _, _, _, _, inv => DrawCoupled.done trivial inv
  | _ :: _, [], _ :: _, _, _, _, _, _, _, h, _ => False.elim h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, h, _ => False.elim h
  | i :: is, vL :: vsL, vR :: vsR, f, p, sL, sR, pastL, pastR, ⟨hv, hvs⟩, inv => by
      simp only [Oracle.forest]
      have hleaf : DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
          (Oracle.forsHash (query .signing) seed site 0 i vL.val)
          (Oracle.forsHash (query .signing) seed site 0 i vR.val) sL sR pastL pastR := by
        unfold Oracle.forsHash Oracle.tweak
        apply coupled_node_of_safe safe inv
        rcases hv with rfl | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨paddedSeed seed ++ statelessAddressBytes site.position
            (.forsTree site.keypair.toUInt32 (0 : Nat).toUInt32 i.toUInt32), [],
            Or.inl ⟨by simp, by simp⟩⟩
      apply hleaf.bind
      intro lL lR f1 p1 s1L s1R p1L p1R hl inv1
      have hpar : ∀ h j aL aR bL bR f' p' uL uR qL qR,
          NodeRel dL dR aL aR → NodeRel dL dR bL bR →
          DrawSignInv a₀ dL dR f' p' uL uR qL qR →
          DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f' p'
            (Oracle.forsParent (query .signing) seed site h j aL bL)
            (Oracle.forsParent (query .signing) seed site h j aR bR) uL uR qL qR := by
        intro h j aL aR bL bR f' p' uL uR qL qR ha hb inv'
        unfold Oracle.forsParent Oracle.forsHash Oracle.tweak
        exact coupled_node_of_safe safe inv' _ _ (by
          simpa [List.append_assoc] using parent_rel_helper
            (paddedSeed seed ++ statelessAddressBytes site.position
              (.forsTree site.keypair.toUInt32 h.toUInt32 j.toUInt32)) aL aR bL bR ha hb)
      apply (DrawCoupled.climb hpar (vsL.take Params.forsHeight) (vsR.take Params.forsHeight)
        0 i lL lR f1 p1 s1L s1R p1L p1R hl (hvs.take Params.forsHeight) inv1).bind
      intro rL rR f2 p2 s2L s2R p2L p2R hr inv2
      apply (forest_coupled safe seed site is (vsL.drop Params.forsHeight) (vsR.drop Params.forsHeight)
        f2 p2 s2L s2R p2L p2R (hvs.drop Params.forsHeight) inv2).bind
      intro rsL rsR f3 p3 s3L s3R p3L p3R hrs inv3
      exact DrawCoupled.done ⟨hr, hrs⟩ inv3

private theorem recoverForest_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (seed : Node) (sel : Stateless.Selection) (sigL sigR : List Node)
    (hsig : ListNodeRel dL dR sigL sigR)
    (noAnchorForsRoots : ∀ (roots : List Node),
      paddedSeed seed ++ statelessAddressBytes sel.bottom.position
        (.forsRoots sel.bottom.keypair.toUInt32) ++ roots.flatMap Subtype.val ≠ a₀)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR) :
    DrawCoupled a₀ dL dR releaseL releaseR Eq f p
      (Oracle.recoverForest (query .signing) seed sel sigL)
      (Oracle.recoverForest (query .signing) seed sel sigR) sL sR pastL pastR := by
  unfold Oracle.recoverForest
  apply (forest_coupled safe seed sel.bottom sel.indices sigL sigR f p sL sR pastL pastR hsig inv).bind
  intro rsL rsR f1 p1 s1L s1R p1L p1R hrs inv1
  unfold Oracle.tweak
  change DrawCoupled a₀ dL dR releaseL releaseR Eq f1 p1
    (query .signing _ >>= fun d => .done (truncate16 d))
    (query .signing _ >>= fun d => .done (truncate16 d)) s1L s1R p1L p1R
  have hq : DrawCoupled a₀ dL dR releaseL releaseR Eq f1 p1
      (query .signing (paddedSeed seed ++ statelessAddressBytes sel.bottom.position
        (.forsRoots sel.bottom.keypair.toUInt32) ++ rsL.flatMap Subtype.val))
      (query .signing (paddedSeed seed ++ statelessAddressBytes sel.bottom.position
        (.forsRoots sel.bottom.keypair.toUInt32) ++ rsR.flatMap Subtype.val))
      s1L s1R p1L p1R := by
    apply coupled_priv_eq_of_safe safe inv1 _ _ (Or.inl (noAnchorForsRoots rsL))
    exact Or.inr ⟨[], [], Or.inr (Or.inr (Or.inr
      ⟨paddedSeed seed ++ statelessAddressBytes sel.bottom.position
        (.forsRoots sel.bottom.keypair.toUInt32), rsL, rsR, hrs,
        by simp [List.append_assoc], by simp [List.append_assoc]⟩))⟩
  apply hq.bind
  intro vL vR f2 p2 s2L s2R p2L p2R hv inv2
  subst hv
  exact DrawCoupled.done rfl inv2

private theorem slLeaf_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (seed sk : Node) (pos : Position) (idx : Nat)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR) :
    DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
      (Oracle.slLeaf (query .signing) seed sk pos idx)
      (Oracle.slLeaf (query .signing) seed sk pos idx) sL sR pastL pastR := by
  unfold Oracle.slLeaf
  have hchain : ∀ c f' p' uL uR qL qR,
      DrawSignInv a₀ dL dR f' p' uL uR qL qR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f' p'
        (Oracle.slSecret (query .signing) seed sk ⟨pos, idx⟩ c >>= fun v =>
          WotsC.walk (Oracle.slStep (query .signing) seed ⟨pos, idx⟩ c) 0 v 15)
        (Oracle.slSecret (query .signing) seed sk ⟨pos, idx⟩ c >>= fun v =>
          WotsC.walk (Oracle.slStep (query .signing) seed ⟨pos, idx⟩ c) 0 v 15) uL uR qL qR := by
    intro c f' p' uL uR qL qR inv'
    apply (coupled_node_of_safe safe inv' _ _ (Or.inl rfl)).bind
    intro vL vR f1 p1 s1L s1R p1L p1R hv inv1
    exact DrawCoupled.walk
      (fun j wL wR f2 p2 s2L s2R p2L p2R hw inv2 =>
        slStep_coupled safe seed ⟨pos, idx⟩ c j wL wR hw inv2)
      15 0 vL vR f1 p1 s1L s1R p1L p1R hv inv1
  apply (mapM_nodeRel_coupled hchain (List.range 35) f p sL sR pastL pastR inv).bind
  intro tsL tsR f1 p1 s1L s1R p1L p1R hts inv1
  unfold Oracle.tweak
  apply coupled_node_of_safe safe inv1
  exact Or.inr ⟨[], [], Or.inr (Or.inr (Or.inr
    ⟨paddedSeed seed ++ statelessAddressBytes pos (.wotsPk idx.toUInt32), tsL, tsR, hts,
      by simp [List.append_assoc], by simp [List.append_assoc]⟩))⟩

private theorem slParent_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (seed : Node) (pos : Position) (h j : Nat) (lL lR rL rR : Node)
    (hl : NodeRel dL dR lL lR) (hr : NodeRel dL dR rL rR)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR) :
    DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
      (Oracle.slParent (query .signing) seed pos h j lL rL)
      (Oracle.slParent (query .signing) seed pos h j lR rR) sL sR pastL pastR := by
  unfold Oracle.slParent Oracle.tweak
  exact coupled_node_of_safe safe inv _ _ (by
    simpa [List.append_assoc] using parent_rel_helper
      (paddedSeed seed ++ statelessAddressBytes pos (.xmss h.toUInt32 j.toUInt32)) lL lR rL rR hl hr)

private theorem climb_eq_last
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (seed : Node) (pos : Position)
    (noAnchorTop : ∀ (h j : Nat) (l r : Node),
      h = Params.xmssHeight →
      paddedSeed seed ++ statelessAddressBytes pos (.xmss h.toUInt32 j.toUInt32) ++ (l.val ++ r.val) ≠ a₀) :
    ∀ (xsL xsR : List Node) (h i : Nat) (vL vR : Node)
      (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      h + xsL.length = Params.xmssHeight →
      xsL ≠ [] →
      NodeRel dL dR vL vR → ListNodeRel dL dR xsL xsR →
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR Eq f p
        (Oracle.climb (Oracle.slParent (query .signing) seed pos) h i vL xsL)
        (Oracle.climb (Oracle.slParent (query .signing) seed pos) h i vR xsR) sL sR pastL pastR
  | [], _, _, _, _, _, _, _, _, _, _, _, _, hne, _, _, _ => False.elim (hne rfl)
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, hrel, _ => False.elim hrel
  | [xL], [xR], h, i, vL, vR, f, p, sL, sR, pastL, pastR, hht, _, hv, ⟨hx, _⟩, inv => by
      simp only [Oracle.climb]
      have htop : h + 1 = Params.xmssHeight := by simpa using hht
      split
      · unfold Oracle.slParent Oracle.tweak
        change DrawCoupled a₀ dL dR releaseL releaseR Eq f p
          ((query .signing _ >>= fun d => .done (truncate16 d)) >>= fun n => .done n)
          ((query .signing _ >>= fun d => .done (truncate16 d)) >>= fun n => .done n) sL sR pastL pastR
        have hq : DrawCoupled a₀ dL dR releaseL releaseR Eq f p
            (query .signing (paddedSeed seed ++ statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (vL.val ++ xL.val)))
            (query .signing (paddedSeed seed ++ statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (vR.val ++ xR.val)))
            sL sR pastL pastR := by
          apply coupled_priv_eq_of_safe safe inv _ _ (Or.inl (noAnchorTop (h + 1) (i / 2) vL xL htop))
          simpa [List.append_assoc] using parent_rel_helper
            (paddedSeed seed ++ statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32))
            vL vR xL xR hv hx
        have hnode : DrawCoupled a₀ dL dR releaseL releaseR Eq f p
            (query .signing (paddedSeed seed ++ statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (vL.val ++ xL.val)) >>= fun d => .done (truncate16 d))
            (query .signing (paddedSeed seed ++ statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (vR.val ++ xR.val)) >>= fun d => .done (truncate16 d))
            sL sR pastL pastR := by
          apply hq.bind
          intro dL' dR' f1 p1 s1L s1R p1L p1R hd inv1
          subst hd; exact DrawCoupled.done rfl inv1
        apply hnode.bind
        intro nL nR f2 p2 s2L s2R p2L p2R hn inv2
        subst hn; exact DrawCoupled.done rfl inv2
      · unfold Oracle.slParent Oracle.tweak
        change DrawCoupled a₀ dL dR releaseL releaseR Eq f p
          ((query .signing _ >>= fun d => .done (truncate16 d)) >>= fun n => .done n)
          ((query .signing _ >>= fun d => .done (truncate16 d)) >>= fun n => .done n) sL sR pastL pastR
        have hq : DrawCoupled a₀ dL dR releaseL releaseR Eq f p
            (query .signing (paddedSeed seed ++ statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (xL.val ++ vL.val)))
            (query .signing (paddedSeed seed ++ statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (xR.val ++ vR.val)))
            sL sR pastL pastR := by
          apply coupled_priv_eq_of_safe safe inv _ _ (Or.inl (noAnchorTop (h + 1) (i / 2) xL vL htop))
          simpa [List.append_assoc] using parent_rel_helper
            (paddedSeed seed ++ statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32))
            xL xR vL vR hx hv
        have hnode : DrawCoupled a₀ dL dR releaseL releaseR Eq f p
            (query .signing (paddedSeed seed ++ statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (xL.val ++ vL.val)) >>= fun d => .done (truncate16 d))
            (query .signing (paddedSeed seed ++ statelessAddressBytes pos (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (xR.val ++ vR.val)) >>= fun d => .done (truncate16 d))
            sL sR pastL pastR := by
          apply hq.bind
          intro dL' dR' f1 p1 s1L s1R p1L p1R hd inv1
          subst hd; exact DrawCoupled.done rfl inv1
        apply hnode.bind
        intro nL nR f2 p2 s2L s2R p2L p2R hn inv2
        subst hn; exact DrawCoupled.done rfl inv2
  | xL :: yL :: xsL, xR :: yR :: xsR, h, i, vL, vR, f, p, sL, sR, pastL, pastR, hht, _, hv, ⟨hx, hxs⟩, inv => by
      simp only [Oracle.climb]
      have hht' : h + 1 + (yL :: xsL).length = Params.xmssHeight := by simp at hht ⊢; omega
      split
      · apply (slParent_coupled safe seed pos (h + 1) (i / 2) vL vR xL xR hv hx inv).bind
        intro nL nR f1 p1 s1L s1R p1L p1R hn inv1
        exact climb_eq_last safe seed pos noAnchorTop (yL :: xsL) (yR :: xsR) (h + 1) (i / 2) nL nR
          f1 p1 s1L s1R p1L p1R hht' (List.cons_ne_nil _ _) hn hxs inv1
      · apply (slParent_coupled safe seed pos (h + 1) (i / 2) xL xR vL vR hx hv inv).bind
        intro nL nR f1 p1 s1L s1R p1L p1R hn inv1
        exact climb_eq_last safe seed pos noAnchorTop (yL :: xsL) (yR :: xsR) (h + 1) (i / 2) nL nR
          f1 p1 s1L s1R p1L p1R hht' (List.cons_ne_nil _ _) hn hxs inv1
  | [_], _ :: _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, h⟩, _ => False.elim h
  | _ :: _ :: _, [_], _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, h⟩, _ => False.elim h

private theorem xmss_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (seed : Node) (site : Stateless.Site) (msg : Node) (sigL sigR : List Node)
    (hlen : (sigL.drop 35).length = Params.xmssHeight)
    (hsig : ListNodeRel dL dR sigL sigR)
    (noAnchorTop : ∀ (h j : Nat) (l r : Node),
      h = Params.xmssHeight →
      paddedSeed seed ++ statelessAddressBytes site.position (.xmss h.toUInt32 j.toUInt32) ++ (l.val ++ r.val) ≠ a₀)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR) :
    DrawCoupled a₀ dL dR releaseL releaseR Eq f p
      (Oracle.xmss (query .signing) seed site msg sigL)
      (Oracle.xmss (query .signing) seed site msg sigR) sL sR pastL pastR := by
  unfold Oracle.xmss
  apply (DrawCoupled.endpoints
    (fun c j vL vR f' p' uL uR qL qR hv inv' =>
      slStep_coupled safe seed site c j vL vR hv inv')
    (twDigits msg) (sigL.take 35) (sigR.take 35) 0 f p sL sR pastL pastR (hsig.take 35) inv).bind
  intro tsL tsR f1 p1 s1L s1R p1L p1R hts inv1
  have hleaf : DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f1 p1
      (Oracle.tweak (query .signing) seed site.position (.wotsPk site.keypair.toUInt32) (tsL.flatMap Subtype.val))
      (Oracle.tweak (query .signing) seed site.position (.wotsPk site.keypair.toUInt32) (tsR.flatMap Subtype.val))
      s1L s1R p1L p1R := by
    unfold Oracle.tweak
    apply coupled_node_of_safe safe inv1
    exact Or.inr ⟨[], [], Or.inr (Or.inr (Or.inr
      ⟨paddedSeed seed ++ statelessAddressBytes site.position (.wotsPk site.keypair.toUInt32),
        tsL, tsR, hts, by simp [List.append_assoc], by simp [List.append_assoc]⟩))⟩
  apply hleaf.bind
  intro lL lR f2 p2 s2L s2R p2L p2R hl inv2
  have hne : sigL.drop 35 ≠ [] := by
    intro h
    rw [h] at hlen
    simp [Params.xmssHeight] at hlen
  exact climb_eq_last safe seed site.position noAnchorTop
    (sigL.drop 35) (sigR.drop 35) 0 site.keypair lL lR f2 p2 s2L s2R p2L p2R
    (by omega) hne hl (hsig.drop 35) inv2

private theorem signLayers_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (seed sk : Node)
    (noAnchorLayerRoot : ∀ (pos : Position) (h j : Nat) (l r : Node),
      h = Params.xmssHeight →
      paddedSeed seed ++ statelessAddressBytes pos (.xmss h.toUInt32 j.toUInt32) ++ (l.val ++ r.val) ≠ a₀) :
    ∀ (sites : List Stateless.Site) (msg : Node) f p sL sR pastL pastR,
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (ListNodeRel dL dR) f p
        (Oracle.signLayers (query .signing) seed sk msg sites)
        (Oracle.signLayers (query .signing) seed sk msg sites) sL sR pastL pastR
  | [], _, _, _, _, _, _, _, inv => DrawCoupled.done trivial inv
  | s :: ss, msg, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.signLayers]
      -- chains
      have hsec : ∀ c f' p' uL uR qL qR,
          DrawSignInv a₀ dL dR f' p' uL uR qL qR →
          DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f' p'
            (Oracle.slSecret (query .signing) seed sk s c)
            (Oracle.slSecret (query .signing) seed sk s c) uL uR qL qR :=
        fun c f' p' uL uR qL qR inv' => coupled_node_of_safe safe inv' _ _ (Or.inl rfl)
      have hchains : DrawCoupled a₀ dL dR releaseL releaseR
          (fun vsL vsR => ListNodeRel dL dR vsL vsR ∧ vsL.length = 35) f p
          (Oracle.chains (Oracle.slSecret (query .signing) seed sk s)
            (Oracle.slStep (query .signing) seed s) 0 (twDigits msg))
          (Oracle.chains (Oracle.slSecret (query .signing) seed sk s)
            (Oracle.slStep (query .signing) seed s) 0 (twDigits msg)) sL sR pastL pastR := by
        have hlen : (twDigits msg).length = 35 := twDigits_length msg
        have hgo : ∀ (ds : List Nat) (c : Nat) f' p' uL uR qL qR,
            DrawSignInv a₀ dL dR f' p' uL uR qL qR →
            DrawCoupled a₀ dL dR releaseL releaseR
              (fun vsL vsR => ListNodeRel dL dR vsL vsR ∧ vsL.length = ds.length) f' p'
              (Oracle.chains (Oracle.slSecret (query .signing) seed sk s)
                (Oracle.slStep (query .signing) seed s) c ds)
              (Oracle.chains (Oracle.slSecret (query .signing) seed sk s)
                (Oracle.slStep (query .signing) seed s) c ds) uL uR qL qR := by
          intro ds
          induction ds with
          | nil => intro c f' p' uL uR qL qR inv'; exact DrawCoupled.done ⟨trivial, rfl⟩ inv'
          | cons d ds ih =>
            intro c f' p' uL uR qL qR inv'
            simp only [Oracle.chains]
            apply (hsec c f' p' uL uR qL qR inv').bind
            intro v0L v0R f1 p1 s1L s1R p1L p1R hv0 inv1
            apply (DrawCoupled.walk
              (fun j uL uR f2 p2 s2L s2R p2L p2R hu inv2 =>
                slStep_coupled safe seed s c j uL uR hu inv2)
              d 0 v0L v0R f1 p1 s1L s1R p1L p1R hv0 inv1).bind
            intro vL vR f2 p2 s2L s2R p2L p2R hv inv2
            apply (ih (c + 1) f2 p2 s2L s2R p2L p2R inv2).bind
            intro vsL vsR f3 p3 s3L s3R p3L p3R ⟨hvs, hvl⟩ inv3
            exact DrawCoupled.done ⟨⟨hv, hvs⟩, by simp [hvl]⟩ inv3
        exact (hgo (twDigits msg) 0 f p sL sR pastL pastR inv).mono
          (fun _ _ ⟨h1, h2⟩ => ⟨h1, h2.trans hlen⟩)
      apply hchains.bind
      intro vsL vsR f1 p1 s1L s1R p1L p1R ⟨hvs, hvsLen⟩ inv1
      -- path with length = Params.xmssHeight
      have hpath : DrawCoupled a₀ dL dR releaseL releaseR
          (fun aL aR => ListNodeRel dL dR aL aR ∧ aL.length = Params.xmssHeight) f1 p1
          (Oracle.path (Oracle.slLeaf (query .signing) seed sk s.position)
            (Oracle.slParent (query .signing) seed s.position) 0 s.keypair Params.xmssHeight)
          (Oracle.path (Oracle.slLeaf (query .signing) seed sk s.position)
            (Oracle.slParent (query .signing) seed s.position) 0 s.keypair Params.xmssHeight)
          s1L s1R p1L p1R := by
        have hgo : ∀ (n lvl idx : Nat) f' p' uL uR qL qR,
            DrawSignInv a₀ dL dR f' p' uL uR qL qR →
            DrawCoupled a₀ dL dR releaseL releaseR
              (fun aL aR => ListNodeRel dL dR aL aR ∧ aL.length = n) f' p'
              (Oracle.path (Oracle.slLeaf (query .signing) seed sk s.position)
                (Oracle.slParent (query .signing) seed s.position) lvl idx n)
              (Oracle.path (Oracle.slLeaf (query .signing) seed sk s.position)
                (Oracle.slParent (query .signing) seed s.position) lvl idx n) uL uR qL qR := by
          intro n
          induction n with
          | zero => intro lvl idx f' p' uL uR qL qR inv'; exact DrawCoupled.done ⟨trivial, rfl⟩ inv'
          | succ n ih =>
            intro lvl idx f' p' uL uR qL qR inv'
            simp only [Oracle.path]
            apply (DrawCoupled.tree
              (fun i f2 p2 s2L s2R p2L p2R inv2 => slLeaf_coupled safe seed sk s.position i inv2)
              (fun h j lL lR rL rR f2 p2 s2L s2R p2L p2R hl hr inv2 =>
                slParent_coupled safe seed s.position h j lL lR rL rR hl hr inv2)
              lvl (if idx % 2 = 0 then idx + 1 else idx - 1) f' p' uL uR qL qR inv').bind
            intro vL vR f2 p2 s2L s2R p2L p2R hv inv2
            apply (ih (lvl + 1) (idx / 2) f2 p2 s2L s2R p2L p2R inv2).bind
            intro aL aR f3 p3 s3L s3R p3L p3R ⟨ha, hal⟩ inv3
            exact DrawCoupled.done ⟨⟨hv, ha⟩, by simp [hal]⟩ inv3
        exact hgo Params.xmssHeight 0 s.keypair f1 p1 s1L s1R p1L p1R inv1
      apply hpath.bind
      intro authL authR f2 p2 s2L s2R p2L p2R ⟨hauth, hauthLen⟩ inv2
      have hdrop : ((vsL ++ authL).drop 35).length = Params.xmssHeight := by
        simp [hvsLen, hauthLen]
      apply (xmss_coupled safe seed s msg (vsL ++ authL) (vsR ++ authR)
        hdrop (hvs.append hauth) (noAnchorLayerRoot s.position) inv2).bind
      intro rootL rootR f3 p3 s3L s3R p3L p3R hroot inv3
      subst hroot
      apply (signLayers_coupled safe seed sk noAnchorLayerRoot ss rootL f3 p3 s3L s3R p3L p3R inv3).bind
      intro restL restR f4 p4 s4L s4R p4L p4R hrest inv4
      exact DrawCoupled.done ((hvs.append hauth).append hrest) inv4

/-- Stateless signing coupling: under `DrawSignerSafe` and non-anchor
    selection/root conditions, `Oracle.slSign` returns either identical wire
    bytes or signatures that both publish the patched anchor node. -/
theorem slSign_draw_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (kL kR : StatefulSecretKey)
    (hsk : kL.skSeed = kR.skSeed) (hprf : kL.skPrf = kR.skPrf)
    (hpk : kL.publicKey = kR.publicKey)
    (framed : Bytes) (rand : Option Node)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR)
    (noAnchorSelect : ∀ (r : Node) (inner : Digest),
      r.val ++ kR.publicKey.seed.val ++ inner.val ++ [0, 0, 0, 0] ≠ a₀)
    (noAnchorForsRoots : ∀ (sel : Stateless.Selection) (roots : List Node),
      paddedSeed kR.publicKey.seed ++ statelessAddressBytes sel.bottom.position
        (.forsRoots sel.bottom.keypair.toUInt32) ++ roots.flatMap Subtype.val ≠ a₀)
    (noAnchorLayerRoot : ∀ (pos : Position) (h j : Nat) (l r : Node),
      h = Params.xmssHeight →
      paddedSeed kR.publicKey.seed ++ statelessAddressBytes pos (.xmss h.toUInt32 j.toUInt32) ++
        (l.val ++ r.val) ≠ a₀) :
    DrawCoupled a₀ dL dR releaseL releaseR (SigRel dL dR) f p
      (Except.ok <$> Oracle.slSign (query .signing) kL framed rand)
      (Except.ok <$> Oracle.slSign (query .signing) kR framed rand) sL sR pastL pastR := by
  change DrawCoupled a₀ dL dR releaseL releaseR (SigRel dL dR) f p
    (Oracle.slSign (query .signing) kL framed rand >>= fun b => .done (.ok b))
    (Oracle.slSign (query .signing) kR framed rand >>= fun b => .done (.ok b)) sL sR pastL pastR
  have hraw : DrawCoupled a₀ dL dR releaseL releaseR
      (fun bL bR => bL = bR ∨
        SigPublishesNode (truncate16 dL) bL ∧ SigPublishesNode (truncate16 dR) bR) f p
      (Oracle.slSign (query .signing) kL framed rand)
      (Oracle.slSign (query .signing) kR framed rand) sL sR pastL pastR := by
    unfold Oracle.slSign
    rw [hsk, hprf, hpk]
    apply (hmac_coupled safe (kR.skPrf.val ++ List.replicate 48 0)
      ((rand.getD kR.publicKey.seed).val ++ framed) inv).bind
    intro rL rR f1 p1 s1L s1R p1L p1R hr inv1
    apply (selection_coupled safe kR.publicKey rL rR framed hr noAnchorSelect inv1).bind
    intro selL selR f2 p2 s2L s2R p2L p2R hsel inv2
    subst hsel
    apply (mapM_listNodeRel_coupled
      (fun idx f' p' uL uR qL qR inv' =>
        forsOpen_coupled safe kR.publicKey.seed kR.skSeed selL.bottom idx inv')
      selL.indices f2 p2 s2L s2R p2L p2R inv2).bind
    intro fsL fsR f3 p3 s3L s3R p3L p3R hfs inv3
    apply (recoverForest_coupled safe kR.publicKey.seed selL fsL.flatten fsR.flatten
      hfs (noAnchorForsRoots selL) inv3).bind
    intro rootL rootR f4 p4 s4L s4R p4L p4R hroot inv4
    subst hroot
    apply (signLayers_coupled safe kR.publicKey.seed kR.skSeed noAnchorLayerRoot
      selL.sites rootL f4 p4 s4L s4R p4L p4R inv4).bind
    intro htL htR f5 p5 s5L s5R p5L p5R hht inv5
    refine DrawCoupled.done ?_ inv5
    rcases hr with rfl | ⟨rfl, rfl⟩
    · rcases hfs.eq_or_anchor with hfsEq | ⟨hfL, hfR⟩
      · rcases hht.eq_or_anchor with rfl | ⟨hhL, hhR⟩
        · exact Or.inl (by simp [hfsEq])
        · right
          refine ⟨?_, ?_⟩
          · simpa [List.cons_append, List.append_assoc] using sigPublishes_of_mem_flatMap
              (pre := 255 :: (rL.val ++ fsL.flatten.flatMap Subtype.val)) (suf := []) hhL
          · simpa [List.cons_append, List.append_assoc] using sigPublishes_of_mem_flatMap
              (pre := 255 :: (rL.val ++ fsR.flatten.flatMap Subtype.val)) (suf := []) hhR
      · right
        refine ⟨?_, ?_⟩
        · simpa [List.cons_append, List.append_assoc] using sigPublishes_of_mem_flatMap
            (pre := 255 :: rL.val) (suf := htL.flatMap Subtype.val) hfL
        · simpa [List.cons_append, List.append_assoc] using sigPublishes_of_mem_flatMap
            (pre := 255 :: rL.val) (suf := htR.flatMap Subtype.val) hfR
    · right
      refine ⟨?_, ?_⟩
      · exact ⟨[255], fsL.flatten.flatMap Subtype.val ++ htL.flatMap Subtype.val, by simp⟩
      · exact ⟨[255], fsR.flatten.flatMap Subtype.val ++ htR.flatMap Subtype.val, by simp⟩
  apply hraw.bind
  intro bL bR f' p' uL uR qL qR hb inv'
  refine DrawCoupled.done ?_ inv'
  rcases hb with rfl | ⟨hL, hR⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨bL, bR, rfl, rfl, hL, hR⟩

/-- Full `Oracle.sign` coupling under `DrawSignerSafe` and the four non-anchor
    control-flow conditions. -/
theorem sign_draw_coupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    (safe : DrawSignerSafe a₀ dL dR)
    (kL kR : StatefulSecretKey)
    (hsk : kL.skSeed = kR.skSeed) (hprf : kL.skPrf = kR.skPrf)
    (hpk : kL.publicKey = kR.publicKey) (hlay : kL.layout = kR.layout)
    (msg ctx : Bytes) (counter : Option UInt64) (rand : Option Node)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR)
    (noAnchorGrind : ∀ (loc : Location) (j : UInt16) (m : Digest),
      grindInput kR.publicKey.seed loc.position m j ≠ a₀)
    (noAnchorSelect : ∀ (r : Node) (inner : Digest),
      r.val ++ kR.publicKey.seed.val ++ inner.val ++ [0, 0, 0, 0] ≠ a₀)
    (noAnchorForsRoots : ∀ (sel : Stateless.Selection) (roots : List Node),
      paddedSeed kR.publicKey.seed ++ statelessAddressBytes sel.bottom.position
        (.forsRoots sel.bottom.keypair.toUInt32) ++ roots.flatMap Subtype.val ≠ a₀)
    (noAnchorLayerRoot : ∀ (pos : Position) (h j : Nat) (l r : Node),
      h = Params.xmssHeight →
      paddedSeed kR.publicKey.seed ++ statelessAddressBytes pos (.xmss h.toUInt32 j.toUInt32) ++
        (l.val ++ r.val) ≠ a₀) :
    DrawCoupled a₀ dL dR releaseL releaseR (SigRel dL dR) f p
      (Oracle.sign (query .signing) msg ctx kL counter rand)
      (Oracle.sign (query .signing) msg ctx kR counter rand) sL sR pastL pastR := by
  unfold Oracle.sign
  rw [hlay, hpk]
  split
  · exact DrawCoupled.done (Or.inl rfl) inv
  · cases counter.bind (fun q => kR.layout.select q.toNat) with
    | some loc =>
      cases boundMessage ctx kR.publicKey.slRoot msg with
      | error e => exact DrawCoupled.done (Or.inl rfl) inv
      | ok framed =>
        exact sfSign_draw_coupled safe kL kR hsk hprf hpk hlay loc framed inv (noAnchorGrind loc)
    | none =>
      cases boundMessage ctx kR.publicKey.sfRoot msg with
      | error e => exact DrawCoupled.done (Or.inl rfl) inv
      | ok framed =>
        simpa [Functor.map] using slSign_draw_coupled safe kL kR hsk hprf hpk framed rand inv
          noAnchorSelect noAnchorForsRoots noAnchorLayerRoot

end Shrincs.Security.ROM.FirstHidden
