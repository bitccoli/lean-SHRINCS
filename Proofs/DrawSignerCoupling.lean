import Proofs.DrawInteractCoupling

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- A 16-byte node appears as a contiguous 16-byte slice of a wire signature
    (randomizer, WOTS chains, authentication path, or FORS/hypertree nodes). -/
def SigPublishesNode (v : Node) (sig : Bytes) : Prop :=
  ∃ pre suf : Bytes, sig = pre ++ v.val ++ suf

/-- Two signing responses are either identical, or both succeed and publish
    the respective patched anchor nodes `(truncate16 dL, truncate16 dR)`. -/
def SigRel (dL dR : Digest) (resL resR : Except Error Bytes) : Prop :=
  resL = resR ∨
  ∃ sigL sigR, resL = .ok sigL ∧ resR = .ok sigR ∧
    SigPublishesNode (truncate16 dL) sigL ∧ SigPublishesNode (truncate16 dR) sigR

/-- Pointwise `NodeRel` on two equal-length node lists. -/
def ListNodeRel (dL dR : Digest) : List Node → List Node → Prop
  | [], [] => True
  | x :: xs, y :: ys => NodeRel dL dR x y ∧ ListNodeRel dL dR xs ys
  | _, _ => False

theorem ListNodeRel.refl (dL dR : Digest) : ∀ xs, ListNodeRel dL dR xs xs
  | [] => trivial
  | _ :: rest => ⟨Or.inl rfl, ListNodeRel.refl dL dR rest⟩

theorem ListNodeRel.length_eq {dL dR : Digest} :
    ∀ {xs ys}, ListNodeRel dL dR xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [ListNodeRel.length_eq h]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem ListNodeRel.append {dL dR : Digest} :
    ∀ {xs₁ ys₁ xs₂ ys₂},
      ListNodeRel dL dR xs₁ ys₁ → ListNodeRel dL dR xs₂ ys₂ →
      ListNodeRel dL dR (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | [], [], _, _, _, h2 => h2
  | _ :: _, _ :: _, _, _, ⟨h1, hr⟩, h2 => ⟨h1, ListNodeRel.append hr h2⟩
  | [], _ :: _, _, _, h1, _ => False.elim h1
  | _ :: _, [], _, _, h1, _ => False.elim h1

theorem ListNodeRel.take {dL dR : Digest} :
    ∀ (n : Nat) {xs ys}, ListNodeRel dL dR xs ys →
      ListNodeRel dL dR (xs.take n) (ys.take n)
  | 0, _, _, _ => trivial
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, ⟨h1, hr⟩ => ⟨h1, ListNodeRel.take n hr⟩
  | _ + 1, [], _ :: _, h => False.elim h
  | _ + 1, _ :: _, [], h => False.elim h

theorem ListNodeRel.drop {dL dR : Digest} :
    ∀ (n : Nat) {xs ys}, ListNodeRel dL dR xs ys →
      ListNodeRel dL dR (xs.drop n) (ys.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, ⟨_, hr⟩ => ListNodeRel.drop n hr
  | _ + 1, [], _ :: _, h => False.elim h
  | _ + 1, _ :: _, [], h => False.elim h

/-- Either two `ListNodeRel`-related lists are identical, or some element is
    the anchor pair `(truncate16 dL, truncate16 dR)`. -/
theorem ListNodeRel.eq_or_anchor {dL dR : Digest} :
    ∀ {xs ys}, ListNodeRel dL dR xs ys →
      xs = ys ∨ (truncate16 dL ∈ xs ∧ truncate16 dR ∈ ys)
  | [], [], _ => Or.inl rfl
  | x :: xs, y :: ys, ⟨hxy, hrest⟩ => by
      rcases hxy with rfl | ⟨rfl, rfl⟩
      · rcases ListNodeRel.eq_or_anchor hrest with rfl | ⟨hL, hR⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨List.mem_cons_of_mem _ hL, List.mem_cons_of_mem _ hR⟩
      · exact Or.inr ⟨List.mem_cons_self, List.mem_cons_self⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

/-- Single-step admissibility condition for a paired private query `(aL, aR)`
    under `DrawSignInv`. -/
def DrawQueryStep (a₀ : Bytes) (forbidden : List Bytes) (pairs : List (Bytes × Bytes))
    (sL sR : Table) (aL aR : Bytes) : Prop :=
  (aL = aR ∧ aL ∉ forbidden) ∨
  (aL = a₀ ∧ aR = a₀) ∨
  (aL, aR) ∈ pairs ∨
  (sL.answers.lookup aL = none ∧ sR.answers.lookup aR = none)

/-- Unified private-query step under `DrawSignInv`: returns `DigestRel dL dR`
    (with `Eq` in every branch except re-querying `a₀`). -/
theorem DrawSignInv.coupled_priv_step
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (hstep : DrawQueryStep a₀ forbidden pairs sL sR aL aR) :
    DrawCoupled a₀ dL dR releaseL releaseR (DigestRel dL dR) forbidden pairs
      (query role aL) (query role aR) sL sR pastL pastR := by
  rcases hstep with ⟨rfl, haway⟩ | ⟨rfl, rfl⟩ | hmem | hmiss
  · exact (inv.coupled_priv_common releaseL releaseR role priv aL haway).mono
      (fun _ _ h => Or.inl h)
  · exact inv.coupled_priv_anchor releaseL releaseR role priv
  · exact (inv.coupled_priv_paired releaseL releaseR role priv aL aR (Or.inl hmem)).mono
      (fun _ _ h => Or.inl h)
  · exact (inv.coupled_priv_paired releaseL releaseR role priv aL aR (Or.inr hmiss)).mono
      (fun _ _ h => Or.inl h)

/-- Truncated-node variant of `coupled_priv_step` for `truncate16 <$> query role _`. -/
theorem DrawSignInv.coupled_priv_node_step
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (hstep : DrawQueryStep a₀ forbidden pairs sL sR aL aR) :
    DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) forbidden pairs
      (truncate16 <$> query role aL) (truncate16 <$> query role aR) sL sR pastL pastR := by
  have h1 := inv.coupled_priv_step releaseL releaseR role priv aL aR hstep
  change DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) forbidden pairs
    (query role aL >>= fun d => .done (truncate16 d))
    (query role aR >>= fun d => .done (truncate16 d)) sL sR pastL pastR
  apply h1.bind
  intro vL vR f' p' uL uR npL npR hrel inv'
  refine DrawCoupled.done ?_ inv'
  rcases hrel with rfl | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, rfl⟩

/-- Non-anchor private query step returning `Eq` (used when `aL ≠ a₀ ∨ aR ≠ a₀`,
    e.g. consumer calls whose inputs depend on `dL` vs `dR`). -/
theorem DrawSignInv.coupled_priv_eq_step
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (hstep : (aL = aR ∧ aL ∉ forbidden) ∨
      (aL, aR) ∈ pairs ∨
      (sL.answers.lookup aL = none ∧ sR.answers.lookup aR = none)) :
    DrawCoupled a₀ dL dR releaseL releaseR Eq forbidden pairs
      (query role aL) (query role aR) sL sR pastL pastR := by
  rcases hstep with ⟨rfl, haway⟩ | hmem | hmiss
  · exact inv.coupled_priv_common releaseL releaseR role priv aL haway
  · exact inv.coupled_priv_paired releaseL releaseR role priv aL aR (Or.inl hmem)
  · exact inv.coupled_priv_paired releaseL releaseR role priv aL aR (Or.inr hmiss)

/-- Walk coupling: walking any `NodeRel`-related starting node through a
    `NodeRel`-preserving step function preserves `NodeRel`. -/
theorem DrawCoupled.walk
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {stepL stepR : Nat → Node → Query Node}
    (hstep : ∀ (j : Nat) (vL vR : Node) (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      NodeRel dL dR vL vR →
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
        (stepL j vL) (stepR j vR) sL sR pastL pastR) :
    ∀ (steps start : Nat) (vL vR : Node) (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      NodeRel dL dR vL vR →
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
        (WotsC.walk stepL start vL steps) (WotsC.walk stepR start vR steps) sL sR pastL pastR
  | 0, _, _, _, _, _, _, _, _, _, hrel, inv => DrawCoupled.done hrel inv
  | n + 1, start, vL, vR, f, p, sL, sR, pastL, pastR, hrel, inv => by
      simp only [WotsC.walk]
      apply (hstep start vL vR f p sL sR pastL pastR hrel inv).bind
      intro wL wR f' p' uL uR npL npR hw inv'
      exact DrawCoupled.walk hstep n (start + 1) wL wR f' p' uL uR npL npR hw inv'

/-- Chains coupling: `Oracle.chains` on equal digit lists preserves `ListNodeRel`. -/
theorem DrawCoupled.chains
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {secL secR : Nat → Query Node}
    {stepL stepR : Nat → Nat → Node → Query Node}
    (hsec : ∀ (c : Nat) (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
        (secL c) (secR c) sL sR pastL pastR)
    (hstep : ∀ (c j : Nat) (vL vR : Node) (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      NodeRel dL dR vL vR →
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
        (stepL c j vL) (stepR c j vR) sL sR pastL pastR) :
    ∀ (ds : List Nat) (c : Nat) (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (ListNodeRel dL dR) f p
        (Oracle.chains secL stepL c ds) (Oracle.chains secR stepR c ds) sL sR pastL pastR
  | [], _, _, _, _, _, _, _, inv => DrawCoupled.done trivial inv
  | d :: ds, c, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.chains]
      apply (hsec c f p sL sR pastL pastR inv).bind
      intro v0L v0R f1 p1 s1L s1R past1L past1R hv0 inv1
      apply (DrawCoupled.walk (hstep c) d 0 v0L v0R f1 p1 s1L s1R past1L past1R hv0 inv1).bind
      intro vL vR f2 p2 s2L s2R past2L past2R hv inv2
      apply (DrawCoupled.chains hsec hstep ds (c + 1) f2 p2 s2L s2R past2L past2R inv2).bind
      intro vsL vsR f3 p3 s3L s3R past3L past3R hvs inv3
      exact DrawCoupled.done ⟨hv, hvs⟩ inv3

/-- Endpoints coupling: `WotsC.endpoints` on `ListNodeRel`-related starting nodes
    preserves `ListNodeRel`. -/
theorem DrawCoupled.endpoints
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {stepL stepR : Nat → Nat → Node → Query Node}
    (hstep : ∀ (c j : Nat) (vL vR : Node) (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      NodeRel dL dR vL vR →
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
        (stepL c j vL) (stepR c j vR) sL sR pastL pastR) :
    ∀ (ds : List Nat) (vsL vsR : List Node) (c : Nat) (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      ListNodeRel dL dR vsL vsR →
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (ListNodeRel dL dR) f p
        (WotsC.endpoints stepL c ds vsL) (WotsC.endpoints stepR c ds vsR) sL sR pastL pastR
  | [], _, _, _, _, _, _, _, _, _, _, inv => DrawCoupled.done trivial inv
  | _ :: _, [], [], _, _, _, _, _, _, _, _, inv => DrawCoupled.done trivial inv
  | _ :: _, [], _ :: _, _, _, _, _, _, _, _, h, _ => False.elim h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, h, _ => False.elim h
  | d :: ds, vL :: vsL, vR :: vsR, c, f, p, sL, sR, pastL, pastR, ⟨hv, hvs⟩, inv => by
      simp only [WotsC.endpoints]
      apply (DrawCoupled.walk (hstep c) (WotsC.remaining d) d vL vR f p sL sR pastL pastR hv inv).bind
      intro tL tR f1 p1 s1L s1R past1L past1R ht inv1
      apply (DrawCoupled.endpoints hstep ds vsL vsR (c + 1) f1 p1 s1L s1R past1L past1R hvs inv1).bind
      intro tsL tsR f2 p2 s2L s2R past2L past2R hts inv2
      exact DrawCoupled.done ⟨ht, hts⟩ inv2

/-- Tree coupling: `Oracle.tree` preserves `NodeRel`. -/
theorem DrawCoupled.tree
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {leafL leafR : Nat → Query Node}
    {parL parR : Nat → Nat → Node → Node → Query Node}
    (hleaf : ∀ (i : Nat) (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
        (leafL i) (leafR i) sL sR pastL pastR)
    (hpar : ∀ (h i : Nat) (lL lR rL rR : Node) (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      NodeRel dL dR lL lR → NodeRel dL dR rL rR →
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
        (parL h i lL rL) (parR h i lR rR) sL sR pastL pastR) :
    ∀ (h i : Nat) (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
        (Oracle.tree leafL parL h i) (Oracle.tree leafR parR h i) sL sR pastL pastR
  | 0, i, f, p, sL, sR, pastL, pastR, inv => hleaf i f p sL sR pastL pastR inv
  | h + 1, i, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.tree]
      apply (DrawCoupled.tree hleaf hpar h (2 * i) f p sL sR pastL pastR inv).bind
      intro lL lR f1 p1 s1L s1R past1L past1R hl inv1
      apply (DrawCoupled.tree hleaf hpar h (2 * i + 1) f1 p1 s1L s1R past1L past1R inv1).bind
      intro rL rR f2 p2 s2L s2R past2L past2R hr inv2
      exact hpar (h + 1) i lL lR rL rR f2 p2 s2L s2R past2L past2R hl hr inv2

/-- Path coupling: `Oracle.path` preserves `ListNodeRel`. -/
theorem DrawCoupled.path
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {leafL leafR : Nat → Query Node}
    {parL parR : Nat → Nat → Node → Node → Query Node}
    (hleaf : ∀ (i : Nat) (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
        (leafL i) (leafR i) sL sR pastL pastR)
    (hpar : ∀ (h i : Nat) (lL lR rL rR : Node) (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      NodeRel dL dR lL lR → NodeRel dL dR rL rR →
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
        (parL h i lL rL) (parR h i lR rR) sL sR pastL pastR) :
    ∀ (n level i : Nat) (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (ListNodeRel dL dR) f p
        (Oracle.path leafL parL level i n) (Oracle.path leafR parR level i n) sL sR pastL pastR
  | 0, _, _, _, _, _, _, _, _, inv => DrawCoupled.done trivial inv
  | n + 1, level, i, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.path]
      apply (DrawCoupled.tree hleaf hpar level (if i % 2 = 0 then i + 1 else i - 1)
        f p sL sR pastL pastR inv).bind
      intro vL vR f1 p1 s1L s1R past1L past1R hv inv1
      apply (DrawCoupled.path hleaf hpar n (level + 1) (i / 2)
        f1 p1 s1L s1R past1L past1R inv1).bind
      intro vsL vsR f2 p2 s2L s2R past2L past2R hvs inv2
      exact DrawCoupled.done ⟨hv, hvs⟩ inv2

/-- Climb coupling: `Oracle.climb` on `NodeRel` and `ListNodeRel` preserves `NodeRel`. -/
theorem DrawCoupled.climb
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {parL parR : Nat → Nat → Node → Node → Query Node}
    (hpar : ∀ (h i : Nat) (lL lR rL rR : Node) (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      NodeRel dL dR lL lR → NodeRel dL dR rL rR →
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
        (parL h i lL rL) (parR h i lR rR) sL sR pastL pastR) :
    ∀ (xsL xsR : List Node) (h i : Nat) (vL vR : Node)
      (f : List Bytes) (p : List (Bytes × Bytes))
      (sL sR : Table) (pastL pastR : Trace),
      NodeRel dL dR vL vR → ListNodeRel dL dR xsL xsR →
      DrawSignInv a₀ dL dR f p sL sR pastL pastR →
      DrawCoupled a₀ dL dR releaseL releaseR (NodeRel dL dR) f p
        (Oracle.climb parL h i vL xsL) (Oracle.climb parR h i vR xsR) sL sR pastL pastR
  | [], [], _, _, _, _, _, _, _, _, _, _, hv, _, inv => DrawCoupled.done hv inv
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, h, _ => False.elim h
  | xL :: xsL, xR :: xsR, h, i, vL, vR, f, p, sL, sR, pastL, pastR, hv, ⟨hx, hxs⟩, inv => by
      simp only [Oracle.climb]
      split
      · apply (hpar (h + 1) (i / 2) vL vR xL xR f p sL sR pastL pastR hv hx inv).bind
        intro nL nR f1 p1 s1L s1R past1L past1R hn inv1
        exact DrawCoupled.climb hpar xsL xsR (h + 1) (i / 2) nL nR f1 p1 s1L s1R past1L past1R hn hxs inv1
      · apply (hpar (h + 1) (i / 2) xL xR vL vR f p sL sR pastL pastR hx hv inv).bind
        intro nL nR f1 p1 s1L s1R past1L past1R hn inv1
        exact DrawCoupled.climb hpar xsL xsR (h + 1) (i / 2) nL nR f1 p1 s1L s1R past1L past1R hn hxs inv1

/-- `DrawSignInv.interact_public_prefix_until_publish`: lifts `SigRel`-coupled
    signing through `interact` whenever no completed signature on either side
    before the stop publishes the patched anchor node. -/
theorem DrawSignInv.interact_public_prefix_until_publish
    {a₀ : Bytes} {dL dR : Digest}
    (kL kR : StatefulSecretKey)
    (samePk : kL.publicKey = kR.publicKey)
    (sameLayout : kL.layout = kR.layout)
    (b : Budget) (fuel : Nat) (t : Transcript) (prog : Program)
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (unreleased : ∀ (f' : List Bytes) (p' : List (Bytes × Bytes))
      (uL uR : Table) (pL pR : Trace),
      DrawSignInv a₀ dL dR f' p' uL uR pL pR →
      (∀ a ∈ f', releaseL pL a = false) ∧ (∀ a ∈ f', releaseR pR a = false))
    (signCoupled : ∀ (req : Request) (counter : Option UInt64)
      (f' : List Bytes) (p' : List (Bytes × Bytes))
      (uL uR : Table) (pL pR : Trace),
      DrawSignInv a₀ dL dR f' p' uL uR pL pR →
      DrawCoupled a₀ dL dR releaseL releaseR (SigRel dL dR) f' p'
        (Oracle.sign (query .signing) req.message req.context kL counter req.randomness)
        (Oracle.sign (query .signing) req.message req.context kR counter req.randomness)
        uL uR pL pR)
    (noPublish : ∀ (req : Request) (counter : Option UInt64)
      (uL : Table) (sigL : Bytes) (trL : Trace) (nextL : Table) (pL : Trace),
      (Oracle.sign (query .signing) req.message req.context kL counter req.randomness).sample uL =
        some (.ok sigL, trL, nextL) →
      jointStopped releaseL
        (Oracle.sign (query .signing) req.message req.context kL counter req.randomness) uL pL =
        .done (.ok sigL) (trL.reverse ++ pL) →
      ¬ SigPublishesNode (truncate16 dL) sigL) :
    jointPublicQueries releaseL (interact kL b fuel t prog) sL pastL <+:
      jointPublicQueries releaseR (interact kR b fuel t prog) sR pastR ∨
    jointPublicQueries releaseR (interact kR b fuel t prog) sR pastR <+:
      jointPublicQueries releaseL (interact kL b fuel t prog) sL pastL := by
  apply DrawSignInv.interact_public_prefix kL kR samePk sameLayout b fuel t prog
    inv releaseL releaseR unreleased
  intro req counter f' p' uL uR pL pR inv'
  rcases signCoupled req counter f' p' uL uR pL pR inv' with
      ⟨vL, vR, trL, trR, nextL, nextR, f'', p'', hsig, runL, runR, jL, jR, inv''⟩ |
      stopL | stopR | exh
  · rcases hsig with rfl | ⟨sigL, sigR, rfl, rfl, hpubL, _⟩
    · exact Or.inl ⟨vL, vL, trL, trR, nextL, nextR, f'', p'', rfl, runL, runR, jL, jR, inv''⟩
    · exact False.elim (noPublish req counter uL sigL trL nextL pL runL jL hpubL)
  · exact Or.inr (Or.inl stopL)
  · exact Or.inr (Or.inr (Or.inl stopR))
  · exact Or.inr (Or.inr (Or.inr exh))

end Shrincs.Security.ROM.FirstHidden
