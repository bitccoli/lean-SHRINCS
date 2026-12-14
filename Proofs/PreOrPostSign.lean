import Proofs.PreOrPostCoupling

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Stateless

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-! ### 1. Phase-indexed `PreOrPostInv` and monotone relations -/

/-- Phase-indexed single-draw invariant: `false` = `PreDrawInv`, `true` = `PostDrawInv` with `¬ BadAnchor a₀`. -/
def PhaseInv (BadAnchor : Bytes → Prop) (targetLen : Nat)
    (rest : List Digest) (dL dR : Digest) (isPost : Bool)
    (f : List Bytes) (p : List (Bytes × Bytes))
    (sL sR : Table) (pastL pastR : Trace) : Prop :=
  if isPost then ∃ a₀, ¬ BadAnchor a₀ ∧ PostDrawInv rest a₀ dL dR f p sL sR pastL pastR
  else PreDrawInv targetLen rest dL dR sL sR pastL pastR

theorem PhaseInv.to_preOrPost {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {isPost : Bool}
    {f : List Bytes} {p : List (Bytes × Bytes)} {sL sR : Table} {pastL pastR : Trace}
    (h : PhaseInv BadAnchor targetLen rest dL dR isPost f p sL sR pastL pastR) :
    PreOrPostInv BadAnchor targetLen rest dL dR f p sL sR pastL pastR := by
  cases isPost
  · exact Or.inl h
  · exact Or.inr h

def DigestRelAt (rest : List Digest) (dL dR : Digest) (isPost : Bool) (xL xR : Digest) : Prop :=
  (xL = xR ∧ xL ∈ rest) ∨ (isPost = true ∧ xL = dL ∧ xR = dR)

def NodeRelAt (rest : List Digest) (dL dR : Digest) (isPost : Bool) (vL vR : Node) : Prop :=
  (vL = vR ∧ vL ∈ rest.map truncate16) ∨ (isPost = true ∧ vL = truncate16 dL ∧ vR = truncate16 dR)

def ListNodeRelAt (rest : List Digest) (dL dR : Digest) (isPost : Bool) : List Node → List Node → Prop
  | [], [] => True
  | x :: xs, y :: ys => NodeRelAt rest dL dR isPost x y ∧ ListNodeRelAt rest dL dR isPost xs ys
  | _, _ => False

theorem DigestRelAt.mono {rest : List Digest} {dL dR xL xR : Digest} {b₁ b₂ : Bool}
    (hle : b₁ = true → b₂ = true) (h : DigestRelAt rest dL dR b₁ xL xR) :
    DigestRelAt rest dL dR b₂ xL xR := by
  rcases h with h1 | ⟨hb, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hle hb, h2, h3⟩

theorem NodeRelAt.mono {rest : List Digest} {dL dR : Digest} {vL vR : Node} {b₁ b₂ : Bool}
    (hle : b₁ = true → b₂ = true) (h : NodeRelAt rest dL dR b₁ vL vR) :
    NodeRelAt rest dL dR b₂ vL vR := by
  rcases h with h1 | ⟨hb, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hle hb, h2, h3⟩

theorem ListNodeRelAt.mono {rest : List Digest} {dL dR : Digest} {b₁ b₂ : Bool}
    (hle : b₁ = true → b₂ = true) :
    ∀ {xs ys}, ListNodeRelAt rest dL dR b₁ xs ys → ListNodeRelAt rest dL dR b₂ xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hr⟩ => ⟨h.mono hle, hr.mono hle⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem DigestRelAt.to_strict {rest : List Digest} {dL dR xL xR : Digest} {b : Bool}
    (h : DigestRelAt rest dL dR b xL xR) : StrictDigestRel rest dL dR xL xR := by
  rcases h with h1 | ⟨_, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h2, h3⟩

theorem NodeRelAt.to_strict {rest : List Digest} {dL dR : Digest} {vL vR : Node} {b : Bool}
    (h : NodeRelAt rest dL dR b vL vR) : StrictNodeRel rest dL dR vL vR := by
  rcases h with h1 | ⟨_, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h2, h3⟩

theorem ListNodeRelAt.to_strict {rest : List Digest} {dL dR : Digest} {b : Bool} :
    ∀ {xs ys}, ListNodeRelAt rest dL dR b xs ys → ListStrictNodeRel rest dL dR xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hr⟩ => ⟨h.to_strict, hr.to_strict⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem ListNodeRelAt.append {rest : List Digest} {dL dR : Digest} {b : Bool} :
    ∀ {xs₁ ys₁ xs₂ ys₂},
      ListNodeRelAt rest dL dR b xs₁ ys₁ → ListNodeRelAt rest dL dR b xs₂ ys₂ →
      ListNodeRelAt rest dL dR b (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | [], [], _, _, _, h2 => h2
  | _ :: _, _ :: _, _, _, ⟨h1, hr⟩, h2 => ⟨h1, hr.append h2⟩
  | [], _ :: _, _, _, h1, _ => False.elim h1
  | _ :: _, [], _, _, h1, _ => False.elim h1

theorem ListNodeRelAt.take {rest : List Digest} {dL dR : Digest} {b : Bool} :
    ∀ (n : Nat) {xs ys}, ListNodeRelAt rest dL dR b xs ys →
      ListNodeRelAt rest dL dR b (xs.take n) (ys.take n)
  | 0, _, _, _ => trivial
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, ⟨h1, hr⟩ => ⟨h1, hr.take n⟩
  | _ + 1, [], _ :: _, h => False.elim h
  | _ + 1, _ :: _, [], h => False.elim h

theorem ListNodeRelAt.drop {rest : List Digest} {dL dR : Digest} {b : Bool} :
    ∀ (n : Nat) {xs ys}, ListNodeRelAt rest dL dR b xs ys →
      ListNodeRelAt rest dL dR b (xs.drop n) (ys.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, ⟨_, hr⟩ => hr.drop n
  | _ + 1, [], _ :: _, h => False.elim h
  | _ + 1, _ :: _, [], h => False.elim h

/-- Phase-tracking coupled execution relation: records whether the patched draw
    has been consumed (`isPost'`) and guarantees `isPost = true → isPost' = true`. -/
def PhaseCoupled (BadAnchor : Bytes → Prop) (targetLen : Nat)
    (rest : List Digest) (dL dR : Digest)
    (releaseL releaseR : Disclosure) (isPost : Bool) (R : Bool → α → α → Prop)
    (_f : List Bytes) (_p : List (Bytes × Bytes))
    (pL pR : Query α) (sL sR : Table) (pastL pastR : Trace) : Prop :=
  (∃ isPost' vL vR trL trR nextL nextR f' p',
    (isPost = true → isPost' = true) ∧
    R isPost' vL vR ∧
    pL.sample sL = some (vL, trL, nextL) ∧
    pR.sample sR = some (vR, trR, nextR) ∧
    jointStopped releaseL pL sL pastL = .done vL (trL.reverse ++ pastL) ∧
    jointStopped releaseR pR sR pastR = .done vR (trR.reverse ++ pastR) ∧
    PhaseInv BadAnchor targetLen rest dL dR isPost' f' p' nextL nextR (trL.reverse ++ pastL) (trR.reverse ++ pastR)) ∨
  (jointStopped releaseL pL sL pastL).isStop = true ∨
  (jointStopped releaseR pR sR pastR).isStop = true ∨
  (∃ endL endR,
    jointStopped releaseL pL sL pastL = .exhausted endL ∧
    jointStopped releaseR pR sR pastR = .exhausted endR) ∨
  HitsAtFreshLen BadAnchor targetLen pL sL

theorem PhaseCoupled.to_prePostCoupled
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {isPost : Bool} {R : α → α → Prop}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {pL pR : Query α} {sL sR : Table} {pastL pastR : Trace}
    (h : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR isPost (fun _ x y => R x y) f p pL pR sL sR pastL pastR) :
    PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR R f p pL pR sL sR pastL pastR := by
  rcases h with ⟨_, vL, vR, trL, trR, nextL, nextR, f', p', _, hR, rL, rR, jL, jR, inv'⟩ | s1 | s2 | ex | hbad
  · exact Or.inl ⟨vL, vR, trL, trR, nextL, nextR, f', p', hR, rL, rR, jL, jR, inv'.to_preOrPost⟩
  · exact Or.inr (Or.inl s1)
  · exact Or.inr (Or.inr (Or.inl s2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ex)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hbad)))

theorem PhaseCoupled.done
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {isPost : Bool} {R : Bool → α → α → Prop}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {vL vR : α} {sL sR : Table} {pastL pastR : Trace}
    (hR : R isPost vL vR) (inv : PhaseInv BadAnchor targetLen rest dL dR isPost f p sL sR pastL pastR) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR isPost R f p (.done vL) (.done vR) sL sR pastL pastR :=
  Or.inl ⟨isPost, vL, vR, [], [], sL, sR, f, p, id, hR, rfl, rfl, rfl, rfl, by simpa using inv⟩

theorem PhaseCoupled.mono
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {isPost : Bool} {R S : Bool → α → α → Prop}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {pL pR : Query α} {sL sR : Table} {pastL pastR : Trace}
    (h : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR isPost R f p pL pR sL sR pastL pastR)
    (impl : ∀ b x y, (isPost = true → b = true) → R b x y → S b x y) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR isPost S f p pL pR sL sR pastL pastR := by
  rcases h with ⟨b, vL, vR, trL, trR, nextL, nextR, f', p', hle, hR, rL, rR, jL, jR, inv'⟩ | s1 | s2 | ex | hbad
  · exact Or.inl ⟨b, vL, vR, trL, trR, nextL, nextR, f', p', hle, impl b vL vR hle hR, rL, rR, jL, jR, inv'⟩
  · exact Or.inr (Or.inl s1)
  · exact Or.inr (Or.inr (Or.inl s2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ex)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hbad)))

theorem PhaseCoupled.bind
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {isPost : Bool} {R : Bool → α → α → Prop} {S : Bool → β → β → Prop}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {pL pR : Query α} {kL kR : α → Query β}
    {sL sR : Table} {pastL pastR : Trace}
    (hp : PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR isPost R f p pL pR sL sR pastL pastR)
    (hk : ∀ isPost' vL vR f' p' uL uR npL npR,
      (isPost = true → isPost' = true) →
      R isPost' vL vR →
      PhaseInv BadAnchor targetLen rest dL dR isPost' f' p' uL uR npL npR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR isPost' S f' p' (kL vL) (kR vR) uL uR npL npR) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR isPost S f p (pL >>= kL) (pR >>= kR) sL sR pastL pastR := by
  rcases hp with ⟨b1, vL, vR, trL, trR, midL, midR, f', p', hle1, hR, runL, runR, jL, jR, inv'⟩ |
      stopL | stopR | ⟨endL, endR, exhL, exhR⟩ | hbad
  · rcases hk b1 vL vR f' p' midL midR (trL.reverse ++ pastL) (trR.reverse ++ pastR) hle1 hR inv' with
        ⟨b2, wL, wR, tr2L, tr2R, nextL, nextR, f'', p'', hle2, hS, run2L, run2R, j2L, j2R, inv''⟩ |
        stop2L | stop2R | ⟨endL, endR, exh2L, exh2R⟩ | hbad2
    · refine Or.inl ⟨b2, wL, wR, trL ++ tr2L, trR ++ tr2R, nextL, nextR, f'', p'',
        fun h => hle2 (hle1 h), hS,
        by simp [sample_bind_trace, runL, run2L], by simp [sample_bind_trace, runR, run2R], ?_, ?_, ?_⟩
      · rw [joint_bind_done releaseL pL kL sL midL pastL trL vL runL jL, j2L]
        simp [List.reverse_append, List.append_assoc]
      · rw [joint_bind_done releaseR pR kR sR midR pastR trR vR runR jR, j2R]
        simp [List.reverse_append, List.append_assoc]
      · simpa only [List.reverse_append, List.append_assoc] using inv''
    · refine Or.inr (Or.inl ?_)
      rw [joint_bind_done releaseL pL kL sL midL pastL trL vL runL jL]; exact stop2L
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [joint_bind_done releaseR pR kR sR midR pastR trR vR runR jR]; exact stop2R
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨endL, endR, ?_, ?_⟩)))
      · rw [joint_bind_done releaseL pL kL sL midL pastL trL vL runL jL]; exact exh2L
      · rw [joint_bind_done releaseR pR kR sR midR pastR trR vR runR jR]; exact exh2R
    · exact Or.inr (Or.inr (Or.inr (Or.inr (HitsAtFreshLen.bind_right runL hbad2))))
  · exact Or.inr (Or.inl (jointStopped_bind_stop releaseL pL kL sL pastL stopL))
  · exact Or.inr (Or.inr (Or.inl (jointStopped_bind_stop releaseR pR kR sR pastR stopR)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨endL, endR,
      jointStopped_bind_exhausted releaseL pL kL sL pastL endL exhL,
      jointStopped_bind_exhausted releaseR pR kR sR pastR endR exhR⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (HitsAtFreshLen.bind_left hbad))))

/-- Single private query step in `PhaseCoupled`. -/
theorem PhaseInv.coupled_priv
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {isPost : Bool}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR isPost f p sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (hLR : aR = swapDraw dL dR aL) (hRL : aL = swapDraw dR dL aR)
    (hpreEq : isPost = false → aL = aR) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR isPost (DigestRelAt rest dL dR) f p
      (query role aL) (query role aR) sL sR pastL pastR := by
  by_cases rL : prequeryReuse pastL role aL = true
  · exact Or.inr (Or.inl (by simp [query, jointStopped, hidden, priv, rL, JointOutcome.isStop]))
  by_cases rR : prequeryReuse pastR role aR = true
  · exact Or.inr (Or.inr (Or.inl (by simp [query, jointStopped, hidden, priv, rR, JointOutcome.isStop])))
  have noRL : prequeryReuse pastL role aL = false := Bool.eq_false_iff.mpr rL
  have noRR : prequeryReuse pastR role aR = false := Bool.eq_false_iff.mpr rR
  cases isPost with
  | false =>
      have preInv : PreDrawInv targetLen rest dL dR sL sR pastL pastR := inv
      have haeq : aL = aR := hpreEq rfl
      subst haeq
      have hpreStep : ∀ hnb : sL.answers.lookup aL = none → sL.fresh.length = targetLen → ¬ BadAnchor aL,
          PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR false (DigestRelAt rest dL dR) f p
            (query role aL) (query role aL) sL sR pastL pastR := by
        intro hnb
        obtain ⟨vL, vR, nextL, nextR, f', p', hrel, ansL, ansR, nextInv⟩ :=
          preInv.private_step (BadAnchor := BadAnchor) role priv aL hLR.symm hRL.symm hnb
        rcases nextInv with nextPre | ⟨a₀, hnb0, nextPost⟩
        · have hvEq : DigestRelAt rest dL dR false vL vR := by
            rcases hrel with h1 | ⟨rfl, rfl⟩
            · exact Or.inl h1
            · cases hL : sL.answers.lookup aL with
              | some d =>
                  simp only [Table.answer, hL, Option.some.injEq, Prod.mk.injEq] at ansL
                  exact Or.inl ⟨by
                    rw [← ansL.1]
                    have hR : sR.answers.lookup aL = some d := by rw [← preInv.sameAnswers]; exact hL
                    simp only [Table.answer, hR, Option.some.injEq, Prod.mk.injEq] at ansR
                    exact ansR.1,
                    ansL.1 ▸ preInv.cacheSub aL d hL⟩
              | none =>
                  obtain ⟨pre, suf, hfL, hfR, _, hpre, _⟩ := preInv.freshSplit
                  cases pre with
                  | nil =>
                      have hR : sR.answers.lookup aL = none := by rw [← preInv.sameAnswers]; exact hL
                      simp only [Table.answer, hL, hfL, List.nil_append, Option.some.injEq, Prod.mk.injEq] at ansL
                      have hc := nextPre.cacheSub aL vL (by rw [← ansL.2]; simp [List.lookup])
                      have hsame := nextPre.sameAnswers
                      simp only [Table.answer, hR, hfR, List.nil_append, Option.some.injEq, Prod.mk.injEq] at ansR
                      rw [← ansL.2, ← ansR.2] at hsame
                      simp only [List.cons.injEq, Prod.mk.injEq] at hsame
                      exact Or.inl ⟨hsame.1.2, hc⟩
                  | cons v pre' =>
                      have hR : sR.answers.lookup aL = none := by rw [← preInv.sameAnswers]; exact hL
                      simp only [Table.answer, hL, hfL, List.cons_append, Option.some.injEq, Prod.mk.injEq] at ansL
                      simp only [Table.answer, hR, hfR, List.cons_append, Option.some.injEq, Prod.mk.injEq] at ansR
                      exact Or.inl ⟨ansL.1.symm.trans ansR.1, ansL.1 ▸ hpre v List.mem_cons_self⟩
          exact Or.inl ⟨false, vL, vR, [⟨role, aL, vL⟩], [⟨role, aL, vR⟩], nextL, nextR, f', p',
            (fun h => by cases h), hvEq,
            by simp [query, Query.sample, ansL], by simp [query, Query.sample, ansR],
            by simp [query, jointStopped, hidden, priv, noRL, ansL],
            by simp [query, jointStopped, hidden, priv, noRR, ansR],
            by simpa [PhaseInv] using nextPre⟩
        · have hvPost : DigestRelAt rest dL dR true vL vR := by
            rcases hrel with h1 | ⟨h2, h3⟩
            · exact Or.inl h1
            · exact Or.inr ⟨rfl, h2, h3⟩
          exact Or.inl ⟨true, vL, vR, [⟨role, aL, vL⟩], [⟨role, aL, vR⟩], nextL, nextR, f', p',
            fun _ => rfl, hvPost,
            by simp [query, Query.sample, ansL], by simp [query, Query.sample, ansR],
            by simp [query, jointStopped, hidden, priv, noRL, ansL],
            by simp [query, jointStopped, hidden, priv, noRR, ansR],
            ⟨a₀, hnb0, by simpa using nextPost⟩⟩
      by_cases hbad : BadAnchor aL
      · cases hlook : sL.answers.lookup aL with
        | some _ => exact hpreStep (fun h => by rw [hlook] at h; cases h)
        | none =>
            obtain ⟨pre, suf, hfL, _, hsufLen, _, _⟩ := preInv.freshSplit
            cases pre with
            | nil =>
                have hfL' : sL.fresh = dL :: suf := by simpa using hfL
                refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
                simp only [query, HitsAtFreshLen, hlook, hfL', List.length_cons]
                exact Or.inl ⟨hsufLen, Or.inr hbad⟩
            | cons v pre' =>
                exact hpreStep (fun _ hlen => by
                  rw [hfL] at hlen; simp only [List.length_append, List.length_cons] at hlen; omega)
      · exact hpreStep (fun _ _ => hbad)
  | true =>
      obtain ⟨a₀, hnb0, postInv⟩ := inv
      have noL : prequeryReuse pastL .signing aL = false := by
        simp only [prequeryReuse, priv, Bool.not_false, Bool.true_and] at noRL
        simpa [prequeryReuse, ordinary] using noRL
      have noR : prequeryReuse pastR .signing aR = false := by
        simp only [prequeryReuse, priv, Bool.not_false, Bool.true_and] at noRR
        simpa [prequeryReuse, ordinary] using noRR
      rcases postInv.private_step role priv aL aR hLR hRL noL noR with
          ⟨noneL, noneR⟩ | ⟨vL, vR, nextL, nextR, f', p', hrel, _, ansL, ansR, nextPost⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pastL, pastR,
          by simp [query, jointStopped, hidden, priv, noRL, noneL],
          by simp [query, jointStopped, hidden, priv, noRR, noneR]⟩)))
      · have hvPost : DigestRelAt rest dL dR true vL vR := by
          rcases hrel with h1 | ⟨h2, h3⟩
          · exact Or.inl h1
          · exact Or.inr ⟨rfl, h2, h3⟩
        exact Or.inl ⟨true, vL, vR, [⟨role, aL, vL⟩], [⟨role, aR, vR⟩], nextL, nextR, f', p',
          fun _ => rfl, hvPost,
          by simp [query, Query.sample, ansL], by simp [query, Query.sample, ansR],
          by simp [query, jointStopped, hidden, priv, noRL, ansL],
          by simp [query, jointStopped, hidden, priv, noRR, ansR],
          ⟨a₀, hnb0, by simpa using nextPost⟩⟩

/-- Non-anchor private query step returning `Eq` (and `∈ rest`) in `PhaseCoupled`. -/
theorem PhaseInv.coupled_priv_eq
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {isPost : Bool}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR isPost f p sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (hLR : aR = swapDraw dL dR aL) (hRL : aL = swapDraw dR dL aR)
    (hpreEq : isPost = false → aL = aR)
    (hbadL : BadAnchor aL) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR isPost (fun _ x y => x = y ∧ x ∈ rest) f p
      (query role aL) (query role aR) sL sR pastL pastR := by
  cases isPost with
  | false =>
      have preInv : PreDrawInv targetLen rest dL dR sL sR pastL pastR := inv
      have h := PreOrPostInv.coupled_priv_eq (BadAnchor := BadAnchor) (f := f) (p := p) (Or.inl preInv)
        releaseL releaseR role priv aL aR hLR hRL (fun _ => hpreEq rfl) hbadL
      rcases h with ⟨vL, vR, trL, trR, nextL, nextR, f', p', hR, rL, rR, jL, jR, nextInv⟩ | s1 | s2 | ex | hbad
      · rcases nextInv with nextPre | ⟨a₀, hnb0, nextPost⟩
        · exact Or.inl ⟨false, vL, vR, trL, trR, nextL, nextR, f', p', (fun h => by cases h), hR, rL, rR, jL, jR, nextPre⟩
        · exact Or.inl ⟨true, vL, vR, trL, trR, nextL, nextR, f', p', fun _ => rfl, hR, rL, rR, jL, jR, ⟨a₀, hnb0, nextPost⟩⟩
      · exact Or.inr (Or.inl s1)
      · exact Or.inr (Or.inr (Or.inl s2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ex)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hbad)))
  | true =>
      obtain ⟨a₀, hnb0, postInv⟩ := inv
      have hne0 : aL ≠ a₀ := fun h => hnb0 (h ▸ hbadL)
      by_cases rL : prequeryReuse pastL role aL = true
      · exact Or.inr (Or.inl (by simp [query, jointStopped, hidden, priv, rL, JointOutcome.isStop]))
      by_cases rR : prequeryReuse pastR role aR = true
      · exact Or.inr (Or.inr (Or.inl (by simp [query, jointStopped, hidden, priv, rR, JointOutcome.isStop])))
      have noRL : prequeryReuse pastL role aL = false := Bool.eq_false_iff.mpr rL
      have noRR : prequeryReuse pastR role aR = false := Bool.eq_false_iff.mpr rR
      have noL : prequeryReuse pastL .signing aL = false := by
        simp only [prequeryReuse, priv, Bool.not_false, Bool.true_and] at noRL
        simpa [prequeryReuse, ordinary] using noRL
      have noR : prequeryReuse pastR .signing aR = false := by
        simp only [prequeryReuse, priv, Bool.not_false, Bool.true_and] at noRR
        simpa [prequeryReuse, ordinary] using noRR
      rcases postInv.private_step role priv aL aR hLR hRL noL noR with
          ⟨noneL, noneR⟩ | ⟨vL, vR, nextL, nextR, f', p', hrel, heqFn, ansL, ansR, nextPost⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pastL, pastR,
          by simp [query, jointStopped, hidden, priv, noRL, noneL],
          by simp [query, jointStopped, hidden, priv, noRR, noneR]⟩)))
      · have hvEq : vL = vR := heqFn (Or.inl hne0)
        have hvIn : vL ∈ rest := by
          rcases hrel with ⟨_, hmem⟩ | ⟨rfl, rfl⟩
          · exact hmem
          · cases hL : sL.answers.lookup aL with
            | some w =>
                simp only [Table.answer, hL, Option.some.injEq, Prod.mk.injEq] at ansL
                exact ansL.1 ▸ postInv.vals.cacheSubL aL w hne0 hL
            | none =>
                cases hf : sL.fresh with
                | nil => simp [Table.answer, hL, hf] at ansL
                | cons w ws =>
                    simp only [Table.answer, hL, hf, Option.some.injEq, Prod.mk.injEq] at ansL
                    exact ansL.1 ▸ postInv.vals.freshSub w (by simp [hf])
        exact Or.inl ⟨true, vL, vR, [⟨role, aL, vL⟩], [⟨role, aR, vR⟩], nextL, nextR, f', p',
          fun _ => rfl, ⟨hvEq, hvIn⟩,
          by simp [query, Query.sample, ansL], by simp [query, Query.sample, ansR],
          by simp [query, jointStopped, hidden, priv, noRL, ansL],
          by simp [query, jointStopped, hidden, priv, noRR, ansR],
          ⟨a₀, hnb0, by simpa using nextPost⟩⟩

/-- Truncated-node variant of `PhaseInv.coupled_priv`. -/
theorem PhaseInv.coupled_priv_node
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {isPost : Bool}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PhaseInv BadAnchor targetLen rest dL dR isPost f p sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (hLR : aR = swapDraw dL dR aL) (hRL : aL = swapDraw dR dL aR)
    (hpreEq : isPost = false → aL = aR) :
    PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR isPost (NodeRelAt rest dL dR) f p
      (truncate16 <$> query role aL) (truncate16 <$> query role aR) sL sR pastL pastR := by
  change PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR isPost (NodeRelAt rest dL dR) f p
    (query role aL >>= fun d => .done (truncate16 d))
    (query role aR >>= fun d => .done (truncate16 d)) sL sR pastL pastR
  apply (inv.coupled_priv releaseL releaseR role priv aL aR hLR hRL hpreEq).bind
  intro b1 vL vR f1 p1 uL uR npL npR _ hv inv1
  refine PhaseCoupled.done ?_ inv1
  rcases hv with ⟨rfl, hmem⟩ | ⟨hb, rfl, rfl⟩
  · exact Or.inl ⟨rfl, List.mem_map_of_mem hmem⟩
  · exact Or.inr ⟨hb, rfl, rfl⟩

/-! ### 2. Combinators for `PhaseCoupled` -/

theorem PhaseCoupled.walk
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {stepL stepR : Nat → Node → Query Node}
    (hstep : ∀ j b vL vR f p sL sR pastL pastR,
      NodeRelAt rest dL dR b vL vR →
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (stepL j vL) (stepR j vR) sL sR pastL pastR) :
    ∀ (steps start : Nat) (b : Bool) (vL vR : Node) f p sL sR pastL pastR,
      NodeRelAt rest dL dR b vL vR →
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (WotsC.walk stepL start vL steps) (WotsC.walk stepR start vR steps) sL sR pastL pastR
  | 0, _, _, _, _, _, _, _, _, _, _, hrel, inv => PhaseCoupled.done hrel inv
  | n + 1, start, b, vL, vR, f, p, sL, sR, pastL, pastR, hrel, inv => by
      simp only [WotsC.walk]
      apply (hstep start b vL vR f p sL sR pastL pastR hrel inv).bind
      intro b1 wL wR f1 p1 uL uR npL npR _ hw inv1
      exact PhaseCoupled.walk hstep n (start + 1) b1 wL wR f1 p1 uL uR npL npR hw inv1

theorem PhaseCoupled.chains
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {secL secR : Nat → Query Node} {stepL stepR : Nat → Nat → Node → Query Node}
    (hsec : ∀ c b f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (secL c) (secR c) sL sR pastL pastR)
    (hstep : ∀ c j b vL vR f p sL sR pastL pastR,
      NodeRelAt rest dL dR b vL vR →
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (stepL c j vL) (stepR c j vR) sL sR pastL pastR) :
    ∀ (ds : List Nat) (c : Nat) (b : Bool) f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b
        (fun b' vsL vsR => ListNodeRelAt rest dL dR b' vsL vsR ∧ vsL.length = ds.length) f p
        (Oracle.chains secL stepL c ds) (Oracle.chains secR stepR c ds) sL sR pastL pastR
  | [], _, _, _, _, _, _, _, _, inv => PhaseCoupled.done ⟨trivial, rfl⟩ inv
  | d :: ds, c, b, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.chains]
      apply (hsec c b f p sL sR pastL pastR inv).bind
      intro b1 v0L v0R f1 p1 s1L s1R p1L p1R _ hv0 inv1
      apply (PhaseCoupled.walk (hstep c) d 0 b1 v0L v0R f1 p1 s1L s1R p1L p1R hv0 inv1).bind
      intro b2 vL vR f2 p2 s2L s2R p2L p2R _ hv inv2
      apply (PhaseCoupled.chains hsec hstep ds (c + 1) b2 f2 p2 s2L s2R p2L p2R inv2).bind
      intro b3 vsL vsR f3 p3 s3L s3R p3L p3R hle3 ⟨hvs, hlen⟩ inv3
      exact PhaseCoupled.done ⟨⟨hv.mono hle3, hvs⟩, by simp [hlen]⟩ inv3

theorem PhaseCoupled.endpoints
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {stepL stepR : Nat → Nat → Node → Query Node}
    (hstep : ∀ c j b vL vR f p sL sR pastL pastR,
      NodeRelAt rest dL dR b vL vR →
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (stepL c j vL) (stepR c j vR) sL sR pastL pastR) :
    ∀ (ds : List Nat) (vsL vsR : List Node) (c : Nat) (b : Bool) f p sL sR pastL pastR,
      ListNodeRelAt rest dL dR b vsL vsR →
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (ListNodeRelAt rest dL dR) f p
        (WotsC.endpoints stepL c ds vsL) (WotsC.endpoints stepR c ds vsR) sL sR pastL pastR
  | [], _, _, _, _, _, _, _, _, _, _, _, inv => PhaseCoupled.done trivial inv
  | _ :: _, [], [], _, _, _, _, _, _, _, _, _, inv => PhaseCoupled.done trivial inv
  | _ :: _, [], _ :: _, _, _, _, _, _, _, _, _, h, _ => False.elim h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, h, _ => False.elim h
  | d :: ds, vL :: vsL, vR :: vsR, c, b, f, p, sL, sR, pastL, pastR, ⟨hv, hvs⟩, inv => by
      simp only [WotsC.endpoints]
      apply (PhaseCoupled.walk (hstep c) (WotsC.remaining d) d b vL vR f p sL sR pastL pastR hv inv).bind
      intro b1 tL tR f1 p1 s1L s1R p1L p1R hle1 ht inv1
      apply (PhaseCoupled.endpoints hstep ds vsL vsR (c + 1) b1 f1 p1 s1L s1R p1L p1R (hvs.mono hle1) inv1).bind
      intro b2 tsL tsR f2 p2 s2L s2R p2L p2R hle2 hts inv2
      exact PhaseCoupled.done ⟨ht.mono hle2, hts⟩ inv2

theorem PhaseCoupled.tree
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {leafL leafR : Nat → Query Node} {parL parR : Nat → Nat → Node → Node → Query Node}
    (hleaf : ∀ i b f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (leafL i) (leafR i) sL sR pastL pastR)
    (hpar : ∀ h i b lL lR rL rR f p sL sR pastL pastR,
      NodeRelAt rest dL dR b lL lR → NodeRelAt rest dL dR b rL rR →
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (parL h i lL rL) (parR h i lR rR) sL sR pastL pastR) :
    ∀ (h i : Nat) (b : Bool) f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (Oracle.tree leafL parL h i) (Oracle.tree leafR parR h i) sL sR pastL pastR
  | 0, i, b, f, p, sL, sR, pastL, pastR, inv => hleaf i b f p sL sR pastL pastR inv
  | h + 1, i, b, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.tree]
      apply (PhaseCoupled.tree hleaf hpar h (2 * i) b f p sL sR pastL pastR inv).bind
      intro b1 lL lR f1 p1 s1L s1R p1L p1R _ hl inv1
      apply (PhaseCoupled.tree hleaf hpar h (2 * i + 1) b1 f1 p1 s1L s1R p1L p1R inv1).bind
      intro b2 rL rR f2 p2 s2L s2R p2L p2R hle2 hr inv2
      exact hpar (h + 1) i b2 lL lR rL rR f2 p2 s2L s2R p2L p2R (hl.mono hle2) hr inv2

theorem PhaseCoupled.path
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {leafL leafR : Nat → Query Node} {parL parR : Nat → Nat → Node → Node → Query Node}
    (hleaf : ∀ i b f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (leafL i) (leafR i) sL sR pastL pastR)
    (hpar : ∀ h i b lL lR rL rR f p sL sR pastL pastR,
      NodeRelAt rest dL dR b lL lR → NodeRelAt rest dL dR b rL rR →
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (parL h i lL rL) (parR h i lR rR) sL sR pastL pastR) :
    ∀ (n lvl i : Nat) (b : Bool) f p sL sR pastL pastR,
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b
        (fun b' vsL vsR => ListNodeRelAt rest dL dR b' vsL vsR ∧ vsL.length = n) f p
        (Oracle.path leafL parL lvl i n) (Oracle.path leafR parR lvl i n) sL sR pastL pastR
  | 0, _, _, _, _, _, _, _, _, _, inv => PhaseCoupled.done ⟨trivial, rfl⟩ inv
  | n + 1, lvl, i, b, f, p, sL, sR, pastL, pastR, inv => by
      simp only [Oracle.path]
      apply (PhaseCoupled.tree hleaf hpar lvl (if i % 2 = 0 then i + 1 else i - 1)
        b f p sL sR pastL pastR inv).bind
      intro b1 vL vR f1 p1 s1L s1R p1L p1R _ hv inv1
      apply (PhaseCoupled.path hleaf hpar n (lvl + 1) (i / 2) b1 f1 p1 s1L s1R p1L p1R inv1).bind
      intro b2 vsL vsR f2 p2 s2L s2R p2L p2R hle2 ⟨hvs, hlen⟩ inv2
      exact PhaseCoupled.done ⟨⟨hv.mono hle2, hvs⟩, by simp [hlen]⟩ inv2

theorem PhaseCoupled.climb
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {parL parR : Nat → Nat → Node → Node → Query Node}
    (hpar : ∀ h i b lL lR rL rR f p sL sR pastL pastR,
      NodeRelAt rest dL dR b lL lR → NodeRelAt rest dL dR b rL rR →
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (parL h i lL rL) (parR h i lR rR) sL sR pastL pastR) :
    ∀ (xsL xsR : List Node) (h i : Nat) (b : Bool) (vL vR : Node) f p sL sR pastL pastR,
      NodeRelAt rest dL dR b vL vR → ListNodeRelAt rest dL dR b xsL xsR →
      PhaseInv BadAnchor targetLen rest dL dR b f p sL sR pastL pastR →
      PhaseCoupled BadAnchor targetLen rest dL dR releaseL releaseR b (NodeRelAt rest dL dR) f p
        (Oracle.climb parL h i vL xsL) (Oracle.climb parR h i vR xsR) sL sR pastL pastR
  | [], [], _, _, _, _, _, _, _, _, _, _, _, hv, _, inv => PhaseCoupled.done hv inv
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, h, _ => False.elim h
  | xL :: xsL, xR :: xsR, h, i, b, vL, vR, f, p, sL, sR, pastL, pastR, hv, ⟨hx, hxs⟩, inv => by
      simp only [Oracle.climb]
      split
      · apply (hpar (h + 1) (i / 2) b vL vR xL xR f p sL sR pastL pastR hv hx inv).bind
        intro b1 nL nR f1 p1 s1L s1R p1L p1R hle1 hn inv1
        exact PhaseCoupled.climb hpar xsL xsR (h + 1) (i / 2) b1 nL nR f1 p1 s1L s1R p1L p1R
          hn (hxs.mono hle1) inv1
      · apply (hpar (h + 1) (i / 2) b xL xR vL vR f p sL sR pastL pastR hx hv inv).bind
        intro b1 nL nR f1 p1 s1L s1R p1L p1R hle1 hn inv1
        exact PhaseCoupled.climb hpar xsL xsR (h + 1) (i / 2) b1 nL nR f1 p1 s1L s1R p1L p1R
          hn (hxs.mono hle1) inv1

end Shrincs.Security.ROM.FirstHidden
