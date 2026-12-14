import Proofs.PreOrPostInv
import Proofs.WinningJointPublicCost

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Two-phase coupled execution relation under `PreOrPostInv`. -/
def PrePostCoupled (BadAnchor : Bytes → Prop) (targetLen : Nat)
    (rest : List Digest) (dL dR : Digest)
    (releaseL releaseR : Disclosure) (R : α → α → Prop)
    (_f : List Bytes) (_p : List (Bytes × Bytes))
    (pL pR : Query α) (sL sR : Table) (pastL pastR : Trace) : Prop :=
  (∃ vL vR trL trR nextL nextR f' p',
    R vL vR ∧
    pL.sample sL = some (vL, trL, nextL) ∧
    pR.sample sR = some (vR, trR, nextR) ∧
    jointStopped releaseL pL sL pastL = .done vL (trL.reverse ++ pastL) ∧
    jointStopped releaseR pR sR pastR = .done vR (trR.reverse ++ pastR) ∧
    PreOrPostInv BadAnchor targetLen rest dL dR f' p' nextL nextR (trL.reverse ++ pastL) (trR.reverse ++ pastR)) ∨
  (jointStopped releaseL pL sL pastL).isStop = true ∨
  (jointStopped releaseR pR sR pastR).isStop = true ∨
  (∃ endL endR,
    jointStopped releaseL pL sL pastL = .exhausted endL ∧
    jointStopped releaseR pR sR pastR = .exhausted endR) ∨
  HitsAtFreshLen BadAnchor targetLen pL sL

theorem PrePostCoupled.done
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure} {R : α → α → Prop}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {vL vR : α} {sL sR : Table} {pastL pastR : Trace}
    (hR : R vL vR) (inv : PreOrPostInv BadAnchor targetLen rest dL dR f p sL sR pastL pastR) :
    PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR R f p (.done vL) (.done vR) sL sR pastL pastR :=
  Or.inl ⟨vL, vR, [], [], sL, sR, f, p, hR, rfl, rfl, rfl, rfl, by simpa using inv⟩

theorem PrePostCoupled.mono
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure} {R S : α → α → Prop}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {pL pR : Query α} {sL sR : Table} {pastL pastR : Trace}
    (h : PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR R f p pL pR sL sR pastL pastR)
    (impl : ∀ x y, R x y → S x y) :
    PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR S f p pL pR sL sR pastL pastR := by
  rcases h with ⟨vL, vR, trL, trR, nextL, nextR, f', p', hR, rL, rR, jL, jR, inv'⟩ | s1 | s2 | ex | hbad
  · exact Or.inl ⟨vL, vR, trL, trR, nextL, nextR, f', p', impl vL vR hR, rL, rR, jL, jR, inv'⟩
  · exact Or.inr (Or.inl s1)
  · exact Or.inr (Or.inr (Or.inl s2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ex)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hbad)))

theorem PrePostCoupled.bind
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {R : α → α → Prop} {S : β → β → Prop}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {pL pR : Query α} {kL kR : α → Query β}
    {sL sR : Table} {pastL pastR : Trace}
    (hp : PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR R f p pL pR sL sR pastL pastR)
    (hk : ∀ vL vR f' p' uL uR npL npR,
      R vL vR →
      PreOrPostInv BadAnchor targetLen rest dL dR f' p' uL uR npL npR →
      PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR S f' p' (kL vL) (kR vR) uL uR npL npR) :
    PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR S f p (pL >>= kL) (pR >>= kR) sL sR pastL pastR := by
  rcases hp with ⟨vL, vR, trL, trR, midL, midR, f', p', hR, runL, runR, jL, jR, inv'⟩ |
      stopL | stopR | ⟨endL, endR, exhL, exhR⟩ | hbad
  · rcases hk vL vR f' p' midL midR (trL.reverse ++ pastL) (trR.reverse ++ pastR) hR inv' with
        ⟨wL, wR, tr2L, tr2R, nextL, nextR, f'', p'', hS, run2L, run2R, j2L, j2R, inv''⟩ |
        stop2L | stop2R | ⟨endL, endR, exh2L, exh2R⟩ | hbad2
    · refine Or.inl ⟨wL, wR, trL ++ tr2L, trR ++ tr2R, nextL, nextR, f'', p'', hS,
        by simp [sample_bind_trace, runL, run2L], by simp [sample_bind_trace, runR, run2R], ?_, ?_, ?_⟩
      · rw [joint_bind_done releaseL pL kL sL midL pastL trL vL runL jL, j2L]
        simp [List.reverse_append, List.append_assoc]
      · rw [joint_bind_done releaseR pR kR sR midR pastR trR vR runR jR, j2R]
        simp [List.reverse_append, List.append_assoc]
      · simpa only [List.reverse_append, List.append_assoc] using inv''
    · refine Or.inr (Or.inl ?_)
      rw [joint_bind_done releaseL pL kL sL midL pastL trL vL runL jL]
      exact stop2L
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [joint_bind_done releaseR pR kR sR midR pastR trR vR runR jR]
      exact stop2R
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

/-- Single private query step under `PreOrPostInv`. -/
theorem PreOrPostInv.coupled_priv
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PreOrPostInv BadAnchor targetLen rest dL dR f p sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (hLR : aR = swapDraw dL dR aL) (hRL : aL = swapDraw dR dL aR)
    (hpreEq : PreDrawInv targetLen rest dL dR sL sR pastL pastR → aL = aR) :
    PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR (StrictDigestRel rest dL dR) f p
      (query role aL) (query role aR) sL sR pastL pastR := by
  by_cases rL : prequeryReuse pastL role aL = true
  · exact Or.inr (Or.inl (by simp [query, jointStopped, hidden, priv, rL, JointOutcome.isStop]))
  by_cases rR : prequeryReuse pastR role aR = true
  · exact Or.inr (Or.inr (Or.inl (by simp [query, jointStopped, hidden, priv, rR, JointOutcome.isStop])))
  have noRL : prequeryReuse pastL role aL = false := Bool.eq_false_iff.mpr rL
  have noRR : prequeryReuse pastR role aR = false := Bool.eq_false_iff.mpr rR
  rcases inv with preInv | ⟨a₀, hnb0, postInv⟩
  · have haeq : aL = aR := hpreEq preInv
    subst haeq
    by_cases hbad : BadAnchor aL
    · obtain ⟨pre, suf, hfL, _, hsufLen, _, _⟩ := preInv.freshSplit
      cases hlook : sL.answers.lookup aL with
      | some _ =>
          obtain ⟨vL, vR, nextL, nextR, f', p', hrel, ansL, ansR, nextInv⟩ :=
            preInv.private_step (BadAnchor := BadAnchor) role priv aL hLR.symm hRL.symm
              (fun h => by rw [hlook] at h; cases h)
          exact Or.inl ⟨vL, vR, [⟨role, aL, vL⟩], [⟨role, aL, vR⟩], nextL, nextR, f', p', hrel,
            by simp [query, Query.sample, ansL], by simp [query, Query.sample, ansR],
            by simp [query, jointStopped, hidden, priv, noRL, ansL],
            by simp [query, jointStopped, hidden, priv, noRR, ansR],
            by simpa using nextInv⟩
      | none =>
          cases pre with
          | nil =>
              have hfL' : sL.fresh = dL :: suf := by simpa using hfL
              refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
              simp only [query, HitsAtFreshLen, hlook, hfL', List.length_cons]
              exact Or.inl ⟨hsufLen, Or.inr hbad⟩
          | cons v pre' =>
              obtain ⟨vL, vR, nextL, nextR, f', p', hrel, ansL, ansR, nextInv⟩ :=
                preInv.private_step (BadAnchor := BadAnchor) role priv aL hLR.symm hRL.symm
                  (fun _ hlen => by
                    rw [hfL] at hlen
                    simp only [List.length_append, List.length_cons] at hlen
                    omega)
              exact Or.inl ⟨vL, vR, [⟨role, aL, vL⟩], [⟨role, aL, vR⟩], nextL, nextR, f', p', hrel,
                by simp [query, Query.sample, ansL], by simp [query, Query.sample, ansR],
                by simp [query, jointStopped, hidden, priv, noRL, ansL],
                by simp [query, jointStopped, hidden, priv, noRR, ansR],
                by simpa using nextInv⟩
    · obtain ⟨vL, vR, nextL, nextR, f', p', hrel, ansL, ansR, nextInv⟩ :=
        preInv.private_step (BadAnchor := BadAnchor) role priv aL hLR.symm hRL.symm
          (fun _ _ => hbad)
      exact Or.inl ⟨vL, vR, [⟨role, aL, vL⟩], [⟨role, aL, vR⟩], nextL, nextR, f', p', hrel,
        by simp [query, Query.sample, ansL], by simp [query, Query.sample, ansR],
        by simp [query, jointStopped, hidden, priv, noRL, ansL],
        by simp [query, jointStopped, hidden, priv, noRR, ansR],
        by simpa using nextInv⟩
  · have noL : prequeryReuse pastL .signing aL = false := by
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
    · exact Or.inl ⟨vL, vR, [⟨role, aL, vL⟩], [⟨role, aR, vR⟩], nextL, nextR, f', p', hrel,
        by simp [query, Query.sample, ansL], by simp [query, Query.sample, ansR],
        by simp [query, jointStopped, hidden, priv, noRL, ansL],
        by simp [query, jointStopped, hidden, priv, noRR, ansR],
        Or.inr ⟨a₀, hnb0, by simpa using nextPost⟩⟩

/-- Non-anchor private query step returning `Eq` (and `∈ rest`), used for
    control-flow decisions (`grindHash`, `selection`, `recoverForest`, top `xmss`)
    and public roots (`slRoot`, `sfRoot`). -/
theorem PreOrPostInv.coupled_priv_eq
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PreOrPostInv BadAnchor targetLen rest dL dR f p sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (hLR : aR = swapDraw dL dR aL) (hRL : aL = swapDraw dR dL aR)
    (hpreEq : PreDrawInv targetLen rest dL dR sL sR pastL pastR → aL = aR)
    (hbadL : BadAnchor aL) :
    PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR (fun x y => x = y ∧ x ∈ rest) f p
      (query role aL) (query role aR) sL sR pastL pastR := by
  by_cases rL : prequeryReuse pastL role aL = true
  · exact Or.inr (Or.inl (by simp [query, jointStopped, hidden, priv, rL, JointOutcome.isStop]))
  by_cases rR : prequeryReuse pastR role aR = true
  · exact Or.inr (Or.inr (Or.inl (by simp [query, jointStopped, hidden, priv, rR, JointOutcome.isStop])))
  have noRL : prequeryReuse pastL role aL = false := Bool.eq_false_iff.mpr rL
  have noRR : prequeryReuse pastR role aR = false := Bool.eq_false_iff.mpr rR
  rcases inv with preInv | ⟨a₀, hnb0, postInv⟩
  · have haeq : aL = aR := hpreEq preInv
    subst haeq
    obtain ⟨pre, suf, hfL, hfR, hsufLen, hpre, hsuf⟩ := preInv.freshSplit
    cases hlook : sL.answers.lookup aL with
    | some d =>
        have hlookR : sR.answers.lookup aL = some d := by rw [← preInv.sameAnswers]; exact hlook
        have hd : d ∈ rest := preInv.cacheSub aL d hlook
        have ansL : sL.answer aL = some (d, sL) := by simp [Table.answer, hlook]
        have ansR : sR.answer aL = some (d, sR) := by simp [Table.answer, hlookR]
        refine Or.inl ⟨d, d, [⟨role, aL, d⟩], [⟨role, aL, d⟩], sL, sR, [], [], ⟨rfl, hd⟩,
          by simp [query, Query.sample, ansL], by simp [query, Query.sample, ansR],
          by simp [query, jointStopped, hidden, priv, noRL, ansL],
          by simp [query, jointStopped, hidden, priv, noRR, ansR], Or.inl ?_⟩
        refine ⟨preInv.sameAnswers, by simp [preInv.samePast],
          by simpa using preInv.exact.answer role ansL, ⟨pre, suf, hfL, hfR, hsufLen, hpre, hsuf⟩,
          preInv.cacheSub, ?_, ?_⟩
        · intro c hc hno
          by_cases hca : c = aL
          · subst hca; exact hLR.symm
          · have hbeq : (aL == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hca)
            exact preInv.cacheFixedL c hc (by simpa [prequeryReuse, publicBeforePrivate, ordinary, hbeq] using hno)
        · intro c hc hno
          by_cases hca : c = aL
          · subst hca; exact hRL.symm
          · have hbeq : (aL == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hca)
            exact preInv.cacheFixedR c hc (by simpa [prequeryReuse, publicBeforePrivate, ordinary, hbeq] using hno)
    | none =>
        cases pre with
        | nil =>
            have hfL' : sL.fresh = dL :: suf := by simpa using hfL
            refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
            simp only [query, HitsAtFreshLen, hlook, hfL', List.length_cons]
            exact Or.inl ⟨hsufLen, Or.inr hbadL⟩
        | cons v pre' =>
            have hlookR : sR.answers.lookup aL = none := by rw [← preInv.sameAnswers]; exact hlook
            have ansL : sL.answer aL = some (v, ⟨(aL, v) :: sL.answers, pre' ++ dL :: suf⟩) := by
              simp [Table.answer, hlook, hfL]
            have ansR : sR.answer aL = some (v, ⟨(aL, v) :: sR.answers, pre' ++ dR :: suf⟩) := by
              simp [Table.answer, hlookR, hfR]
            have hv : v ∈ rest := hpre v List.mem_cons_self
            refine Or.inl ⟨v, v, [⟨role, aL, v⟩], [⟨role, aL, v⟩],
              ⟨(aL, v) :: sL.answers, pre' ++ dL :: suf⟩, ⟨(aL, v) :: sR.answers, pre' ++ dR :: suf⟩,
              [], [], ⟨rfl, hv⟩,
              by simp [query, Query.sample, ansL], by simp [query, Query.sample, ansR],
              by simp [query, jointStopped, hidden, priv, noRL, ansL],
              by simp [query, jointStopped, hidden, priv, noRR, ansR], Or.inl ?_⟩
            refine ⟨by simp [preInv.sameAnswers], by simp [preInv.samePast],
              by simpa using preInv.exact.answer role ansL,
              ⟨pre', suf, rfl, rfl, hsufLen, fun d hd => hpre d (List.mem_cons_of_mem _ hd), hsuf⟩,
              ?_, ?_, ?_⟩
            · intro c w hc
              by_cases hca : c = aL
              · subst hca; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hc; exact hc ▸ hv
              · simp only [List.lookup, beq_eq_false_iff_ne.mpr hca] at hc
                exact preInv.cacheSub c w hc
            · intro c hc hno
              by_cases hca : c = aL
              · subst hca; exact hLR.symm
              · simp only [List.lookup, beq_eq_false_iff_ne.mpr hca] at hc
                have hbeq : (aL == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hca)
                exact preInv.cacheFixedL c hc (by simpa [prequeryReuse, publicBeforePrivate, ordinary, hbeq] using hno)
            · intro c hc hno
              by_cases hca : c = aL
              · subst hca; exact hRL.symm
              · simp only [List.lookup, beq_eq_false_iff_ne.mpr hca] at hc
                have hbeq : (aL == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hca)
                exact preInv.cacheFixedR c hc (by simpa [prequeryReuse, publicBeforePrivate, ordinary, hbeq] using hno)
  · have hne0 : aL ≠ a₀ := fun h => hnb0 (h ▸ hbadL)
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
      exact Or.inl ⟨vL, vR, [⟨role, aL, vL⟩], [⟨role, aR, vR⟩], nextL, nextR, f', p', ⟨hvEq, hvIn⟩,
        by simp [query, Query.sample, ansL], by simp [query, Query.sample, ansR],
        by simp [query, jointStopped, hidden, priv, noRL, ansL],
        by simp [query, jointStopped, hidden, priv, noRR, ansR],
        Or.inr ⟨a₀, hnb0, by simpa using nextPost⟩⟩

/-- Truncated-node variant of `coupled_priv`. -/
theorem PreOrPostInv.coupled_priv_node
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PreOrPostInv BadAnchor targetLen rest dL dR f p sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (hLR : aR = swapDraw dL dR aL) (hRL : aL = swapDraw dR dL aR)
    (hpreEq : PreDrawInv targetLen rest dL dR sL sR pastL pastR → aL = aR) :
    PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR (StrictNodeRel rest dL dR) f p
      (truncate16 <$> query role aL) (truncate16 <$> query role aR) sL sR pastL pastR := by
  change PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR (StrictNodeRel rest dL dR) f p
    (query role aL >>= fun d => .done (truncate16 d))
    (query role aR >>= fun d => .done (truncate16 d)) sL sR pastL pastR
  apply (inv.coupled_priv releaseL releaseR role priv aL aR hLR hRL hpreEq).bind
  intro vL vR f' p' uL uR npL npR hv inv'
  exact PrePostCoupled.done hv.truncate inv'

/-- `PrePostCoupled` prefix comparability for private prefix + continuation. -/
theorem PrePostCoupled.priv_bind_public_prefix
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest}
    {releaseL releaseR : Disclosure} {R : α → α → Prop}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {pL pR : Query α} {kL kR : α → Query β}
    {sL sR : Table} {pastL pastR : Trace}
    (privL : PrivOnly pL) (privR : PrivOnly pR)
    (hnoHit : ¬ HitsAtFreshLen BadAnchor targetLen (pL >>= kL) sL)
    (coupled : PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR R f p pL pR sL sR pastL pastR)
    (cont : ∀ vL vR f' p' uL uR npL npR,
      R vL vR →
      PreOrPostInv BadAnchor targetLen rest dL dR f' p' uL uR npL npR →
      ¬ HitsAtFreshLen BadAnchor targetLen (kL vL) uL →
      jointPublicQueries releaseL (kL vL) uL npL <+:
        jointPublicQueries releaseR (kR vR) uR npR ∨
      jointPublicQueries releaseR (kR vR) uR npR <+:
        jointPublicQueries releaseL (kL vL) uL npL) :
    jointPublicQueries releaseL (pL >>= kL) sL pastL <+:
      jointPublicQueries releaseR (pR >>= kR) sR pastR ∨
    jointPublicQueries releaseR (pR >>= kR) sR pastR <+:
      jointPublicQueries releaseL (pL >>= kL) sL pastL := by
  have emptyL : jointPublicQueries releaseL pL sL pastL = [] :=
    jointPublicQueries_priv_nil releaseL privL sL pastL
  have emptyR : jointPublicQueries releaseR pR sR pastR = [] :=
    jointPublicQueries_priv_nil releaseR privR sR pastR
  rcases coupled with ⟨vL, vR, trL, trR, midL, midR, f', p', hR, runL, runR, jL, jR, inv'⟩ |
      stopL | stopR | ⟨endL, endR, exhL, exhR⟩ | hbad
  · have hnilL : trL.filter (fun entry => ordinary entry.phase) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he hord
      rw [privOnly_trace_not_ord privL runL e he] at hord
      cases hord
    have hnilR : trR.filter (fun entry => ordinary entry.phase) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he hord
      rw [privOnly_trace_not_ord privR runR e he] at hord
      cases hord
    rw [jointPublicQueries_bind_done releaseL pL kL sL midL pastL trL vL runL jL,
      jointPublicQueries_bind_done releaseR pR kR sR midR pastR trR vR runR jR,
      hnilL, hnilR, List.map_nil, List.nil_append, List.nil_append]
    exact cont vL vR f' p' midL midR (trL.reverse ++ pastL) (trR.reverse ++ pastR) hR inv'
      (fun h => hnoHit (HitsAtFreshLen.bind_right runL h))
  · have notDoneL : ∀ v np, jointStopped releaseL pL sL pastL ≠ .done v np := by
      intro v np hd; rw [hd] at stopL; simp [JointOutcome.isStop] at stopL
    rw [jointPublicQueries_bind_not_done releaseL pL kL sL pastL notDoneL, emptyL]
    exact Or.inl List.nil_prefix
  · have notDoneR : ∀ v np, jointStopped releaseR pR sR pastR ≠ .done v np := by
      intro v np hd; rw [hd] at stopR; simp [JointOutcome.isStop] at stopR
    rw [jointPublicQueries_bind_not_done releaseR pR kR sR pastR notDoneR, emptyR]
    exact Or.inr List.nil_prefix
  · have notDoneL : ∀ v np, jointStopped releaseL pL sL pastL ≠ .done v np := by
      intro v np hd; rw [hd] at exhL; cases exhL
    rw [jointPublicQueries_bind_not_done releaseL pL kL sL pastL notDoneL, emptyL]
    exact Or.inl List.nil_prefix
  · exact False.elim (hnoHit (HitsAtFreshLen.bind_left hbad))

private theorem PreOrPostInv.ordOnly_public_prefix_step
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {q : Query α} {sL sR : Table} {pastL pastR : Trace}
    (inv : PreOrPostInv BadAnchor targetLen rest dL dR f p sL sR pastL pastR)
    (ordOnly : OrdOnly q)
    (releaseL releaseR : Disclosure)
    (hnoHit : ¬ HitsAtFreshLen BadAnchor targetLen q sL)
    (unreleased : ∀ a₀ uL uR pL pR,
      ¬ BadAnchor a₀ →
      PostDrawInv rest a₀ dL dR f p uL uR pL pR →
      (∀ a ∈ f, uL.answers.lookup a ≠ none → releaseL pL a = false) ∧
      (∀ a ∈ f, uR.answers.lookup a ≠ none → releaseR pR a = false)) :
    jointPublicQueries releaseL q sL pastL <+:
      jointPublicQueries releaseR q sR pastR ∨
    jointPublicQueries releaseR q sR pastR <+:
      jointPublicQueries releaseL q sL pastL := by
  induction ordOnly generalizing sL sR pastL pastR with
  | done _ => exact Or.inl (List.prefix_refl [])
  | @ask role a next ord _ ih =>
      by_cases hitL : hidden releaseL pastL sL role a = true
      · exact ordinary_prefix_of_left_hit releaseL releaseR role a ord sL sR pastL pastR next next hitL
      · by_cases hitR : hidden releaseR pastR sR role a = true
        · rcases ordinary_prefix_of_left_hit releaseR releaseL role a ord sR sL pastR pastL next next hitR with rl | lr
          · exact Or.inr rl
          · exact Or.inl lr
        · have noHitL : hidden releaseL pastL sL role a = false := Bool.eq_false_iff.mpr hitL
          have noHitR : hidden releaseR pastR sR role a = false := Bool.eq_false_iff.mpr hitR
          have noReuseL : prequeryReuse pastL role a = false := by simp [prequeryReuse, ord]
          have noReuseR : prequeryReuse pastR role a = false := by simp [prequeryReuse, ord]
          rcases inv with preInv | ⟨a₀, hnb0, postInv⟩
          · have hnotZero : sL.answers.lookup a = none → sL.fresh.length ≠ targetLen := by
              intro hlook hlen
              obtain ⟨pre, suf', hfL, _, hsufLen, _, _⟩ := preInv.freshSplit
              cases hfr : sL.fresh with
              | nil => simp [hfr] at hfL
              | cons d' rest' =>
                  apply hnoHit
                  simp only [HitsAtFreshLen, hlook, hfr]
                  exact Or.inl ⟨by simpa [hfr] using hlen, Or.inl ord⟩
            obtain ⟨d, nextL, nextR, ansL, ansR, nextPre⟩ :=
              preInv.ordinary_step role ord a hnotZero
            have hnoHitNext : ¬ HitsAtFreshLen BadAnchor targetLen (next d) nextL := by
              intro hnext
              apply hnoHit
              simp only [HitsAtFreshLen]
              cases hlook : sL.answers.lookup a with
              | some d' =>
                  simp only [Table.answer, hlook, Option.some.injEq, Prod.mk.injEq] at ansL
                  rcases ansL with ⟨rfl, rfl⟩
                  exact hnext
              | none =>
                  cases hfr : sL.fresh with
                  | nil => simp [Table.answer, hlook, hfr] at ansL
                  | cons d' rest' =>
                      simp only [Table.answer, hlook, hfr, Option.some.injEq, Prod.mk.injEq] at ansL
                      rcases ansL with ⟨rfl, rfl⟩
                      exact Or.inr hnext
            simp only [jointPublicQueries, noHitL, noHitR, noReuseL, noReuseR,
              Bool.false_eq_true, ite_false, ansL, ansR, ord, ite_true]
            rcases ih d (Or.inl nextPre) hnoHitNext with lr | rl
            · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, lr⟩)
            · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, rl⟩)
          · have ⟨uL', uR'⟩ := unreleased a₀ sL sR pastL pastR hnb0 postInv
            have away : a ∉ f :=
              postInv.full.sign.outside_of_no_hidden_cached releaseL releaseR uL' uR' role ord a noHitL noHitR
            rcases postInv.ordinary_step role ord a away with
                ⟨noneL, noneR⟩ | ⟨d, nextL, nextR, ansL, ansR, nextPost⟩
            · simp [jointPublicQueries, noHitL, noHitR, noReuseL, noReuseR, noneL, noneR]
            · have hnoHitNext : ¬ HitsAtFreshLen BadAnchor targetLen (next d) nextL := by
                intro hnext
                apply hnoHit
                simp only [HitsAtFreshLen]
                cases hlook : sL.answers.lookup a with
                | some d' =>
                    simp only [Table.answer, hlook, Option.some.injEq, Prod.mk.injEq] at ansL
                    rcases ansL with ⟨rfl, rfl⟩
                    exact hnext
                | none =>
                    cases hfr : sL.fresh with
                    | nil => simp [Table.answer, hlook, hfr] at ansL
                    | cons d' rest' =>
                        simp only [Table.answer, hlook, hfr, Option.some.injEq, Prod.mk.injEq] at ansL
                        rcases ansL with ⟨rfl, rfl⟩
                        exact Or.inr hnext
              simp only [jointPublicQueries, noHitL, noHitR, noReuseL, noReuseR,
                Bool.false_eq_true, ite_false, ansL, ansR, ord, ite_true]
              rcases ih d (Or.inr ⟨a₀, hnb0, nextPost⟩) hnoHitNext with lr | rl
              · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, lr⟩)
              · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, rl⟩)

/-- Whole-interaction public-query prefix comparability under `PreOrPostInv`,
    covering both pre-draw and post-draw execution in a single induction. -/
theorem PreOrPostInv.interact_public_prefix_until_publish
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest}
    (kL kR : StatefulSecretKey)
    (samePk : kL.publicKey = kR.publicKey)
    (sameLayout : kL.layout = kR.layout)
    (b : Budget) (fuel : Nat) (t : Transcript) (prog : Program)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PreOrPostInv BadAnchor targetLen rest dL dR f p sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (hnoHit : ¬ HitsAtFreshLen BadAnchor targetLen (interact kL b fuel t prog) sL)
    (unreleased : ∀ a₀ f' p' uL uR pL pR,
      ¬ BadAnchor a₀ →
      PostDrawInv rest a₀ dL dR f' p' uL uR pL pR →
      (∀ a ∈ f', uL.answers.lookup a ≠ none → releaseL pL a = false) ∧
      (∀ a ∈ f', uR.answers.lookup a ≠ none → releaseR pR a = false))
    (signCoupled : ∀ (req : Request) (counter : Option UInt64)
      (f' : List Bytes) (p' : List (Bytes × Bytes))
      (uL uR : Table) (pL pR : Trace),
      PreOrPostInv BadAnchor targetLen rest dL dR f' p' uL uR pL pR →
      PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR (SigRel dL dR) f' p'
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
  induction fuel generalizing t prog f p sL sR pastL pastR with
  | zero => exact Or.inl (List.prefix_refl [])
  | succ n ih =>
      cases prog with
      | finish x =>
          have hord : OrdOnly (interact kL b (n + 1) t (.finish x)) := by
            simp only [interact]
            exact (ordOnly_verify x.message x.signature x.context kL.publicKey.bytes).bind
              (fun _ => .done _)
          have heq : interact kR b (n + 1) t (.finish x) =
              interact kL b (n + 1) t (.finish x) := by
            simp only [interact, samePk]
          rw [heq]
          exact inv.ordOnly_public_prefix_step hord releaseL releaseR hnoHit
            (fun a₀ uL uR pL pR hnb postInv => unreleased a₀ f p uL uR pL pR hnb postInv)
      | hash bs next =>
          let used := t.direct + Cost.blocks bs.length
          by_cases over : used > b.hash
          · simp only [interact, used, over, ↓reduceIte]
            exact Or.inl (List.prefix_refl _)
          · simp only [interact, used, over, ↓reduceIte] at hnoHit ⊢
            by_cases hitL : hidden releaseL pastL sL .direct bs = true
            · exact ordinary_prefix_of_left_hit releaseL releaseR .direct bs rfl
                sL sR pastL pastR _ _ hitL
            · by_cases hitR : hidden releaseR pastR sR .direct bs = true
              · rcases ordinary_prefix_of_left_hit releaseR releaseL .direct bs rfl
                  sR sL pastR pastL _ _ hitR with rl | lr
                · exact Or.inr rl
                · exact Or.inl lr
              · have noHitL : hidden releaseL pastL sL .direct bs = false := Bool.eq_false_iff.mpr hitL
                have noHitR : hidden releaseR pastR sR .direct bs = false := Bool.eq_false_iff.mpr hitR
                have noReuseL : prequeryReuse pastL .direct bs = false := by simp [prequeryReuse, ordinary]
                have noReuseR : prequeryReuse pastR .direct bs = false := by simp [prequeryReuse, ordinary]
                rcases inv with preInv | ⟨a₀, hnb0, postInv⟩
                · obtain ⟨pre, suf, hfL, _, _, _, _⟩ := preInv.freshSplit
                  have hnotAtZero : sL.answers.lookup bs = none → sL.fresh.length ≠ targetLen := by
                    intro hlook hlen
                    cases hfr : sL.fresh with
                    | nil => simp [hfr] at hfL
                    | cons d' rest' =>
                        apply hnoHit
                        simp only [query, Bind.bind, Query.bind, HitsAtFreshLen, hlook, hfr]
                        exact Or.inl ⟨by simpa [hfr] using hlen, Or.inl rfl⟩
                  obtain ⟨d, nextL, nextR, ansL, ansR, nextPre⟩ :=
                    preInv.ordinary_step .direct rfl bs hnotAtZero
                  have hnoHitNext : ¬ HitsAtFreshLen BadAnchor targetLen
                      (interact kL b n {t with direct := used} (next d)) nextL := by
                    intro hnext
                    apply hnoHit
                    simp only [query, Bind.bind, Query.bind, HitsAtFreshLen]
                    cases hlook : sL.answers.lookup bs with
                    | some d' =>
                        simp only [Table.answer, hlook, Option.some.injEq, Prod.mk.injEq] at ansL
                        rcases ansL with ⟨rfl, rfl⟩
                        exact hnext
                    | none =>
                        cases hfr : sL.fresh with
                        | nil => simp [Table.answer, hlook, hfr] at ansL
                        | cons d' rest' =>
                            simp only [Table.answer, hlook, hfr, Option.some.injEq, Prod.mk.injEq] at ansL
                            rcases ansL with ⟨rfl, rfl⟩
                            exact Or.inr hnext
                  simp only [query, Bind.bind, Query.bind, jointPublicQueries, noHitL, noHitR,
                    noReuseL, noReuseR, Bool.false_eq_true, ite_false, ansL, ansR, ordinary, ite_true]
                  rcases ih (f := []) (p := []) {t with direct := used} (next d) (Or.inl nextPre) hnoHitNext with lr | rl
                  · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, lr⟩)
                  · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, rl⟩)
                · have ⟨uL', uR'⟩ := unreleased a₀ f p sL sR pastL pastR hnb0 postInv
                  have away : bs ∉ f :=
                    postInv.full.sign.outside_of_no_hidden_cached releaseL releaseR uL' uR' .direct rfl bs noHitL noHitR
                  rcases postInv.ordinary_step .direct rfl bs away with
                      ⟨noneL, noneR⟩ | ⟨d, nextL, nextR, ansL, ansR, nextPost⟩
                  · simp [query, Bind.bind, Query.bind, jointPublicQueries, noHitL, noHitR,
                      noReuseL, noReuseR, noneL, noneR]
                  · have hnoHitNext : ¬ HitsAtFreshLen BadAnchor targetLen
                        (interact kL b n {t with direct := used} (next d)) nextL := by
                      intro hnext
                      apply hnoHit
                      simp only [query, Bind.bind, Query.bind, HitsAtFreshLen]
                      cases hlook : sL.answers.lookup bs with
                      | some d' =>
                          simp only [Table.answer, hlook, Option.some.injEq, Prod.mk.injEq] at ansL
                          rcases ansL with ⟨rfl, rfl⟩
                          exact hnext
                      | none =>
                          cases hfr : sL.fresh with
                          | nil => simp [Table.answer, hlook, hfr] at ansL
                          | cons d' rest' =>
                              simp only [Table.answer, hlook, hfr, Option.some.injEq, Prod.mk.injEq] at ansL
                              rcases ansL with ⟨rfl, rfl⟩
                              exact Or.inr hnext
                    simp only [query, Bind.bind, Query.bind, jointPublicQueries, noHitL, noHitR,
                      noReuseL, noReuseR, Bool.false_eq_true, ite_false, ansL, ansR, ordinary, ite_true]
                    rcases ih {t with direct := used} (next d) (Or.inr ⟨a₀, hnb0, nextPost⟩) hnoHitNext with lr | rl
                    · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, lr⟩)
                    · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, rl⟩)
      | sign req next =>
          let res := if req.reserve then Wallet.reserve kL.layout t.wallet else (t.wallet, none)
          let sf := t.stateful + res.2.isSome.toNat
          let sl := t.stateless + res.2.isNone.toNat
          by_cases over : sf > b.stateful || sl > b.stateless
          · simp only [interact, ← sameLayout, res, sf, sl, over, ↓reduceIte]
            exact Or.inl (List.prefix_refl _)
          · simp only [interact, ← sameLayout, res, sf, sl, over, Bool.false_eq_true, ite_false] at hnoHit ⊢
            let pL := Oracle.sign (query .signing) req.message req.context kL (res.2.map (·.counter)) req.randomness
            let pR := Oracle.sign (query .signing) req.message req.context kR (res.2.map (·.counter)) req.randomness
            let updated : Except Error Bytes → Transcript := fun answer =>
              let issued := match answer with
                | .error _ => t.issued
                | .ok sig => ⟨req.context, req.message, sig⟩ :: t.issued
              ⟨issued, res.1, sf, sl, t.direct⟩
            have hsignEq : PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR Eq f p pL pR sL sR pastL pastR := by
              rcases signCoupled req (res.2.map (·.counter)) f p sL sR pastL pastR inv with
                  ⟨vL, vR, trL, trR, nextL, nextR, f', p', hsig, runL, runR, jL, jR, inv'⟩ |
                  stopL | stopR | exh | hbad
              · rcases hsig with rfl | ⟨sigL, sigR, rfl, rfl, hpubL, _⟩
                · exact Or.inl ⟨vL, vL, trL, trR, nextL, nextR, f', p', rfl, runL, runR, jL, jR, inv'⟩
                · exact False.elim (noPublish req (res.2.map (·.counter)) sL sigL trL nextL pastL runL jL hpubL)
              · exact Or.inr (Or.inl stopL)
              · exact Or.inr (Or.inr (Or.inl stopR))
              · exact Or.inr (Or.inr (Or.inr (Or.inl exh)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr hbad)))
            exact PrePostCoupled.priv_bind_public_prefix
              (privOnly_sign req.message req.context kL (res.2.map (·.counter)) req.randomness)
              (privOnly_sign req.message req.context kR (res.2.map (·.counter)) req.randomness)
              hnoHit hsignEq
              (fun vL vR f' p' uL uR npL npR heq inv' hnoHit' => by
                subst heq
                exact ih (updated vL) (next vL) inv' hnoHit')

/-! ### 4. Structured signature-field publication and automatic publish-stopping queries -/

/-- The exact structured 16-byte node fields carried by a decoded SHRINCS signature:
    randomizer + WOTS chains + auth path (stateful), or randomizer + FORS + hypertree (stateless). -/
def sigNodes (wire : Bytes) : List Node :=
  match decodeSignature wire with
  | some (.stateful s) => s.randomizer :: s.chains ++ s.path
  | some (.stateless s) => s.r :: s.fors.val ++ s.ht.val
  | none => []

/-- Structured signature coupling relation: either the serialized signatures are
    identical, or both are `.ok` and publish `truncate16 dL` / `truncate16 dR` in
    their decoded node fields `sigNodes`. -/
def SigFieldRel (dL dR : Digest) (aL aR : Except Error Bytes) : Prop :=
  aL = aR ∨
  ∃ sigL sigR, aL = .ok sigL ∧ aR = .ok sigR ∧
    truncate16 dL ∈ sigNodes sigL ∧ truncate16 dR ∈ sigNodes sigR

/-- Public queries of `interact` collected up to the first joint stop OR the
    first issued signature that publishes `v` in `sigNodes`. -/
def jointPublicQueriesUntilPublish (release : Disclosure) (v : Node)
    (k : StatefulSecretKey) (b : Budget) :
    (fuel : Nat) → Transcript → Program → Table → Trace → List Bytes
  | 0, _, _, _, _ => []
  | n + 1, t, .finish x, s, past =>
      jointPublicQueries release (interact k b (n + 1) t (.finish x)) s past
  | n + 1, t, .hash bs next, s, past =>
      let used := t.direct + Cost.blocks bs.length
      if used > b.hash then []
      else if hidden release past s .direct bs then [bs]
      else if prequeryReuse past .direct bs then []
      else match s.answer bs with
        | none => []
        | some (d, nextS) =>
            bs :: jointPublicQueriesUntilPublish release v k b n
              {t with direct := used} (next d) nextS (⟨.direct, bs, d⟩ :: past)
  | n + 1, t, .sign req next, s, past =>
      let res := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet, none)
      let sf := t.stateful + res.2.isSome.toNat
      let sl := t.stateless + res.2.isNone.toNat
      if sf > b.stateful || sl > b.stateless then []
      else
        let p := Oracle.sign (query .signing) req.message req.context k (res.2.map (·.counter)) req.randomness
        match p.sample s with
        | none => []
        | some (ans, tr, nextS) =>
            match jointStopped release p s past with
            | .done _ _ =>
                match ans with
                | .ok sig =>
                    if decide (v ∈ sigNodes sig) then []
                    else
                      let issued := ⟨req.context, req.message, sig⟩ :: t.issued
                      jointPublicQueriesUntilPublish release v k b n
                        ⟨issued, res.1, sf, sl, t.direct⟩ (next ans) nextS (tr.reverse ++ past)
                | .error _ =>
                    jointPublicQueriesUntilPublish release v k b n
                      ⟨t.issued, res.1, sf, sl, t.direct⟩ (next ans) nextS (tr.reverse ++ past)
            | _ => []

private theorem jointStopped_done_sample (release : Disclosure) :
    ∀ {α : Type} (p : Query α) (s : Table) (past : Trace) (ans ans' : α) (tr np : Trace) (nextS : Table),
      p.sample s = some (ans, tr, nextS) →
      jointStopped release p s past = .done ans' np →
      ans' = ans ∧ np = tr.reverse ++ past
  | _, .done v, s, past, ans, ans', tr, np, nextS, hsam, hj => by
      simp only [Query.sample, Option.some.injEq, Prod.mk.injEq] at hsam
      simp only [jointStopped, JointOutcome.done.injEq] at hj
      rcases hsam with ⟨rfl, rfl, rfl⟩
      rcases hj with ⟨rfl, rfl⟩
      exact ⟨rfl, by simp⟩
  | _, .ask role a next, s, past, ans, ans', tr, np, nextS, hsam, hj => by
      simp only [Query.sample] at hsam
      simp only [jointStopped] at hj
      cases hhid : hidden release past s role a with
      | true => simp [hhid] at hj
      | false =>
          cases hre : prequeryReuse past role a with
          | true => simp [hhid, hre] at hj
          | false =>
              cases hans : s.answer a with
              | none => simp [hans] at hsam
              | some pair =>
                  rcases pair with ⟨d, mid⟩
                  simp only [hans, Bind.bind, Option.bind] at hsam
                  cases htail : (next d).sample mid with
                  | none => simp [htail] at hsam
                  | some res =>
                      rcases res with ⟨ans'', restTr, lastS⟩
                      simp only [htail, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hsam
                      rcases hsam with ⟨rfl, rfl, rfl⟩
                      simp only [hhid, hre, hans, Bool.false_eq_true, ↓reduceIte] at hj
                      have ⟨h1, h2⟩ := jointStopped_done_sample release (next d) mid (⟨role, a, d⟩ :: past)
                        ans'' ans' restTr np lastS htail hj
                      exact ⟨h1, by simpa [List.append_assoc] using h2⟩

/-- `jointPublicQueriesUntilPublish` is always a prefix of `jointPublicQueries`
    on `interact`. -/
theorem jointPublicQueriesUntilPublish_prefix
    (release : Disclosure) (v : Node) (k : StatefulSecretKey) (b : Budget) :
    ∀ (fuel : Nat) (t : Transcript) (prog : Program) (s : Table) (past : Trace),
      jointPublicQueriesUntilPublish release v k b fuel t prog s past <+:
        jointPublicQueries release (interact k b fuel t prog) s past
  | 0, _, _, _, _ => List.nil_prefix
  | n + 1, t, .finish x, s, past => List.prefix_refl _
  | n + 1, t, .hash bs next, s, past => by
      simp only [jointPublicQueriesUntilPublish, interact]
      let used := t.direct + Cost.blocks bs.length
      by_cases over : used > b.hash
      · simp [used, over]
      · simp only [used, over, ↓reduceIte]
        by_cases hit : hidden release past s .direct bs = true
        · simp [query, Bind.bind, Query.bind, jointPublicQueries, hit]
        · have noHit : hidden release past s .direct bs = false := Bool.eq_false_iff.mpr hit
          have noRe : prequeryReuse past .direct bs = false := by simp [prequeryReuse, ordinary]
          simp only [noHit, noRe, Bool.false_eq_true, ↓reduceIte]
          cases hans : s.answer bs with
          | none => simp [query, Bind.bind, Query.bind, jointPublicQueries, noHit, noRe, hans]
          | some pair =>
              rcases pair with ⟨d, nextS⟩
              simp only [query, Bind.bind, Query.bind, jointPublicQueries, noHit, noRe, hans,
                Bool.false_eq_true, ↓reduceIte, ordinary]
              exact List.cons_prefix_cons.mpr ⟨rfl, jointPublicQueriesUntilPublish_prefix release v k b n
                {t with direct := used} (next d) nextS (⟨.direct, bs, d⟩ :: past)⟩
  | n + 1, t, .sign req next, s, past => by
      simp only [jointPublicQueriesUntilPublish, interact]
      let res := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet, none)
      let sf := t.stateful + res.2.isSome.toNat
      let sl := t.stateless + res.2.isNone.toNat
      by_cases over : sf > b.stateful || sl > b.stateless
      · simp [res, sf, sl, over]
      · simp only [res, sf, sl, over, Bool.false_eq_true, ↓reduceIte]
        let p := Oracle.sign (query .signing) req.message req.context k (res.2.map (·.counter)) req.randomness
        cases hsam : p.sample s with
        | none => exact List.nil_prefix
        | some triple =>
            rcases triple with ⟨ans, tr, nextS⟩
            cases hj : jointStopped release p s past with
            | done ans' np =>
                have ⟨h1, h2⟩ := jointStopped_done_sample release p s past ans ans' tr np nextS hsam hj
                subst h1; subst h2
                have hpriv := privOnly_sign req.message req.context k (res.2.map (·.counter)) req.randomness
                have hnil : tr.filter (fun entry => ordinary entry.phase) = [] := by
                  apply List.filter_eq_nil_iff.mpr
                  intro e he hord
                  rw [privOnly_trace_not_ord hpriv hsam e he] at hord
                  cases hord
                rw [jointPublicQueries_bind_done release p _ s nextS past tr ans' hsam hj,
                  hnil, List.map_nil, List.nil_append]
                cases ans' with
                | error e =>
                    exact jointPublicQueriesUntilPublish_prefix release v k b n
                      ⟨t.issued, res.1, sf, sl, t.direct⟩ (next (.error e)) nextS (tr.reverse ++ past)
                | ok sig =>
                    by_cases hpub : v ∈ sigNodes sig
                    · simp [hpub]
                    · simp only [decide_eq_false hpub, Bool.false_eq_true, ↓reduceIte]
                      exact jointPublicQueriesUntilPublish_prefix release v k b n
                        ⟨⟨req.context, req.message, sig⟩ :: t.issued, res.1, sf, sl, t.direct⟩
                        (next (.ok sig)) nextS (tr.reverse ++ past)
            | hiddenHit _ _ _ => exact List.nil_prefix
            | prequeryReuse _ _ _ => exact List.nil_prefix
            | exhausted _ => exact List.nil_prefix

/-- Automatic whole-interaction prefix comparability for `jointPublicQueriesUntilPublish`:
    ZERO `noPublish` premise and ZERO `noOrdAtZero` premise! -/
theorem PreOrPostInv.interact_public_prefix_until_publish_auto
    {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {rest : List Digest} {dL dR : Digest}
    (kL kR : StatefulSecretKey)
    (samePk : kL.publicKey = kR.publicKey)
    (sameLayout : kL.layout = kR.layout)
    (b : Budget) (fuel : Nat) (t : Transcript) (prog : Program)
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PreOrPostInv BadAnchor targetLen rest dL dR f p sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (hnoHit : ¬ HitsAtFreshLen BadAnchor targetLen (interact kL b fuel t prog) sL)
    (unreleased : ∀ a₀ f' p' uL uR pL pR,
      ¬ BadAnchor a₀ →
      PostDrawInv rest a₀ dL dR f' p' uL uR pL pR →
      (∀ a ∈ f', uL.answers.lookup a ≠ none → releaseL pL a = false) ∧
      (∀ a ∈ f', uR.answers.lookup a ≠ none → releaseR pR a = false))
    (signCoupled : ∀ (req : Request) (counter : Option UInt64)
      (f' : List Bytes) (p' : List (Bytes × Bytes))
      (uL uR : Table) (pL pR : Trace),
      PreOrPostInv BadAnchor targetLen rest dL dR f' p' uL uR pL pR →
      PrePostCoupled BadAnchor targetLen rest dL dR releaseL releaseR (SigFieldRel dL dR) f' p'
        (Oracle.sign (query .signing) req.message req.context kL counter req.randomness)
        (Oracle.sign (query .signing) req.message req.context kR counter req.randomness)
        uL uR pL pR) :
    jointPublicQueriesUntilPublish releaseL (truncate16 dL) kL b fuel t prog sL pastL <+:
      jointPublicQueriesUntilPublish releaseR (truncate16 dR) kR b fuel t prog sR pastR ∨
    jointPublicQueriesUntilPublish releaseR (truncate16 dR) kR b fuel t prog sR pastR <+:
      jointPublicQueriesUntilPublish releaseL (truncate16 dL) kL b fuel t prog sL pastL := by
  induction fuel generalizing t prog f p sL sR pastL pastR with
  | zero => exact Or.inl (List.prefix_refl [])
  | succ n ih =>
      cases prog with
      | finish x =>
          simp only [jointPublicQueriesUntilPublish]
          have hord : OrdOnly (interact kL b (n + 1) t (.finish x)) := by
            simp only [interact]
            exact (ordOnly_verify x.message x.signature x.context kL.publicKey.bytes).bind
              (fun _ => .done _)
          have heq : interact kR b (n + 1) t (.finish x) =
              interact kL b (n + 1) t (.finish x) := by
            simp only [interact, samePk]
          rw [heq]
          exact inv.ordOnly_public_prefix_step hord releaseL releaseR hnoHit
            (fun a₀ uL uR pL pR hnb postInv => unreleased a₀ f p uL uR pL pR hnb postInv)
      | hash bs next =>
          let used := t.direct + Cost.blocks bs.length
          by_cases over : used > b.hash
          · simp only [jointPublicQueriesUntilPublish, used, over, ↓reduceIte]
            exact Or.inl (List.prefix_refl _)
          · simp only [interact, used, over, ↓reduceIte] at hnoHit
            simp only [jointPublicQueriesUntilPublish, used, over, ↓reduceIte]
            by_cases hitL : hidden releaseL pastL sL .direct bs = true
            · by_cases hitR : hidden releaseR pastR sR .direct bs = true
              · simp [hitL, hitR]
              · have noHitR : hidden releaseR pastR sR .direct bs = false := Bool.eq_false_iff.mpr hitR
                have noReR : prequeryReuse pastR .direct bs = false := by simp [prequeryReuse, ordinary]
                simp only [hitL, ↓reduceIte, noHitR, noReR, Bool.false_eq_true]
                cases sR.answer bs with
                | none => exact Or.inr List.nil_prefix
                | some pair => exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
            · by_cases hitR : hidden releaseR pastR sR .direct bs = true
              · have noHitL : hidden releaseL pastL sL .direct bs = false := Bool.eq_false_iff.mpr hitL
                have noReL : prequeryReuse pastL .direct bs = false := by simp [prequeryReuse, ordinary]
                simp only [hitR, ↓reduceIte, noHitL, noReL, Bool.false_eq_true]
                cases sL.answer bs with
                | none => exact Or.inl List.nil_prefix
                | some pair => exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
              · have noHitL : hidden releaseL pastL sL .direct bs = false := Bool.eq_false_iff.mpr hitL
                have noHitR : hidden releaseR pastR sR .direct bs = false := Bool.eq_false_iff.mpr hitR
                have noReuseL : prequeryReuse pastL .direct bs = false := by simp [prequeryReuse, ordinary]
                have noReuseR : prequeryReuse pastR .direct bs = false := by simp [prequeryReuse, ordinary]
                rcases inv with preInv | ⟨a₀, hnb0, postInv⟩
                · obtain ⟨pre, suf, hfL, _, _, _, _⟩ := preInv.freshSplit
                  have hnotAtZero : sL.answers.lookup bs = none → sL.fresh.length ≠ targetLen := by
                    intro hlook hlen
                    cases hfr : sL.fresh with
                    | nil => simp [hfr] at hfL
                    | cons d' rest' =>
                        apply hnoHit
                        simp only [query, Bind.bind, Query.bind, HitsAtFreshLen, hlook, hfr]
                        exact Or.inl ⟨by simpa [hfr] using hlen, Or.inl rfl⟩
                  obtain ⟨d, nextL, nextR, ansL, ansR, nextPre⟩ :=
                    preInv.ordinary_step .direct rfl bs hnotAtZero
                  have hnoHitNext : ¬ HitsAtFreshLen BadAnchor targetLen
                      (interact kL b n {t with direct := used} (next d)) nextL := by
                    intro hnext
                    apply hnoHit
                    simp only [query, Bind.bind, Query.bind, HitsAtFreshLen]
                    cases hlook : sL.answers.lookup bs with
                    | some d' =>
                        simp only [Table.answer, hlook, Option.some.injEq, Prod.mk.injEq] at ansL
                        rcases ansL with ⟨rfl, rfl⟩
                        exact hnext
                    | none =>
                        cases hfr : sL.fresh with
                        | nil => simp [Table.answer, hlook, hfr] at ansL
                        | cons d' rest' =>
                            simp only [Table.answer, hlook, hfr, Option.some.injEq, Prod.mk.injEq] at ansL
                            rcases ansL with ⟨rfl, rfl⟩
                            exact Or.inr hnext
                  simp only [noHitL, noHitR, noReuseL, noReuseR, Bool.false_eq_true, ↓reduceIte, ansL, ansR]
                  rcases ih (f := []) (p := []) {t with direct := used} (next d) (Or.inl nextPre) hnoHitNext with lr | rl
                  · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, lr⟩)
                  · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, rl⟩)
                · have ⟨uL', uR'⟩ := unreleased a₀ f p sL sR pastL pastR hnb0 postInv
                  have away : bs ∉ f :=
                    postInv.full.sign.outside_of_no_hidden_cached releaseL releaseR uL' uR' .direct rfl bs noHitL noHitR
                  rcases postInv.ordinary_step .direct rfl bs away with
                      ⟨noneL, noneR⟩ | ⟨d, nextL, nextR, ansL, ansR, nextPost⟩
                  · simp [noHitL, noHitR, noReuseL, noReuseR, noneL, noneR]
                  · have hnoHitNext : ¬ HitsAtFreshLen BadAnchor targetLen
                        (interact kL b n {t with direct := used} (next d)) nextL := by
                      intro hnext
                      apply hnoHit
                      simp only [query, Bind.bind, Query.bind, HitsAtFreshLen]
                      cases hlook : sL.answers.lookup bs with
                      | some d' =>
                          simp only [Table.answer, hlook, Option.some.injEq, Prod.mk.injEq] at ansL
                          rcases ansL with ⟨rfl, rfl⟩
                          exact hnext
                      | none =>
                          cases hfr : sL.fresh with
                          | nil => simp [Table.answer, hlook, hfr] at ansL
                          | cons d' rest' =>
                              simp only [Table.answer, hlook, hfr, Option.some.injEq, Prod.mk.injEq] at ansL
                              rcases ansL with ⟨rfl, rfl⟩
                              exact Or.inr hnext
                    simp only [noHitL, noHitR, noReuseL, noReuseR, Bool.false_eq_true, ↓reduceIte, ansL, ansR]
                    rcases ih {t with direct := used} (next d) (Or.inr ⟨a₀, hnb0, nextPost⟩) hnoHitNext with lr | rl
                    · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, lr⟩)
                    · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, rl⟩)
      | sign req next =>
          let res := if req.reserve then Wallet.reserve kL.layout t.wallet else (t.wallet, none)
          let sf := t.stateful + res.2.isSome.toNat
          let sl := t.stateless + res.2.isNone.toNat
          by_cases over : sf > b.stateful || sl > b.stateless
          · simp only [jointPublicQueriesUntilPublish, ← sameLayout, res, sf, sl, over, ↓reduceIte]
            exact Or.inl (List.prefix_refl _)
          · simp only [interact, res, sf, sl, over, Bool.false_eq_true, ↓reduceIte] at hnoHit
            simp only [jointPublicQueriesUntilPublish, ← sameLayout, res, sf, sl, over, Bool.false_eq_true, ↓reduceIte]
            rcases signCoupled req (res.2.map (·.counter)) f p sL sR pastL pastR inv with
                ⟨vL, vR, trL, trR, nextL, nextR, f', p', hsig, runL, runR, jL, jR, inv'⟩ |
                stopL | stopR | ⟨endL, endR, exhL, exhR⟩ | hbad
            · rw [runL, runR, jL, jR]
              rcases hsig with rfl | ⟨sigL, sigR, rfl, rfl, hpubL, hpubR⟩
              · cases vL with
                | error e =>
                    exact ih ⟨t.issued, res.1, sf, sl, t.direct⟩ (next (.error e)) inv'
                      (fun h => hnoHit (HitsAtFreshLen.bind_right runL h))
                | ok sig =>
                    by_cases hpubL : truncate16 dL ∈ sigNodes sig
                    · simp [hpubL]
                    · by_cases hpubR : truncate16 dR ∈ sigNodes sig
                      · simp [hpubL, hpubR]
                      · simp only [decide_eq_false hpubL, decide_eq_false hpubR, Bool.false_eq_true, ↓reduceIte]
                        exact ih ⟨⟨req.context, req.message, sig⟩ :: t.issued, res.1, sf, sl, t.direct⟩
                          (next (.ok sig)) inv' (fun h => hnoHit (HitsAtFreshLen.bind_right runL h))
              · simp [hpubL, hpubR]
            · cases hjL : jointStopped releaseL
                  (Oracle.sign (query .signing) req.message req.context kL (res.2.map (·.counter)) req.randomness)
                  sL pastL with
              | done _ _ => rw [hjL] at stopL; simp [JointOutcome.isStop] at stopL
              | _ =>
                  cases (Oracle.sign (query .signing) req.message req.context kL (res.2.map (·.counter)) req.randomness).sample sL with
                  | none => exact Or.inl List.nil_prefix
                  | some triple => rcases triple with ⟨_, _, _⟩; exact Or.inl List.nil_prefix
            · cases hjR : jointStopped releaseR
                  (Oracle.sign (query .signing) req.message req.context kR (res.2.map (·.counter)) req.randomness)
                  sR pastR with
              | done _ _ => rw [hjR] at stopR; simp [JointOutcome.isStop] at stopR
              | _ =>
                  cases (Oracle.sign (query .signing) req.message req.context kR (res.2.map (·.counter)) req.randomness).sample sR with
                  | none => exact Or.inr List.nil_prefix
                  | some triple => rcases triple with ⟨_, _, _⟩; exact Or.inr List.nil_prefix
            · cases (Oracle.sign (query .signing) req.message req.context kL (res.2.map (·.counter)) req.randomness).sample sL with
              | none => exact Or.inl List.nil_prefix
              | some triple => rcases triple with ⟨_, _, _⟩; rw [exhL]; exact Or.inl (by dsimp only; exact List.nil_prefix)
            · exact False.elim (hnoHit (HitsAtFreshLen.bind_left hbad))

end Shrincs.Security.ROM.FirstHidden
