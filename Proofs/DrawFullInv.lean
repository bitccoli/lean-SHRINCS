import Proofs.DrawSwap
import Proofs.DrawKeygenInit

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Combined single-draw coupling invariant: `DrawSignInv` paired with the
    3-clause `swapDraw` closure invariant `DrawClosed` and anchor invariance. -/
structure DrawFullInv (a₀ : Bytes) (dL dR : Digest)
    (forbidden : List Bytes) (pairs : List (Bytes × Bytes))
    (sL sR : Table) (pastL pastR : Trace) : Prop where
  sign : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR
  closed : DrawClosed a₀ dL dR forbidden pairs sL sR pastL pastR
  anchorFixL : swapDraw dL dR a₀ = a₀
  anchorFixR : swapDraw dR dL a₀ = a₀
  forbSwapL : ∀ x ∈ forbidden, sL.answers.lookup x ≠ none → x = a₀ ∨ swapDraw dL dR x ≠ x
  forbSwapR : ∀ x ∈ forbidden, sR.answers.lookup x ≠ none → x = a₀ ∨ swapDraw dR dL x ≠ x

private theorem lookup_after_answer_ne {s next : Table} {a x : Bytes} {d : Digest}
    (hans : s.answer a = some (d, next)) (hne : x ≠ a) :
    next.answers.lookup x = s.answers.lookup x := by
  unfold Table.answer at hans
  cases hl : s.answers.lookup a with
  | some d' =>
      simp only [hl, Option.some.injEq, Prod.mk.injEq] at hans
      rw [← hans.2]
  | none =>
      cases hf : s.fresh with
      | nil => simp [hl, hf] at hans
      | cons d' rest' =>
          simp only [hl, hf, Option.some.injEq, Prod.mk.injEq] at hans
          rw [← hans.2]
          simp [List.lookup, beq_eq_false_iff_ne.mpr hne]

/-- Ordinary query step preserving `DrawFullInv`. -/
theorem DrawFullInv.ordinary_step
    {a₀ : Bytes} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawFullInv a₀ dL dR f p sL sR pastL pastR)
    (role : Phase) (hord : ordinary role = true) (a : Bytes) (away : a ∉ f) :
    (sL.answer a = none ∧ sR.answer a = none) ∨
    ∃ (d : Digest) (nextL nextR : Table),
      sL.answer a = some (d, nextL) ∧
      sR.answer a = some (d, nextR) ∧
      DrawFullInv a₀ dL dR f p nextL nextR (⟨role, a, d⟩ :: pastL) (⟨role, a, d⟩ :: pastR) := by
  rcases inv.sign.ordinary_step role hord a away with hnone | ⟨d, nextL, nextR, ansL, ansR, nextSign⟩
  · exact Or.inl hnone
  · exact Or.inr ⟨d, nextL, nextR, ansL, ansR,
      ⟨nextSign, inv.closed.ordinary_step inv.sign role hord a d ansL ansR,
        inv.anchorFixL, inv.anchorFixR,
        fun x hx hlook => inv.forbSwapL x hx (by
          rwa [lookup_after_answer_ne ansL (fun h => away (h ▸ hx))] at hlook),
        fun x hx hlook => inv.forbSwapR x hx (by
          rwa [lookup_after_answer_ne ansR (fun h => away (h ▸ hx))] at hlook)⟩⟩

/-- Unified private query step preserving `DrawFullInv`: requires only that
    `(aL, aR)` are mutual `swapDraw` images and neither side has triggered
    `prequeryReuse`. Returns `DigestRel dL dR` (and `Eq` whenever `aL ≠ a₀ ∨ aR ≠ a₀`). -/
theorem DrawFullInv.private_step
    {a₀ : Bytes} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawFullInv a₀ dL dR f p sL sR pastL pastR)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (hLR : aR = swapDraw dL dR aL) (hRL : aL = swapDraw dR dL aR)
    (noL : prequeryReuse pastL .signing aL = false)
    (noR : prequeryReuse pastR .signing aR = false) :
    (sL.answer aL = none ∧ sR.answer aR = none) ∨
    ∃ (vL vR : Digest) (nextL nextR : Table) (f' : List Bytes) (p' : List (Bytes × Bytes)),
      DigestRel dL dR vL vR ∧
      ((aL ≠ a₀ ∨ aR ≠ a₀) → vL = vR) ∧
      sL.answer aL = some (vL, nextL) ∧
      sR.answer aR = some (vR, nextR) ∧
      DrawFullInv a₀ dL dR f' p' nextL nextR (⟨role, aL, vL⟩ :: pastL) (⟨role, aR, vR⟩ :: pastR) := by
  rcases inv.closed.queryStep hLR hRL noL noR with ⟨rfl, away⟩ | ⟨rfl, rfl⟩ | hmem | ⟨missL, missR⟩
  · rcases inv.sign.private_common_step role priv aL away with
        hnone | ⟨d, nextL, nextR, ansL, ansR, nextSign⟩
    · exact Or.inl hnone
    · exact Or.inr ⟨d, d, nextL, nextR, f, p, Or.inl rfl, fun _ => rfl, ansL, ansR,
        ⟨nextSign, inv.closed.private_common_step role aL d hLR.symm hRL.symm ansL ansR,
          inv.anchorFixL, inv.anchorFixR,
          fun x hx hlook => inv.forbSwapL x hx (by
            rwa [lookup_after_answer_ne ansL (fun h => away (h ▸ hx))] at hlook),
          fun x hx hlook => inv.forbSwapR x hx (by
            rwa [lookup_after_answer_ne ansR (fun h => away (h ▸ hx))] at hlook)⟩⟩
  · obtain ⟨ansL, ansR, nextSign⟩ := inv.sign.private_anchor_step role priv
    exact Or.inr ⟨dL, dR, sL, sR, f, p, Or.inr ⟨rfl, rfl⟩,
      fun h => by rcases h with h | h <;> exact absurd rfl h, ansL, ansR,
      ⟨nextSign, inv.closed.private_anchor_step role inv.anchorFixL inv.anchorFixR,
        inv.anchorFixL, inv.anchorFixR, inv.forbSwapL, inv.forbSwapR⟩⟩
  · obtain ⟨d, ansL, ansR, nextSign⟩ := inv.sign.private_paired_cached_step role priv aL aR hmem
    exact Or.inr ⟨d, d, sL, sR, f, p, Or.inl rfl, fun _ => rfl, ansL, ansR,
      ⟨nextSign, inv.closed.private_paired_cached_step role aL aR d hmem,
        inv.anchorFixL, inv.anchorFixR, inv.forbSwapL, inv.forbSwapR⟩⟩
  · by_cases heq : aL = aR
    · subst heq
      have away : aL ∉ f := fun hm => by
        rcases inv.sign.forbCached aL hm with cL | cR
        · simp [missL] at cL
        · simp [missR] at cR
      rcases inv.sign.private_common_step role priv aL away with
          hnone | ⟨d, nextL, nextR, ansL, ansR, nextSign⟩
      · exact Or.inl hnone
      · exact Or.inr ⟨d, d, nextL, nextR, f, p, Or.inl rfl, fun _ => rfl, ansL, ansR,
          ⟨nextSign, inv.closed.private_common_step role aL d hLR.symm hRL.symm ansL ansR,
            inv.anchorFixL, inv.anchorFixR,
            fun x hx hlook => inv.forbSwapL x hx (by
              rwa [lookup_after_answer_ne ansL (fun h => away (h ▸ hx))] at hlook),
            fun x hx hlook => inv.forbSwapR x hx (by
              rwa [lookup_after_answer_ne ansR (fun h => away (h ▸ hx))] at hlook)⟩⟩
    · rcases inv.sign.private_paired_fresh_step role priv aL aR missL missR with
          hnone | ⟨d, nextL, nextR, ansL, ansR, nextSign⟩
      · exact Or.inl hnone
      · refine Or.inr ⟨d, d, nextL, nextR, aL :: aR :: f, (aL, aR) :: p, Or.inl rfl, fun _ => rfl,
          ansL, ansR,
          ⟨nextSign, inv.closed.private_paired_fresh_step role aL aR d hLR hRL ansL ansR,
            inv.anchorFixL, inv.anchorFixR, ?_, ?_⟩⟩
        · intro x hx hlook
          by_cases hxaL : x = aL
          · subst hxaL; exact Or.inr (by rw [← hLR]; exact Ne.symm heq)
          · have hlook' : sL.answers.lookup x ≠ none := by
              rwa [lookup_after_answer_ne ansL hxaL] at hlook
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | hxf
            · exact absurd rfl hxaL
            · by_cases haRf : x ∈ f
              · exact inv.forbSwapL x haRf hlook'
              · have hsame := inv.sign.rel.away.lookup x haRf
                rw [missR] at hsame
                exact absurd hsame hlook'
            · exact inv.forbSwapL x hxf hlook'
        · intro x hx hlook
          by_cases hxaR : x = aR
          · subst hxaR; exact Or.inr (by rw [← hRL]; exact heq)
          · have hlook' : sR.answers.lookup x ≠ none := by
              rwa [lookup_after_answer_ne ansR hxaR] at hlook
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | hxf
            · by_cases haLf : x ∈ f
              · exact inv.forbSwapR x haLf hlook'
              · have hsame := inv.sign.rel.away.lookup x haLf
                rw [missL] at hsame
                exact absurd hsame.symm hlook'
            · exact absurd rfl hxaR
            · exact inv.forbSwapR x hxf hlook'

/-- Initialize `DrawFullInv` right after a fresh private draw `a₀` on a shared
    pre-draw table `⟨answers, _⟩`, given that every previously cached private-first
    input is fixed by `swapDraw dL dR` and `swapDraw dR dL`. -/
theorem DrawFullInv.init_at_draw
    {a₀ : Bytes} {answers : List (Bytes × Digest)} {past : Trace}
    {dL dR : Digest} {rest : List Digest} {role : Phase}
    (priv : ordinary role = false)
    (miss : answers.lookup a₀ = none)
    (exact : CacheTraceExact ⟨answers, dL :: rest⟩ past)
    (hfixL : swapDraw dL dR a₀ = a₀)
    (hfixR : swapDraw dR dL a₀ = a₀)
    (hprevL : ∀ c, answers.lookup c ≠ none → prequeryReuse past .signing c = false →
      swapDraw dL dR c = c)
    (hprevR : ∀ c, answers.lookup c ≠ none → prequeryReuse past .signing c = false →
      swapDraw dR dL c = c) :
    DrawFullInv a₀ dL dR [a₀] []
      ⟨(a₀, dL) :: answers, rest⟩ ⟨(a₀, dR) :: answers, rest⟩
      (⟨role, a₀, dL⟩ :: past) (⟨role, a₀, dR⟩ :: past) := by
  refine ⟨DrawSignInv.init_at_draw priv miss exact (fun e he _ => exact.traceCached e he), ?_, hfixL, hfixR,
    fun x hx _ => Or.inl (by simpa using hx), fun x hx _ => Or.inl (by simpa using hx)⟩
  refine ⟨fun _ _ h => by simp at h, fun x hx => Or.inl (by simpa using hx), ?_, ?_⟩
  · intro c hlook hno hne
    by_cases hca : c = a₀
    · subst hca; exact absurd hfixL hne
    · have hlook' : answers.lookup c ≠ none := by
        simpa [List.lookup, beq_eq_false_iff_ne.mpr hca] using hlook
      have hno' : prequeryReuse past .signing c = false := by
        have hbeq : (a₀ == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hca)
        simpa [prequeryReuse, publicBeforePrivate, ordinary, hbeq] using hno
      exact absurd (hprevL c hlook' hno') hne
  · intro c hlook hno hne
    by_cases hca : c = a₀
    · subst hca; exact absurd hfixR hne
    · have hlook' : answers.lookup c ≠ none := by
        simpa [List.lookup, beq_eq_false_iff_ne.mpr hca] using hlook
      have hno' : prequeryReuse past .signing c = false := by
        have hbeq : (a₀ == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hca)
        simpa [prequeryReuse, publicBeforePrivate, ordinary, hbeq] using hno
      exact absurd (hprevR c hlook' hno') hne

/-- `DrawFullInv` coupling relation for a pair of private-only query programs
    `(pL, pR)`, parameterized by a postcondition `R`. -/
def FullCoupled (a₀ : Bytes) (dL dR : Digest)
    (releaseL releaseR : Disclosure) (R : α → α → Prop)
    (_forbidden : List Bytes) (_pairs : List (Bytes × Bytes))
    (pL pR : Query α) (sL sR : Table) (pastL pastR : Trace) : Prop :=
  (∃ vL vR trL trR nextL nextR forbidden' pairs',
    R vL vR ∧
    pL.sample sL = some (vL, trL, nextL) ∧
    pR.sample sR = some (vR, trR, nextR) ∧
    jointStopped releaseL pL sL pastL = .done vL (trL.reverse ++ pastL) ∧
    jointStopped releaseR pR sR pastR = .done vR (trR.reverse ++ pastR) ∧
    DrawFullInv a₀ dL dR forbidden' pairs' nextL nextR (trL.reverse ++ pastL) (trR.reverse ++ pastR)) ∨
  (jointStopped releaseL pL sL pastL).isStop = true ∨
  (jointStopped releaseR pR sR pastR).isStop = true ∨
  (∃ endL endR,
    jointStopped releaseL pL sL pastL = .exhausted endL ∧
    jointStopped releaseR pR sR pastR = .exhausted endR)

theorem FullCoupled.to_drawCoupled
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure} {R : α → α → Prop}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {pL pR : Query α} {sL sR : Table} {pastL pastR : Trace}
    (h : FullCoupled a₀ dL dR releaseL releaseR R f p pL pR sL sR pastL pastR) :
    DrawCoupled a₀ dL dR releaseL releaseR R f p pL pR sL sR pastL pastR := by
  rcases h with ⟨vL, vR, trL, trR, nextL, nextR, f', p', hR, rL, rR, jL, jR, inv'⟩ | s1 | s2 | ex
  · exact Or.inl ⟨vL, vR, trL, trR, nextL, nextR, f', p', hR, rL, rR, jL, jR, inv'.sign⟩
  · exact Or.inr (Or.inl s1)
  · exact Or.inr (Or.inr (Or.inl s2))
  · exact Or.inr (Or.inr (Or.inr ex))

theorem FullCoupled.done
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure} {R : α → α → Prop}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {vL vR : α} {sL sR : Table} {pastL pastR : Trace}
    (hR : R vL vR) (inv : DrawFullInv a₀ dL dR f p sL sR pastL pastR) :
    FullCoupled a₀ dL dR releaseL releaseR R f p (.done vL) (.done vR) sL sR pastL pastR :=
  Or.inl ⟨vL, vR, [], [], sL, sR, f, p, hR, rfl, rfl, rfl, rfl, by simpa using inv⟩

theorem FullCoupled.bind
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {R : α → α → Prop} {S : β → β → Prop}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {pL pR : Query α} {kL kR : α → Query β}
    {sL sR : Table} {pastL pastR : Trace}
    (hp : FullCoupled a₀ dL dR releaseL releaseR R f p pL pR sL sR pastL pastR)
    (hk : ∀ vL vR f' p' uL uR npL npR,
      R vL vR →
      DrawFullInv a₀ dL dR f' p' uL uR npL npR →
      FullCoupled a₀ dL dR releaseL releaseR S f' p' (kL vL) (kR vR) uL uR npL npR) :
    FullCoupled a₀ dL dR releaseL releaseR S f p (pL >>= kL) (pR >>= kR) sL sR pastL pastR := by
  rcases hp with ⟨vL, vR, trL, trR, midL, midR, f', p', hR, runL, runR, jL, jR, inv'⟩ |
      stopL | stopR | ⟨endL, endR, exhL, exhR⟩
  · rcases hk vL vR f' p' midL midR (trL.reverse ++ pastL) (trR.reverse ++ pastR) hR inv' with
        ⟨wL, wR, tr2L, tr2R, nextL, nextR, f'', p'', hS, run2L, run2R, j2L, j2R, inv''⟩ |
        stop2L | stop2R | ⟨endL, endR, exh2L, exh2R⟩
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
    · refine Or.inr (Or.inr (Or.inr ⟨endL, endR, ?_, ?_⟩))
      · rw [joint_bind_done releaseL pL kL sL midL pastL trL vL runL jL]; exact exh2L
      · rw [joint_bind_done releaseR pR kR sR midR pastR trR vR runR jR]; exact exh2R
  · exact Or.inr (Or.inl (jointStopped_bind_stop releaseL pL kL sL pastL stopL))
  · exact Or.inr (Or.inr (Or.inl (jointStopped_bind_stop releaseR pR kR sR pastR stopR)))
  · exact Or.inr (Or.inr (Or.inr ⟨endL, endR,
      jointStopped_bind_exhausted releaseL pL kL sL pastL endL exhL,
      jointStopped_bind_exhausted releaseR pR kR sR pastR endR exhR⟩))

/-- Single private query step in `FullCoupled`. -/
theorem DrawFullInv.coupled_priv
    {a₀ : Bytes} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawFullInv a₀ dL dR f p sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (hLR : aR = swapDraw dL dR aL) (hRL : aL = swapDraw dR dL aR) :
    FullCoupled a₀ dL dR releaseL releaseR (DigestRel dL dR) f p
      (query role aL) (query role aR) sL sR pastL pastR := by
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
  rcases inv.private_step role priv aL aR hLR hRL noL noR with
      ⟨noneL, noneR⟩ | ⟨vL, vR, nextL, nextR, f', p', hrel, _, ansL, ansR, nextInv⟩
  · exact Or.inr (Or.inr (Or.inr ⟨pastL, pastR,
      by simp [query, jointStopped, hidden, priv, noRL, noneL],
      by simp [query, jointStopped, hidden, priv, noRR, noneR]⟩))
  · refine Or.inl ⟨vL, vR, [⟨role, aL, vL⟩], [⟨role, aR, vR⟩], nextL, nextR, f', p', hrel,
      by simp [query, Query.sample, ansL], by simp [query, Query.sample, ansR],
      by simp [query, jointStopped, hidden, priv, noRL, ansL],
      by simp [query, jointStopped, hidden, priv, noRR, ansR],
      by simpa using nextInv⟩

end Shrincs.Security.ROM.FirstHidden
