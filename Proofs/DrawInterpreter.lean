import Proofs.DrawKeygenInit
import Proofs.SeedPrivateInterpreter

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Two 16-byte nodes are either equal or the patched anchor pair `(truncate16 dL, truncate16 dR)`. -/
def NodeRel (dL dR : Digest) (vL vR : Node) : Prop :=
  vL = vR ∨ (vL = truncate16 dL ∧ vR = truncate16 dR)

/-- Two 32-byte digests are either equal or the patched anchor pair `(dL, dR)`. -/
def DigestRel (dL dR : Digest) (xL xR : Digest) : Prop :=
  xL = xR ∨ (xL = dL ∧ xR = dR)

/-- Coupled execution of two programs under `DrawSignInv`, relating completed
    return values by `R`. -/
def DrawCoupled (a₀ : Bytes) (dL dR : Digest)
    (releaseL releaseR : Disclosure)
    (R : α → α → Prop)
    (_forbidden : List Bytes) (_pairs : List (Bytes × Bytes))
    (pL pR : Query α) (sL sR : Table) (pastL pastR : Trace) : Prop :=
  (∃ (vL vR : α) (trL trR : Trace) (nextL nextR : Table)
      (forbidden' : List Bytes) (pairs' : List (Bytes × Bytes)),
    R vL vR ∧
    pL.sample sL = some (vL, trL, nextL) ∧
    pR.sample sR = some (vR, trR, nextR) ∧
    jointStopped releaseL pL sL pastL = .done vL (trL.reverse ++ pastL) ∧
    jointStopped releaseR pR sR pastR = .done vR (trR.reverse ++ pastR) ∧
    DrawSignInv a₀ dL dR forbidden' pairs'
      nextL nextR (trL.reverse ++ pastL) (trR.reverse ++ pastR)) ∨
  (jointStopped releaseL pL sL pastL).isStop = true ∨
  (jointStopped releaseR pR sR pastR).isStop = true ∨
  (∃ endL endR,
    jointStopped releaseL pL sL pastL = .exhausted endL ∧
    jointStopped releaseR pR sR pastR = .exhausted endR)

theorem DrawCoupled.done
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {R : α → α → Prop} {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace} {vL vR : α}
    (hR : R vL vR)
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR) :
    DrawCoupled a₀ dL dR releaseL releaseR R forbidden pairs
      (.done vL) (.done vR) sL sR pastL pastR :=
  Or.inl ⟨vL, vR, [], [], sL, sR, forbidden, pairs, hR, rfl, rfl, rfl, rfl, inv⟩

theorem DrawCoupled.mono
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {R S : α → α → Prop} {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {pL pR : Query α} {sL sR : Table} {pastL pastR : Trace}
    (h : DrawCoupled a₀ dL dR releaseL releaseR R forbidden pairs pL pR sL sR pastL pastR)
    (impl : ∀ x y, R x y → S x y) :
    DrawCoupled a₀ dL dR releaseL releaseR S forbidden pairs pL pR sL sR pastL pastR := by
  rcases h with ⟨vL, vR, trL, trR, nextL, nextR, f', p', hR, rL, rR, jL, jR, inv'⟩ | sL' | sR' | exh
  · exact Or.inl ⟨vL, vR, trL, trR, nextL, nextR, f', p', impl vL vR hR, rL, rR, jL, jR, inv'⟩
  · exact Or.inr (Or.inl sL')
  · exact Or.inr (Or.inr (Or.inl sR'))
  · exact Or.inr (Or.inr (Or.inr exh))

theorem DrawCoupled.bind
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {R : α → α → Prop} {S : β → β → Prop}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {pL pR : Query α} {sL sR : Table} {pastL pastR : Trace}
    (first : DrawCoupled a₀ dL dR releaseL releaseR R forbidden pairs
      pL pR sL sR pastL pastR)
    (fL fR : α → Query β)
    (next : ∀ (vL vR : α) (forbidden' : List Bytes) (pairs' : List (Bytes × Bytes))
      (uL uR : Table) (nextPastL nextPastR : Trace),
      R vL vR →
      DrawSignInv a₀ dL dR forbidden' pairs' uL uR nextPastL nextPastR →
      DrawCoupled a₀ dL dR releaseL releaseR S forbidden' pairs'
        (fL vL) (fR vR) uL uR nextPastL nextPastR) :
    DrawCoupled a₀ dL dR releaseL releaseR S forbidden pairs
      (pL >>= fL) (pR >>= fR) sL sR pastL pastR := by
  rcases first with ⟨vL, vR, trL, trR, midL, midR, f', p', hR, runL, runR, jL, jR, inv'⟩ |
      stopL | stopR | ⟨endL, endR, exhL, exhR⟩
  · rcases next vL vR f' p' midL midR (trL.reverse ++ pastL) (trR.reverse ++ pastR) hR inv' with
        ⟨wL, wR, tr2L, tr2R, lastL, lastR, f'', p'', hS, run2L, run2R, j2L, j2R, inv''⟩ |
        stop2L | stop2R | ⟨endL, endR, exh2L, exh2R⟩
    · refine Or.inl ⟨wL, wR, trL ++ tr2L, trR ++ tr2R, lastL, lastR, f'', p'', hS,
        by simp [sample_bind_trace, runL, run2L], by simp [sample_bind_trace, runR, run2R], ?_, ?_, ?_⟩
      · rw [joint_bind_done releaseL pL fL sL midL pastL trL vL runL jL, j2L]
        simp [List.reverse_append, List.append_assoc]
      · rw [joint_bind_done releaseR pR fR sR midR pastR trR vR runR jR, j2R]
        simp [List.reverse_append, List.append_assoc]
      · simpa only [List.reverse_append, List.append_assoc] using inv''
    · exact Or.inr (Or.inl (by
        rw [joint_bind_done releaseL pL fL sL midL pastL trL vL runL jL]; exact stop2L))
    · exact Or.inr (Or.inr (Or.inl (by
        rw [joint_bind_done releaseR pR fR sR midR pastR trR vR runR jR]; exact stop2R)))
    · exact Or.inr (Or.inr (Or.inr ⟨endL, endR,
        by rw [joint_bind_done releaseL pL fL sL midL pastL trL vL runL jL]; exact exh2L,
        by rw [joint_bind_done releaseR pR fR sR midR pastR trR vR runR jR]; exact exh2R⟩))
  · exact Or.inr (Or.inl (jointStopped_bind_stop releaseL pL fL sL pastL stopL))
  · exact Or.inr (Or.inr (Or.inl (jointStopped_bind_stop releaseR pR fR sR pastR stopR)))
  · exact Or.inr (Or.inr (Or.inr ⟨endL, endR,
      jointStopped_bind_exhausted releaseL pL fL sL pastL endL exhL,
      jointStopped_bind_exhausted releaseR pR fR sR pastR endR exhR⟩))

/-- Single common private query outside `forbidden` is `DrawCoupled` with `Eq`. -/
theorem DrawSignInv.coupled_priv_common
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (role : Phase) (priv : ordinary role = false) (a : Bytes)
    (away : a ∉ forbidden) :
    DrawCoupled a₀ dL dR releaseL releaseR Eq forbidden pairs
      (query role a) (query role a) sL sR pastL pastR := by
  by_cases rL : prequeryReuse pastL role a = true
  · exact Or.inr (Or.inl (by simp [query, jointStopped, hidden, priv, rL, JointOutcome.isStop]))
  by_cases rR : prequeryReuse pastR role a = true
  · exact Or.inr (Or.inr (Or.inl (by simp [query, jointStopped, hidden, priv, rR, JointOutcome.isStop])))
  have noL : prequeryReuse pastL role a = false := Bool.eq_false_iff.mpr rL
  have noR : prequeryReuse pastR role a = false := Bool.eq_false_iff.mpr rR
  rcases inv.private_common_step role priv a away with ⟨noneL, noneR⟩ | ⟨d, nextL, nextR, ansL, ansR, inv'⟩
  · exact Or.inr (Or.inr (Or.inr ⟨pastL, pastR,
      by simp [query, jointStopped, hidden, priv, noL, noneL],
      by simp [query, jointStopped, hidden, priv, noR, noneR]⟩))
  · exact Or.inl ⟨d, d, [⟨role, a, d⟩], [⟨role, a, d⟩], nextL, nextR, forbidden, pairs, rfl,
      by simp [query, Query.sample, ansL],
      by simp [query, Query.sample, ansR],
      by simp [query, jointStopped, hidden, priv, noL, ansL],
      by simp [query, jointStopped, hidden, priv, noR, ansR],
      by simpa using inv'⟩

/-- Single private anchor query `a₀` is `DrawCoupled` with `DigestRel dL dR`. -/
theorem DrawSignInv.coupled_priv_anchor
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (role : Phase) (priv : ordinary role = false) :
    DrawCoupled a₀ dL dR releaseL releaseR (DigestRel dL dR) forbidden pairs
      (query role a₀) (query role a₀) sL sR pastL pastR := by
  by_cases rL : prequeryReuse pastL role a₀ = true
  · exact Or.inr (Or.inl (by simp [query, jointStopped, hidden, priv, rL, JointOutcome.isStop]))
  by_cases rR : prequeryReuse pastR role a₀ = true
  · exact Or.inr (Or.inr (Or.inl (by simp [query, jointStopped, hidden, priv, rR, JointOutcome.isStop])))
  have noL : prequeryReuse pastL role a₀ = false := Bool.eq_false_iff.mpr rL
  have noR : prequeryReuse pastR role a₀ = false := Bool.eq_false_iff.mpr rR
  obtain ⟨ansL, ansR, inv'⟩ := inv.private_anchor_step role priv
  exact Or.inl ⟨dL, dR, [⟨role, a₀, dL⟩], [⟨role, a₀, dR⟩], sL, sR, forbidden, pairs,
    Or.inr ⟨rfl, rfl⟩,
    by simp [query, Query.sample, ansL],
    by simp [query, Query.sample, ansR],
    by simp [query, jointStopped, hidden, priv, noL, ansL],
    by simp [query, jointStopped, hidden, priv, noR, ansR],
    by simpa using inv'⟩

/-- Single paired private query `(aL, aR)` — either cached in `pairs` or fresh
    miss on both sides — is `DrawCoupled` with `Eq`. -/
theorem DrawSignInv.coupled_priv_paired
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (hcase : (aL, aR) ∈ pairs ∨
      (sL.answers.lookup aL = none ∧ sR.answers.lookup aR = none)) :
    DrawCoupled a₀ dL dR releaseL releaseR Eq forbidden pairs
      (query role aL) (query role aR) sL sR pastL pastR := by
  by_cases rL : prequeryReuse pastL role aL = true
  · exact Or.inr (Or.inl (by simp [query, jointStopped, hidden, priv, rL, JointOutcome.isStop]))
  by_cases rR : prequeryReuse pastR role aR = true
  · exact Or.inr (Or.inr (Or.inl (by simp [query, jointStopped, hidden, priv, rR, JointOutcome.isStop])))
  have noL : prequeryReuse pastL role aL = false := Bool.eq_false_iff.mpr rL
  have noR : prequeryReuse pastR role aR = false := Bool.eq_false_iff.mpr rR
  rcases hcase with hmem | ⟨missL, missR⟩
  · obtain ⟨d, ansL, ansR, inv'⟩ := inv.private_paired_cached_step role priv aL aR hmem
    exact Or.inl ⟨d, d, [⟨role, aL, d⟩], [⟨role, aR, d⟩], sL, sR, forbidden, pairs, rfl,
      by simp [query, Query.sample, ansL],
      by simp [query, Query.sample, ansR],
      by simp [query, jointStopped, hidden, priv, noL, ansL],
      by simp [query, jointStopped, hidden, priv, noR, ansR],
      by simpa using inv'⟩
  · rcases inv.private_paired_fresh_step role priv aL aR missL missR with
        ⟨noneL, noneR⟩ | ⟨d, nextL, nextR, ansL, ansR, inv'⟩
    · exact Or.inr (Or.inr (Or.inr ⟨pastL, pastR,
        by simp [query, jointStopped, hidden, priv, noL, noneL],
        by simp [query, jointStopped, hidden, priv, noR, noneR]⟩))
    · exact Or.inl ⟨d, d, [⟨role, aL, d⟩], [⟨role, aR, d⟩], nextL, nextR,
        aL :: aR :: forbidden, (aL, aR) :: pairs, rfl,
        by simp [query, Query.sample, ansL],
        by simp [query, Query.sample, ansR],
        by simp [query, jointStopped, hidden, priv, noL, ansL],
        by simp [query, jointStopped, hidden, priv, noR, ansR],
        by simpa using inv'⟩

/-- Composing a `PrivOnly` coupled prefix (`R = Eq`) with any continuation
    whose `jointPublicQueries` are prefix-comparable yields prefix-comparable
    `jointPublicQueries` on the combined program. -/
theorem DrawCoupled.priv_bind_public_prefix
    {a₀ : Bytes} {dL dR : Digest} {releaseL releaseR : Disclosure}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {pL pR : Query α} {sL sR : Table} {pastL pastR : Trace}
    (privL : PrivOnly pL) (privR : PrivOnly pR)
    (first : DrawCoupled a₀ dL dR releaseL releaseR Eq forbidden pairs
      pL pR sL sR pastL pastR)
    (fL fR : α → Query β)
    (tail : ∀ (v : α) (forbidden' : List Bytes) (pairs' : List (Bytes × Bytes))
      (uL uR : Table) (nextPastL nextPastR : Trace),
      DrawSignInv a₀ dL dR forbidden' pairs' uL uR nextPastL nextPastR →
      jointPublicQueries releaseL (fL v) uL nextPastL <+:
        jointPublicQueries releaseR (fR v) uR nextPastR ∨
      jointPublicQueries releaseR (fR v) uR nextPastR <+:
        jointPublicQueries releaseL (fL v) uL nextPastL) :
    jointPublicQueries releaseL (pL >>= fL) sL pastL <+:
      jointPublicQueries releaseR (pR >>= fR) sR pastR ∨
    jointPublicQueries releaseR (pR >>= fR) sR pastR <+:
      jointPublicQueries releaseL (pL >>= fL) sL pastL := by
  have emptyL : jointPublicQueries releaseL pL sL pastL = [] :=
    jointPublicQueries_priv_nil releaseL privL sL pastL
  have emptyR : jointPublicQueries releaseR pR sR pastR = [] :=
    jointPublicQueries_priv_nil releaseR privR sR pastR
  rcases first with ⟨vL, vR, trL, trR, midL, midR, f', p', rfl, runL, runR, jL, jR, inv'⟩ |
      stopL | stopR | ⟨endL, endR, exhL, exhR⟩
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
    rw [jointPublicQueries_bind_done releaseL pL fL sL midL pastL trL vL runL jL,
      jointPublicQueries_bind_done releaseR pR fR sR midR pastR trR vL runR jR,
      hnilL, hnilR, List.map_nil, List.nil_append, List.nil_append]
    exact tail vL f' p' midL midR (trL.reverse ++ pastL) (trR.reverse ++ pastR) inv'
  · have notDoneL : ∀ v np, jointStopped releaseL pL sL pastL ≠ .done v np := by
      intro v np hd; rw [hd] at stopL; simp [JointOutcome.isStop] at stopL
    rw [jointPublicQueries_bind_not_done releaseL pL fL sL pastL notDoneL, emptyL]
    exact Or.inl List.nil_prefix
  · have notDoneR : ∀ v np, jointStopped releaseR pR sR pastR ≠ .done v np := by
      intro v np hd; rw [hd] at stopR; simp [JointOutcome.isStop] at stopR
    rw [jointPublicQueries_bind_not_done releaseR pR fR sR pastR notDoneR, emptyR]
    exact Or.inr List.nil_prefix
  · have notDoneL : ∀ v np, jointStopped releaseL pL sL pastL ≠ .done v np := by
      intro v np hd; rw [hd] at exhL; cases exhL
    rw [jointPublicQueries_bind_not_done releaseL pL fL sL pastL notDoneL, emptyL]
    exact Or.inl List.nil_prefix

end Shrincs.Security.ROM.FirstHidden
