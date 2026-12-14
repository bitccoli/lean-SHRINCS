import Proofs.PatchedDrawCoupling
import Proofs.SeedPublicPrefix

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Cross-world invariant after resampling one private fresh draw `a₀` from
    `dL` to `dR` on a shared ideal-oracle tape. `forbidden` tracks `a₀` and
    any paired consumer inputs `(bL, bR)` whose raw bytes depend on `dL` vs
    `dR`; `pairs` records those consumer pairs whose cached replies agree. -/
structure DrawSignInv (a₀ : Bytes) (dL dR : Digest)
    (forbidden : List Bytes) (pairs : List (Bytes × Bytes))
    (sL sR : Table) (pastL pastR : Trace) : Prop where
  rel : SignRel forbidden sL sR pastL pastR
  forbCached : ∀ a ∈ forbidden,
    (sL.answers.lookup a).isSome = true ∨ (sR.answers.lookup a).isSome = true
  paired : PairedRows pairs sL sR
  anchorL : sL.answers.lookup a₀ = some dL
  anchorR : sR.answers.lookup a₀ = some dR
  anchorForb : a₀ ∈ forbidden
  exactL : CacheTraceExact sL pastL
  exactR : CacheTraceExact sR pastR

private theorem public_any_false_of_unseen'
    (past : Trace) (a : Bytes)
    (unseen : a ∉ (past.filter fun e => ordinary e.phase).map Entry.input) :
    past.any (fun e => ordinary e.phase && e.input == a) = false := by
  by_cases seen : past.any (fun e => ordinary e.phase && e.input == a) = true
  · obtain ⟨e, member, condition⟩ := List.any_eq_true.mp seen
    obtain ⟨ord, eq⟩ := Bool.and_eq_true_iff.mp condition
    exact False.elim (unseen (List.mem_map.mpr
      ⟨e, List.mem_filter.mpr ⟨member, ord⟩, by simpa using eq⟩))
  · exact Bool.eq_false_iff.mpr seen

/-- Initialize `DrawSignInv` immediately after the single patched private fresh
    draw `a₀` pops `dL` on the left and `dR` on the right. -/
theorem DrawSignInv.init_at_draw
    {s : Table} {past : Trace} {role₀ : Phase} {a₀ : Bytes}
    {dL dR : Digest} {tail : List Digest}
    (priv : ordinary role₀ = false)
    (miss : s.answers.lookup a₀ = none)
    (exact : CacheTraceExact s past)
    (pubCached : ∀ e ∈ past, ordinary e.phase = true →
      s.answers.lookup e.input = some e.output) :
    let sL : Table := ⟨(a₀, dL) :: s.answers, tail⟩
    let sR : Table := ⟨(a₀, dR) :: s.answers, tail⟩
    DrawSignInv a₀ dL dR [a₀] [] sL sR
      (⟨role₀, a₀, dL⟩ :: past) (⟨role₀, a₀, dR⟩ :: past) := by
  intro sL sR
  have hnotOrd : a₀ ∉ (past.filter fun e => ordinary e.phase).map Entry.input := by
    intro hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    have ⟨heMem, heOrd⟩ := List.mem_filter.mp he
    have hlook := pubCached e heMem heOrd
    rw [miss] at hlook
    cases hlook
  have haway : TableAway [a₀] sL sR := by
    refine ⟨rfl, fun a hna => ?_⟩
    have hne : a ≠ a₀ := fun h => hna (by simp [h])
    simp [sL, sR, List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
  have hansL : (⟨s.answers, dL :: tail⟩ : Table).answer a₀ = some (dL, sL) := by
    simp [Table.answer, miss, sL]
  have hansR : (⟨s.answers, dR :: tail⟩ : Table).answer a₀ = some (dR, sR) := by
    simp [Table.answer, miss, sR]
  refine ⟨?_, ?_, ?_, ?_, ?_, List.mem_cons_self, ?_, ?_⟩
  · refine ⟨haway, rfl, by simp [priv], ?_, ?_, ?_, ?_⟩
    · intro e he hord
      rcases List.mem_cons.mp he with rfl | hePast
      · simp [priv] at hord
      · exact (answer_keeps_lookup hansL).2 e.input e.output (pubCached e hePast hord)
    · intro e he hord
      rcases List.mem_cons.mp he with rfl | hePast
      · simp [priv] at hord
      · exact (answer_keeps_lookup hansR).2 e.input e.output (pubCached e hePast hord)
    · intro a ha
      have haEq : a = a₀ := by simpa using ha
      subst haEq
      simpa [priv] using hnotOrd
    · intro a ha
      have haEq : a = a₀ := by simpa using ha
      subst haEq
      simpa [priv] using hnotOrd
  · intro a ha
    have haEq : a = a₀ := by simpa using ha
    subst haEq
    exact Or.inl (by simp [sL])
  · intro _ _ h; cases h
  · simp [sL]
  · simp [sR]
  · exact (⟨exact.cacheKeys, exact.traceCached⟩ :
      CacheTraceExact ⟨s.answers, dL :: tail⟩ past).answer role₀ hansL
  · exact (⟨exact.cacheKeys, exact.traceCached⟩ :
      CacheTraceExact ⟨s.answers, dR :: tail⟩ past).answer role₀ hansR

/-- If neither side triggers `hidden` on an ordinary query `a`, and no element
    of `forbidden` is released at the current clocks, then `a ∉ forbidden`. -/
theorem DrawSignInv.outside_of_no_hidden
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (unreleasedL : ∀ a ∈ forbidden, releaseL pastL a = false)
    (unreleasedR : ∀ a ∈ forbidden, releaseR pastR a = false)
    (role : Phase) (ord : ordinary role = true) (a : Bytes)
    (noHitL : hidden releaseL pastL sL role a = false)
    (noHitR : hidden releaseR pastR sR role a = false) :
    a ∉ forbidden := by
  intro member
  have absentL := public_any_false_of_unseen' pastL a
    (inv.rel.forbiddenUnseenL a member)
  have absentR := public_any_false_of_unseen' pastR a
    (inv.rel.forbiddenUnseenR a member)
  have invisL : visible releaseL pastL a = false := by
    simp [visible, unreleasedL a member, absentL]
  have invisR : visible releaseR pastR a = false := by
    simp [visible, unreleasedR a member, absentR]
  rcases inv.forbCached a member with cachedL | cachedR
  · have contra : hidden releaseL pastL sL role a = true := by
      simp [hidden, ord, invisL, cachedL]
    exact Bool.false_ne_true (noHitL.symm.trans contra)
  · have contra : hidden releaseR pastR sR role a = true := by
      simp [hidden, ord, invisR, cachedR]
    exact Bool.false_ne_true (noHitR.symm.trans contra)

/-- Cached-side refinement of `outside_of_no_hidden`: `releaseL` only needs to be
    `false` on forbidden keys cached on `sL`, and `releaseR` on those cached on `sR`. -/
theorem DrawSignInv.outside_of_no_hidden_cached
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (unreleasedL : ∀ a ∈ forbidden, sL.answers.lookup a ≠ none → releaseL pastL a = false)
    (unreleasedR : ∀ a ∈ forbidden, sR.answers.lookup a ≠ none → releaseR pastR a = false)
    (role : Phase) (ord : ordinary role = true) (a : Bytes)
    (noHitL : hidden releaseL pastL sL role a = false)
    (noHitR : hidden releaseR pastR sR role a = false) :
    a ∉ forbidden := by
  intro member
  rcases inv.forbCached a member with cachedL | cachedR
  · have absentL := public_any_false_of_unseen' pastL a (inv.rel.forbiddenUnseenL a member)
    have invisL : visible releaseL pastL a = false := by
      simp [visible, unreleasedL a member (Option.isSome_iff_ne_none.mp cachedL), absentL]
    have contra : hidden releaseL pastL sL role a = true := by
      simp [hidden, ord, invisL, cachedL]
    exact Bool.false_ne_true (noHitL.symm.trans contra)
  · have absentR := public_any_false_of_unseen' pastR a (inv.rel.forbiddenUnseenR a member)
    have invisR : visible releaseR pastR a = false := by
      simp [visible, unreleasedR a member (Option.isSome_iff_ne_none.mp cachedR), absentR]
    have contra : hidden releaseR pastR sR role a = true := by
      simp [hidden, ord, invisR, cachedR]
    exact Bool.false_ne_true (noHitR.symm.trans contra)

/-- Single ordinary query step under `DrawSignInv`. -/
theorem DrawSignInv.ordinary_step
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (role : Phase) (ord : ordinary role = true) (a : Bytes)
    (away : a ∉ forbidden) :
    (sL.answer a = none ∧ sR.answer a = none) ∨
    ∃ d nextL nextR,
      sL.answer a = some (d, nextL) ∧
      sR.answer a = some (d, nextR) ∧
      DrawSignInv a₀ dL dR forbidden pairs nextL nextR
        (⟨role, a, d⟩ :: pastL) (⟨role, a, d⟩ :: pastR) := by
  rcases inv.rel.ordinary_pair role ord a away with hexh | ⟨d, nextL, nextR, ansL, ansR, nextRel⟩
  · exact Or.inl hexh
  · refine Or.inr ⟨d, nextL, nextR, ansL, ansR, ?_⟩
    refine ⟨nextRel, ?_, ?_, ?_, ?_, inv.anchorForb, ?_, ?_⟩
    · exact cached_support_preserve ansL ansR inv.forbCached
    · exact inv.paired.preserve_answers ansL ansR
    · exact (answer_keeps_lookup ansL).2 a₀ dL inv.anchorL
    · exact (answer_keeps_lookup ansR).2 a₀ dR inv.anchorR
    · exact inv.exactL.answer role ansL
    · exact inv.exactR.answer role ansR

/-- Any `OrdOnly` continuation yields prefix-comparable `jointPublicQueries`
    whenever `forbidden` stays unreleased at every clock along the segment. -/
theorem DrawSignInv.ordinary_prefix
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {p : Query α} {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (ordOnly : OrdOnly p)
    (releaseL releaseR : Disclosure)
    (unreleasedL : ∀ past a, a ∈ forbidden → releaseL past a = false)
    (unreleasedR : ∀ past a, a ∈ forbidden → releaseR past a = false) :
    jointPublicQueries releaseL p sL pastL <+:
      jointPublicQueries releaseR p sR pastR ∨
    jointPublicQueries releaseR p sR pastR <+:
      jointPublicQueries releaseL p sL pastL := by
  induction ordOnly generalizing sL sR pastL pastR with
  | done _ => exact Or.inl (List.prefix_refl [])
  | @ask role a next ord _ ih =>
      by_cases hitL : hidden releaseL pastL sL role a = true
      · exact ordinary_prefix_of_left_hit releaseL releaseR role a ord
          sL sR pastL pastR next next hitL
      · by_cases hitR : hidden releaseR pastR sR role a = true
        · rcases ordinary_prefix_of_left_hit releaseR releaseL role a ord
            sR sL pastR pastL next next hitR with rl | lr
          · exact Or.inr rl
          · exact Or.inl lr
        · have noHitL : hidden releaseL pastL sL role a = false := Bool.eq_false_iff.mpr hitL
          have noHitR : hidden releaseR pastR sR role a = false := Bool.eq_false_iff.mpr hitR
          have away : a ∉ forbidden :=
            inv.outside_of_no_hidden releaseL releaseR
              (fun x hx => unreleasedL pastL x hx)
              (fun x hx => unreleasedR pastR x hx)
              role ord a noHitL noHitR
          have noReuseL : prequeryReuse pastL role a = false := by simp [prequeryReuse, ord]
          have noReuseR : prequeryReuse pastR role a = false := by simp [prequeryReuse, ord]
          rcases inv.ordinary_step role ord a away with ⟨noneL, noneR⟩ | ⟨d, nextL, nextR, ansL, ansR, nextInv⟩
          · simp [jointPublicQueries, noHitL, noHitR, noReuseL, noReuseR, noneL, noneR]
          · simp only [jointPublicQueries, noHitL, noHitR, noReuseL, noReuseR,
              Bool.false_eq_true, ite_false, ansL, ansR, ord, ite_true]
            rcases ih d nextInv with lr | rl
            · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, lr⟩)
            · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, rl⟩)

/-- Common private query outside `forbidden`: either exhausts or returns the
    same digest `d` on both sides and preserves `DrawSignInv`. -/
theorem DrawSignInv.private_common_step
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (role : Phase) (priv : ordinary role = false) (a : Bytes)
    (away : a ∉ forbidden) :
    (sL.answer a = none ∧ sR.answer a = none) ∨
    ∃ d nextL nextR,
      sL.answer a = some (d, nextL) ∧
      sR.answer a = some (d, nextR) ∧
      DrawSignInv a₀ dL dR forbidden pairs nextL nextR
        (⟨role, a, d⟩ :: pastL) (⟨role, a, d⟩ :: pastR) := by
  rcases inv.rel.private_same_pair role priv a away with hexh | ⟨d, nextL, nextR, ansL, ansR, nextRel⟩
  · exact Or.inl hexh
  · refine Or.inr ⟨d, nextL, nextR, ansL, ansR, ?_⟩
    refine ⟨nextRel, ?_, ?_, ?_, ?_, inv.anchorForb, ?_, ?_⟩
    · exact cached_support_preserve ansL ansR inv.forbCached
    · exact inv.paired.preserve_answers ansL ansR
    · exact (answer_keeps_lookup ansL).2 a₀ dL inv.anchorL
    · exact (answer_keeps_lookup ansR).2 a₀ dR inv.anchorR
    · exact inv.exactL.answer role ansL
    · exact inv.exactR.answer role ansR

/-- Re-querying the patched anchor `a₀` privately hits the cache on both sides
    (`dL` vs `dR`), consuming zero fresh tape and preserving `DrawSignInv`. -/
theorem DrawSignInv.private_anchor_step
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (role : Phase) (priv : ordinary role = false) :
    sL.answer a₀ = some (dL, sL) ∧
    sR.answer a₀ = some (dR, sR) ∧
    DrawSignInv a₀ dL dR forbidden pairs sL sR
      (⟨role, a₀, dL⟩ :: pastL) (⟨role, a₀, dR⟩ :: pastR) := by
  have ansL : sL.answer a₀ = some (dL, sL) := by simp [Table.answer, inv.anchorL]
  have ansR : sR.answer a₀ = some (dR, sR) := by simp [Table.answer, inv.anchorR]
  refine ⟨ansL, ansR, ?_, inv.forbCached, inv.paired, inv.anchorL, inv.anchorR,
    inv.anchorForb, inv.exactL.answer role ansL,
    inv.exactR.answer role ansR⟩
  refine ⟨inv.rel.away, by simp [inv.rel.sameLength], by simp [priv, inv.rel.sameOrd], ?_, ?_, ?_, ?_⟩
  · intro e he hord
    rcases List.mem_cons.mp he with rfl | hePast
    · simp [priv] at hord
    · exact inv.rel.publicCachedL e hePast hord
  · intro e he hord
    rcases List.mem_cons.mp he with rfl | hePast
    · simp [priv] at hord
    · exact inv.rel.publicCachedR e hePast hord
  · intro a ha; simpa [priv] using inv.rel.forbiddenUnseenL a ha
  · intro a ha; simpa [priv] using inv.rel.forbiddenUnseenR a ha

/-- Paired private cache hit `(aL, aR) ∈ pairs`: returns the same cached digest
    `d` on both sides without consuming tape, preserving `DrawSignInv`. -/
theorem DrawSignInv.private_paired_cached_step
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (hmem : (aL, aR) ∈ pairs) :
    ∃ d, sL.answer aL = some (d, sL) ∧
      sR.answer aR = some (d, sR) ∧
      DrawSignInv a₀ dL dR forbidden pairs sL sR
        (⟨role, aL, d⟩ :: pastL) (⟨role, aR, d⟩ :: pastR) := by
  obtain ⟨d, hL, hR⟩ := inv.paired aL aR hmem
  have ansL : sL.answer aL = some (d, sL) := by simp [Table.answer, hL]
  have ansR : sR.answer aR = some (d, sR) := by simp [Table.answer, hR]
  refine ⟨d, ansL, ansR, ?_, inv.forbCached, inv.paired, inv.anchorL, inv.anchorR,
    inv.anchorForb, inv.exactL.answer role ansL,
    inv.exactR.answer role ansR⟩
  exact (inv.rel.private_cached_pair role priv aL aR d hL hR).2.2

/-- Paired private fresh miss `(aL, aR)`: both sides pop the same next tape
    digest `d`, widen `forbidden` by `aL, aR`, record `(aL, aR)` in `pairs`,
    and preserve `DrawSignInv`. -/
theorem DrawSignInv.private_paired_fresh_step
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (missL : sL.answers.lookup aL = none)
    (missR : sR.answers.lookup aR = none) :
    (sL.answer aL = none ∧ sR.answer aR = none) ∨
    ∃ d nextL nextR,
      sL.answer aL = some (d, nextL) ∧
      sR.answer aR = some (d, nextR) ∧
      DrawSignInv a₀ dL dR (aL :: aR :: forbidden) ((aL, aR) :: pairs) nextL nextR
        (⟨role, aL, d⟩ :: pastL) (⟨role, aR, d⟩ :: pastR) := by
  cases hf : sL.fresh with
  | nil =>
      have hfR : sR.fresh = [] := inv.rel.away.fresh.symm.trans hf
      exact Or.inl ⟨by simp [Table.answer, missL, hf], by simp [Table.answer, missR, hfR]⟩
  | cons d rest =>
      obtain ⟨nextL, nextR, ansL, ansR, nextRel, nextPaired⟩ :=
        paired_private_fresh_pair inv.rel inv.paired role priv aL aR d rest missL missR hf
      refine Or.inr ⟨d, nextL, nextR, ansL, ansR, nextRel, ?_, nextPaired, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact Or.inl (by rw [(answer_keeps_lookup ansL).1]; rfl)
        · rcases List.mem_cons.mp ha' with rfl | ha''
          · exact Or.inr (by rw [(answer_keeps_lookup ansR).1]; rfl)
          · exact cached_support_preserve ansL ansR inv.forbCached a ha''
      · exact (answer_keeps_lookup ansL).2 a₀ dL inv.anchorL
      · exact (answer_keeps_lookup ansR).2 a₀ dR inv.anchorR
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inv.anchorForb)
      · exact inv.exactL.answer role ansL
      · exact inv.exactR.answer role ansR

end Shrincs.Security.ROM.FirstHidden
