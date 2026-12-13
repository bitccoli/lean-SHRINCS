import Proofs.AdaptiveSignCoupling

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- A recorded pair of private raw inputs has one shared cached digest. The
    list records correspondence; `SignRel` separately tracks public answers
    and agreement outside divergent raw keys. -/
def PairedRows (pairs : List (Bytes × Bytes)) (left right : Table) : Prop :=
  ∀ aL aR, (aL,aR) ∈ pairs →
    ∃ d, left.answers.lookup aL = some d ∧ right.answers.lookup aR = some d

/-- Every cached input in the chosen secret-dependent class either came from
    an ordinary query before any private use, or has a recorded paired key.
    `publicBeforePrivate` is essential: an ordinary query after a private
    cache insertion must not mask the pair that created the entry. -/
def PairedClosure (isPairedPrivate : Bytes → Prop) (swap : Bytes → Bytes)
    (pairs : List (Bytes × Bytes)) (s : Table) (past : Trace) : Prop :=
  ∀ a, isPairedPrivate a → (s.answers.lookup a).isSome = true →
    publicBeforePrivate past a = true ∨ (a,swap a) ∈ pairs

/-- A later ordinary query does not imply ordinary-first provenance. This is
    why closure uses `publicBeforePrivate` rather than `past.any ordinary`. -/
theorem late_public_after_private (a : Bytes) (d : Digest) :
    let past : Trace := [⟨.direct,a,d⟩,⟨.signing,a,d⟩]
    past.any (fun e => ordinary e.phase && e.input == a) = true ∧
      prequeryReuse past .signing a = false := by
  simp [prequeryReuse,publicBeforePrivate,ordinary]

theorem pairedClosure_empty (isPairedPrivate : Bytes → Prop)
    (swap : Bytes → Bytes) (s : Table) (past : Trace)
    (noInitial : ∀ a, isPairedPrivate a →
      (s.answers.lookup a).isSome = true →
        publicBeforePrivate past a = true) :
    PairedClosure isPairedPrivate swap [] s past := by
  intro a relevant cached
  exact Or.inl (noInitial a relevant cached)

/-- In a private call the joint stop excludes the ordinary-first case, so
    cache closure immediately supplies the corresponding recorded pair. -/
theorem PairedClosure.cached_pair
    {isPairedPrivate : Bytes → Prop} {swap : Bytes → Bytes}
    {pairs : List (Bytes × Bytes)} {s : Table} {past : Trace}
    (closed : PairedClosure isPairedPrivate swap pairs s past)
    (role : Phase) (privateRole : ordinary role = false)
    (a : Bytes) (relevant : isPairedPrivate a)
    (cached : (s.answers.lookup a).isSome = true)
    (noReuse : prequeryReuse past role a = false) :
    (a,swap a) ∈ pairs := by
  rcases closed a relevant cached with publicFirst | paired
  · have reuse : prequeryReuse past role a = true := by
      simp [prequeryReuse,privateRole,publicFirst]
    rw [reuse] at noReuse
    cases noReuse
  · exact paired

theorem answer_lookup_other {s u : Table} {a q : Bytes} {d : Digest}
    (answer : s.answer a = some (d,u)) (different : q ≠ a) :
    u.answers.lookup q = s.answers.lookup q := by
  unfold Table.answer at answer
  cases cached : s.answers.lookup a with
  | some value =>
      simp only [cached,Option.some.injEq,Prod.mk.injEq] at answer
      obtain ⟨rfl,rfl⟩ := answer
      rfl
  | none =>
      cases fresh : s.fresh with
      | nil => simp [cached,fresh] at answer
      | cons value rest =>
          simp only [cached,fresh,Option.some.injEq,Prod.mk.injEq] at answer
          obtain ⟨rfl,rfl⟩ := answer
          simp [List.lookup_cons,beq_eq_false_iff_ne.mpr different]

/-- Recording a completed private call closes its new cache entry; other
    inputs retain their old closure status. -/
theorem PairedClosure.private_answer
    {isPairedPrivate : Bytes → Prop} {swap : Bytes → Bytes}
    {pairs : List (Bytes × Bytes)} {s u : Table} {past : Trace}
    (closed : PairedClosure isPairedPrivate swap pairs s past)
    (role : Phase) (privateRole : ordinary role = false)
    (a : Bytes) (d : Digest)
    (answer : s.answer a = some (d,u)) :
    PairedClosure isPairedPrivate swap ((a,swap a)::pairs) u
      (⟨role,a,d⟩::past) := by
  intro q relevant cached
  by_cases same : q = a
  · subst q
    exact Or.inr (List.mem_cons_self ..)
  · have oldCached : (s.answers.lookup q).isSome = true := by
      simpa only [answer_lookup_other answer same] using cached
    rcases closed q relevant oldCached with publicFirst | paired
    · left
      have different : a ≠ q := Ne.symm same
      simpa [publicBeforePrivate,privateRole,different]
        using publicFirst
    · exact Or.inr (List.mem_cons_of_mem _ paired)

/-- An ordinary answer preserves closure. A first ordinary insertion must
    have no earlier private row for that key; the concrete sampled-table
    trace invariant will discharge this condition. -/
theorem PairedClosure.ordinary_answer
    {isPairedPrivate : Bytes → Prop} {swap : Bytes → Bytes}
    {pairs : List (Bytes × Bytes)} {s u : Table} {past : Trace}
    (closed : PairedClosure isPairedPrivate swap pairs s past)
    (role : Phase) (ordinaryRole : ordinary role = true)
    (a : Bytes) (d : Digest)
    (answer : s.answer a = some (d,u))
    (noPrivateWhenMiss : s.answers.lookup a = none →
      past.any (fun e => !ordinary e.phase && e.input == a) = false) :
    PairedClosure isPairedPrivate swap pairs u
      (⟨role,a,d⟩::past) := by
  intro q relevant cached
  by_cases same : q = a
  · subst q
    cases prior : s.answers.lookup a with
    | some old =>
        have oldCached : (s.answers.lookup a).isSome = true := by
          simp [prior]
        rcases closed a relevant oldCached with publicFirst | paired
        · left
          simp [publicBeforePrivate,ordinaryRole] at publicFirst ⊢
          exact publicFirst.2
        · exact Or.inr paired
    | none =>
        left
        have noPrivate := noPrivateWhenMiss prior
        simp [publicBeforePrivate,ordinaryRole,noPrivate]
  · have oldCached : (s.answers.lookup q).isSome = true := by
      simpa only [answer_lookup_other answer same] using cached
    rcases closed q relevant oldCached with publicFirst | paired
    · left
      have different : a ≠ q := Ne.symm same
      simpa [publicBeforePrivate,ordinaryRole,different]
        using publicFirst
    · exact Or.inr paired

theorem pairedRows_empty (left right : Table) :
    PairedRows [] left right := by
  intro _ _ member
  cases member

theorem PairedRows.preserve_answers {pairs : List (Bytes × Bytes)}
    {left right nextL nextR : Table}
    (paired : PairedRows pairs left right)
    {aL aR : Bytes} {dL dR : Digest}
    (answerL : left.answer aL = some (dL,nextL))
    (answerR : right.answer aR = some (dR,nextR)) :
    PairedRows pairs nextL nextR := by
  have keepL := answer_keeps_lookup answerL
  have keepR := answer_keeps_lookup answerR
  intro xL xR member
  obtain ⟨d,oldL,oldR⟩ := paired xL xR member
  exact ⟨d,keepL.2 xL d oldL,keepR.2 xR d oldR⟩

/-- Both sides of a newly paired private miss store the same fresh reply, and
    all earlier recorded pairs remain valid. -/
theorem paired_private_fresh_pair {forbidden : List Bytes}
    {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (related : SignRel forbidden sL sR pastL pastR)
    (paired : PairedRows pairs sL sR)
    (role : Phase) (priv : ordinary role = false)
    (aL aR : Bytes) (d : Digest) (rest : List Digest)
    (missL : sL.answers.lookup aL = none)
    (missR : sR.answers.lookup aR = none)
    (freshL : sL.fresh = d :: rest) :
    ∃ nextL nextR,
      sL.answer aL = some (d,nextL) ∧
      sR.answer aR = some (d,nextR) ∧
      SignRel (aL :: aR :: forbidden) nextL nextR
        (⟨role,aL,d⟩::pastL) (⟨role,aR,d⟩::pastR) ∧
      PairedRows ((aL,aR)::pairs) nextL nextR := by
  obtain ⟨nextL,nextR,answerL,answerR,nextRel⟩ :=
    related.private_fresh_pair role priv aL aR d rest missL missR freshL
  have old := paired.preserve_answers answerL answerR
  have storedL := (answer_keeps_lookup answerL).1
  have storedR := (answer_keeps_lookup answerR).1
  refine ⟨nextL,nextR,answerL,answerR,nextRel,?_⟩
  intro xL xR member
  rcases List.mem_cons.mp member with first | prior
  · cases first
    exact ⟨d,storedL,storedR⟩
  · exact old xL xR prior

/-- A repeated private call at a recorded pair replays the same digest on
    both sides, keeps both tables unchanged, and preserves `SignRel`. -/
theorem paired_private_cached_pair {forbidden : List Bytes}
    {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (related : SignRel forbidden sL sR pastL pastR)
    (paired : PairedRows pairs sL sR)
    (role : Phase) (priv : ordinary role = false)
    (aL aR : Bytes) (member : (aL,aR) ∈ pairs) :
    ∃ d,
      sL.answer aL = some (d,sL) ∧
      sR.answer aR = some (d,sR) ∧
      SignRel forbidden sL sR
        (⟨role,aL,d⟩::pastL) (⟨role,aR,d⟩::pastR) ∧
      PairedRows pairs sL sR := by
  obtain ⟨d,cachedL,cachedR⟩ := paired aL aR member
  obtain ⟨answerL,answerR,nextRel⟩ :=
    related.private_cached_pair role priv aL aR d cachedL cachedR
  exact ⟨d,answerL,answerR,nextRel,paired⟩

/-- One-sided cached status plus closure yields the paired cached replay.
    The source classifier and `swap` law remain concrete-signer obligations. -/
theorem paired_private_cached_of_closure
    {isPairedPrivate : Bytes → Prop} {swap : Bytes → Bytes}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (related : SignRel forbidden sL sR pastL pastR)
    (paired : PairedRows pairs sL sR)
    (closedL : PairedClosure isPairedPrivate swap pairs sL pastL)
    (role : Phase) (privateRole : ordinary role = false)
    (aL : Bytes) (relevant : isPairedPrivate aL)
    (cachedL : (sL.answers.lookup aL).isSome = true)
    (noReuseL : prequeryReuse pastL role aL = false) :
    ∃ d,
      sL.answer aL = some (d,sL) ∧
      sR.answer (swap aL) = some (d,sR) ∧
      SignRel forbidden sL sR
        (⟨role,aL,d⟩::pastL)
        (⟨role,swap aL,d⟩::pastR) ∧
      PairedRows pairs sL sR := by
  have member := closedL.cached_pair role privateRole aL relevant cachedL noReuseL
  exact paired_private_cached_pair related paired role privateRole
    aL (swap aL) member

end Shrincs.Security.ROM.FirstHidden
