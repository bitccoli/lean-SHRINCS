import Proofs.SeedCoupling

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- The live cross-world state for adaptive signing. In addition to agreeing
    away from changed private keys, both tables retain all earlier public
    answers. That cache fact is needed to show that a fresh private miss
    cannot introduce a previously queried public key into `forbidden`. -/
structure SignRel (forbidden : List Bytes) (sL sR : Table)
    (pastL pastR : Trace) : Prop where
  away : TableAway forbidden sL sR
  sameLength : pastL.length = pastR.length
  sameOrd : (pastL.filter fun e => ordinary e.phase) =
    (pastR.filter fun e => ordinary e.phase)
  publicCachedL : ∀ e ∈ pastL, ordinary e.phase = true →
    sL.answers.lookup e.input = some e.output
  publicCachedR : ∀ e ∈ pastR, ordinary e.phase = true →
    sR.answers.lookup e.input = some e.output
  forbiddenUnseenL : ∀ a ∈ forbidden,
    a ∉ (pastL.filter fun e => ordinary e.phase).map Entry.input
  forbiddenUnseenR : ∀ a ∈ forbidden,
    a ∉ (pastR.filter fun e => ordinary e.phase).map Entry.input

private theorem answer_keeps_lookup {s u : Table} {a : Bytes} {d : Digest}
    (answer : s.answer a = some (d,u)) :
    u.answers.lookup a = some d ∧
    ∀ key value, s.answers.lookup key = some value →
      u.answers.lookup key = some value := by
  unfold Table.answer at answer
  cases cached : s.answers.lookup a with
  | some value =>
      simp only [cached,Option.some.injEq,Prod.mk.injEq] at answer
      obtain ⟨rfl,rfl⟩ := answer
      exact ⟨cached,fun _ _ h => h⟩
  | none =>
      cases fresh : s.fresh with
      | nil => simp [cached,fresh] at answer
      | cons value rest =>
          simp only [cached,fresh,Option.some.injEq,Prod.mk.injEq] at answer
          obtain ⟨rfl,rfl⟩ := answer
          constructor
          · exact List.lookup_cons_self
          · intro key output prior
            have ne : key ≠ a := by
              intro eq
              subst key
              rw [cached] at prior
              cases prior
            simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,prior]

private theorem public_input_of_member {past : Trace} {a : Bytes}
    (member : a ∈ (past.filter fun e => ordinary e.phase).map Entry.input) :
    ∃ e ∈ past, ordinary e.phase = true ∧ e.input = a := by
  obtain ⟨e,he,eq⟩ := List.mem_map.mp member
  obtain ⟨inPast,ord⟩ := List.mem_filter.mp he
  exact ⟨e,inPast,ord,eq⟩

/-- A private miss is necessarily absent from the previous public input
    list when that list is backed by the current cache. -/
theorem SignRel.fresh_private_unseenL {forbidden : List Bytes}
    {sL sR : Table} {pastL pastR : Trace}
    (related : SignRel forbidden sL sR pastL pastR)
    {a : Bytes} (miss : sL.answers.lookup a = none) :
    a ∉ (pastL.filter fun e => ordinary e.phase).map Entry.input := by
  intro member
  obtain ⟨e,he,ord,eq⟩ := public_input_of_member member
  have cached := related.publicCachedL e he ord
  rw [eq,miss] at cached
  cases cached

theorem SignRel.fresh_private_unseenR {forbidden : List Bytes}
    {sL sR : Table} {pastL pastR : Trace}
    (related : SignRel forbidden sL sR pastL pastR)
    {a : Bytes} (miss : sR.answers.lookup a = none) :
    a ∉ (pastR.filter fun e => ordinary e.phase).map Entry.input := by
  intro member
  obtain ⟨e,he,ord,eq⟩ := public_input_of_member member
  have cached := related.publicCachedR e he ord
  rw [eq,miss] at cached
  cases cached

/-- Cache coverage turns a private miss into a proof that the joint game does
    not stop for reuse of an earlier public prequery at this call. -/
theorem SignRel.no_reuse_of_missL {forbidden : List Bytes}
    {sL sR : Table} {pastL pastR : Trace}
    (related : SignRel forbidden sL sR pastL pastR)
    (role : Phase) {a : Bytes}
    (miss : sL.answers.lookup a = none) :
    prequeryReuse pastL role a = false := by
  have unseen := related.fresh_private_unseenL miss
  have noPublic : pastL.any (fun e => ordinary e.phase && e.input == a) = false := by
    by_cases h : pastL.any (fun e => ordinary e.phase && e.input == a) = true
    · obtain ⟨e,member,condition⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true,beq_iff_eq] at condition
      obtain ⟨ord,eq⟩ := condition
      apply False.elim (unseen (List.mem_map.mpr
        ⟨e,List.mem_filter.mpr ⟨member,ord⟩,eq⟩))
    · cases value : pastL.any (fun e => ordinary e.phase && e.input == a) <;>
        simp_all
  simp [prequeryReuse,publicBeforePrivate,noPublic]

theorem SignRel.no_reuse_of_missR {forbidden : List Bytes}
    {sL sR : Table} {pastL pastR : Trace}
    (related : SignRel forbidden sL sR pastL pastR)
    (role : Phase) {a : Bytes}
    (miss : sR.answers.lookup a = none) :
    prequeryReuse pastR role a = false := by
  have unseen := related.fresh_private_unseenR miss
  have noPublic : pastR.any (fun e => ordinary e.phase && e.input == a) = false := by
    by_cases h : pastR.any (fun e => ordinary e.phase && e.input == a) = true
    · obtain ⟨e,member,condition⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true,beq_iff_eq] at condition
      obtain ⟨ord,eq⟩ := condition
      apply False.elim (unseen (List.mem_map.mpr
        ⟨e,List.mem_filter.mpr ⟨member,ord⟩,eq⟩))
    · cases value : pastR.any (fun e => ordinary e.phase && e.input == a) <;>
        simp_all
  simp [prequeryReuse,publicBeforePrivate,noPublic]

/-- Paired private misses preserve the full adaptive relation. The earlier
    public-cache clauses discharge the new forbidden-input side condition. -/
theorem SignRel.private_fresh_pair {forbidden : List Bytes}
    {sL sR : Table} {pastL pastR : Trace}
    (related : SignRel forbidden sL sR pastL pastR)
    (role : Phase) (priv : ordinary role = false)
    (aL aR : Bytes) (d : Digest) (rest : List Digest)
    (missL : sL.answers.lookup aL = none)
    (missR : sR.answers.lookup aR = none)
    (freshL : sL.fresh = d :: rest) :
    ∃ nextL nextR,
      sL.answer aL = some (d,nextL) ∧
      sR.answer aR = some (d,nextR) ∧
      SignRel (aL :: aR :: forbidden) nextL nextR
        (⟨role,aL,d⟩::pastL) (⟨role,aR,d⟩::pastR) := by
  obtain ⟨nextL,nextR,ansL,ansR,away⟩ :=
    TableAway.private_fresh_pair forbidden related.away
      aL aR d rest missL missR freshL
  have keepL := answer_keeps_lookup ansL
  have keepR := answer_keeps_lookup ansR
  have sameInputs :
      ((pastL.filter fun e => ordinary e.phase).map Entry.input) =
      ((pastR.filter fun e => ordinary e.phase).map Entry.input) :=
    congrArg (List.map Entry.input) related.sameOrd
  have unseenLaL := related.fresh_private_unseenL missL
  have unseenRaR := related.fresh_private_unseenR missR
  have unseenLaR :
      aR ∉ (pastL.filter fun e => ordinary e.phase).map Entry.input := by
    rw [sameInputs]
    exact unseenRaR
  have unseenRaL :
      aL ∉ (pastR.filter fun e => ordinary e.phase).map Entry.input := by
    rw [← sameInputs]
    exact unseenLaL
  refine ⟨nextL,nextR,ansL,ansR,⟨away,?_,?_,?_,?_,?_,?_⟩⟩
  · simp [related.sameLength]
  · simpa [priv] using related.sameOrd
  · intro e member ord
    rcases List.mem_cons.mp member with first | later
    · subst e
      simp [priv] at ord
    · exact keepL.2 _ _ (related.publicCachedL e later ord)
  · intro e member ord
    rcases List.mem_cons.mp member with first | later
    · subst e
      simp [priv] at ord
    · exact keepR.2 _ _ (related.publicCachedR e later ord)
  · intro a member
    simp only [List.filter_cons,priv]
    rcases List.mem_cons.mp member with first | later
    · subst a; exact unseenLaL
    · rcases List.mem_cons.mp later with second | old
      · subst a; exact unseenLaR
      · exact related.forbiddenUnseenL a old
  · intro a member
    simp only [List.filter_cons,priv]
    rcases List.mem_cons.mp member with first | later
    · subst a; exact unseenRaL
    · rcases List.mem_cons.mp later with second | old
      · subst a; exact unseenRaR
      · exact related.forbiddenUnseenR a old

/-- Paired cached private calls preserve the relation without widening its
    forbidden set or consuming a tape entry. -/
theorem SignRel.private_cached_pair {forbidden : List Bytes}
    {sL sR : Table} {pastL pastR : Trace}
    (related : SignRel forbidden sL sR pastL pastR)
    (role : Phase) (priv : ordinary role = false)
    (aL aR : Bytes) (d : Digest)
    (cachedL : sL.answers.lookup aL = some d)
    (cachedR : sR.answers.lookup aR = some d) :
    sL.answer aL = some (d,sL) ∧
    sR.answer aR = some (d,sR) ∧
    SignRel forbidden sL sR
      (⟨role,aL,d⟩::pastL) (⟨role,aR,d⟩::pastR) := by
  obtain ⟨ansL,ansR,away⟩ :=
    TableAway.private_cached_pair forbidden related.away
      aL aR d cachedL cachedR
  refine ⟨ansL,ansR,⟨away,?_,?_,?_,?_,?_,?_⟩⟩
  · simp [related.sameLength]
  · simpa [priv] using related.sameOrd
  · intro e member ord
    rcases List.mem_cons.mp member with first | later
    · subst e; simp [priv] at ord
    · exact related.publicCachedL e later ord
  · intro e member ord
    rcases List.mem_cons.mp member with first | later
    · subst e; simp [priv] at ord
    · exact related.publicCachedR e later ord
  · intro a member
    simpa [priv] using related.forbiddenUnseenL a member
  · intro a member
    simpa [priv] using related.forbiddenUnseenR a member

/-- A common private input outside the divergent cache keys has the same
    answer on both sides, whether it is cached or consumes a fresh draw. -/
theorem SignRel.private_same_pair {forbidden : List Bytes}
    {sL sR : Table} {pastL pastR : Trace}
    (related : SignRel forbidden sL sR pastL pastR)
    (role : Phase) (priv : ordinary role = false)
    (a : Bytes) (outside : a ∉ forbidden) :
    (sL.answer a = none ∧ sR.answer a = none) ∨
    ∃ d nextL nextR,
      sL.answer a = some (d,nextL) ∧
      sR.answer a = some (d,nextR) ∧
      SignRel forbidden nextL nextR
        (⟨role,a,d⟩::pastL) (⟨role,a,d⟩::pastR) := by
  rcases TableAway.answer forbidden related.away a outside with empty | paired
  · exact Or.inl empty
  · obtain ⟨d,nextL,nextR,ansL,ansR,awayNext⟩ := paired
    have keepL := answer_keeps_lookup ansL
    have keepR := answer_keeps_lookup ansR
    refine Or.inr ⟨d,nextL,nextR,ansL,ansR,
      ⟨awayNext,?_,?_,?_,?_,?_,?_⟩⟩
    · simp [related.sameLength]
    · simpa [priv] using related.sameOrd
    · intro e member ordE
      rcases List.mem_cons.mp member with first | later
      · subst e; simp [priv] at ordE
      · exact keepL.2 _ _ (related.publicCachedL e later ordE)
    · intro e member ordE
      rcases List.mem_cons.mp member with first | later
      · subst e; simp [priv] at ordE
      · exact keepR.2 _ _ (related.publicCachedR e later ordE)
    · intro b member
      simpa [priv] using related.forbiddenUnseenL b member
    · intro b member
      simpa [priv] using related.forbiddenUnseenR b member

theorem SignRel.private_same_joint_pair {forbidden : List Bytes}
    {sL sR : Table} {pastL pastR : Trace}
    (related : SignRel forbidden sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (role : Phase) (priv : ordinary role = false)
    (a : Bytes) (outside : a ∉ forbidden)
    (reuseL : prequeryReuse pastL role a = false)
    (reuseR : prequeryReuse pastR role a = false) :
    (jointStopped releaseL (query role a) sL pastL = .exhausted pastL ∧
      jointStopped releaseR (query role a) sR pastR = .exhausted pastR) ∨
    ∃ d nextL nextR,
      jointStopped releaseL (query role a) sL pastL =
        .done d (⟨role,a,d⟩::pastL) ∧
      jointStopped releaseR (query role a) sR pastR =
        .done d (⟨role,a,d⟩::pastR) ∧
      SignRel forbidden nextL nextR
        (⟨role,a,d⟩::pastL) (⟨role,a,d⟩::pastR) := by
  rcases related.private_same_pair role priv a outside with empty | paired
  · exact Or.inl ⟨by simp [query,jointStopped,hidden,priv,reuseL,empty.1],
      by simp [query,jointStopped,hidden,priv,reuseR,empty.2]⟩
  · obtain ⟨d,nextL,nextR,answerL,answerR,nextRel⟩ := paired
    exact Or.inr ⟨d,nextL,nextR,
      by simp [query,jointStopped,hidden,priv,reuseL,answerL],
      by simp [query,jointStopped,hidden,priv,reuseR,answerR],nextRel⟩

/-- A common ordinary query outside the forbidden set either exhausts both
    tapes or extends the adaptive relation with the same public row. -/
theorem SignRel.ordinary_pair {forbidden : List Bytes}
    {sL sR : Table} {pastL pastR : Trace}
    (related : SignRel forbidden sL sR pastL pastR)
    (role : Phase) (ord : ordinary role = true)
    (a : Bytes) (away : a ∉ forbidden) :
    (sL.answer a = none ∧ sR.answer a = none) ∨
    ∃ d nextL nextR,
      sL.answer a = some (d,nextL) ∧
      sR.answer a = some (d,nextR) ∧
      SignRel forbidden nextL nextR
        (⟨role,a,d⟩::pastL) (⟨role,a,d⟩::pastR) := by
  rcases TableAway.answer forbidden related.away a away with empty | paired
  · exact Or.inl empty
  · obtain ⟨d,nextL,nextR,ansL,ansR,awayNext⟩ := paired
    have keepL := answer_keeps_lookup ansL
    have keepR := answer_keeps_lookup ansR
    refine Or.inr ⟨d,nextL,nextR,ansL,ansR,
      ⟨awayNext,?_,?_,?_,?_,?_,?_⟩⟩
    · simp [related.sameLength]
    · simpa [ord] using related.sameOrd
    · intro e member ordE
      rcases List.mem_cons.mp member with first | later
      · subst e; exact keepL.1
      · exact keepL.2 _ _ (related.publicCachedL e later ordE)
    · intro e member ordE
      rcases List.mem_cons.mp member with first | later
      · subst e; exact keepR.1
      · exact keepR.2 _ _ (related.publicCachedR e later ordE)
    · intro b member seen
      simp only [List.filter_cons,ord,ite_true,List.map_cons,
        List.mem_cons] at seen
      rcases seen with same | old
      · subst b; exact away member
      · exact related.forbiddenUnseenL b member old
    · intro b member seen
      simp only [List.filter_cons,ord,ite_true,List.map_cons,
        List.mem_cons] at seen
      rcases seen with same | old
      · subst b; exact away member
      · exact related.forbiddenUnseenR b member old

/-- Seed-resampled depth-eight keygens establish the adaptive relation at
    the beginning of the adversary interaction. Keygen rows are private, so
    neither past contains a public query. -/
theorem depth8_seed_initial_signRel
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : Work.bxKeygenDraws ≤ ds.length)
    {k₁ k₂ : StatefulSecretKey} {tr₁ tr₂ : Trace} {t₁ t₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂)) :
    k₁.publicKey = k₂.publicKey ∧
    SignRel (cacheDivergences t₁ t₂) t₁ t₂ tr₁.reverse tr₂.reverse := by
  obtain ⟨samePk,sameLen,away⟩ :=
    depth8_seed_keygen_coupled sk₁ sk₂ prf₁ prf₂ seed layout
      depth length run₁ run₂
  have private₁ := privOnly_trace_not_ord
    (privOnly_generateKey sk₁ prf₁ seed layout) run₁
  have private₂ := privOnly_trace_not_ord
    (privOnly_generateKey sk₂ prf₂ seed layout) run₂
  have empty₁ : (tr₁.reverse.filter fun e => ordinary e.phase) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he ord
    rw [private₁ e (List.mem_reverse.mp he)] at ord
    cases ord
  have empty₂ : (tr₂.reverse.filter fun e => ordinary e.phase) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he ord
    rw [private₂ e (List.mem_reverse.mp he)] at ord
    cases ord
  refine ⟨samePk,⟨away,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa using sameLen
  · rw [empty₁,empty₂]
  · intro e he ord
    have priv := private₁ e (List.mem_reverse.mp he)
    rw [ord] at priv
    cases priv
  · intro e he ord
    have priv := private₂ e (List.mem_reverse.mp he)
    rw [ord] at priv
    cases priv
  · intro a member
    rw [empty₁]
    simp
  · intro a member
    rw [empty₂]
    simp

end Shrincs.Security.ROM.FirstHidden
