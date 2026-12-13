import Proofs.UxSignResampling
import Proofs.FirstHidden

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Work
set_option maxRecDepth 4096

/-! ### Public query list of a stopped execution -/

/-- The chronological list of ordinary (public) queries made by `stopped false release`,
    including the final hitting query if the run stops at a hit. -/
def stoppedPublicQueries (release : Disclosure) : Query α → Table → Trace → List Bytes
  | .done _, _, _ => []
  | .ask role a next, s, past =>
    if hidden release past s role a then [a]
    else
      match s.answer a with
      | none => []
      | some (d, u) =>
        let rest := stoppedPublicQueries release (next d) u (⟨role, a, d⟩ :: past)
        if ordinary role then a :: rest else rest

/-- If a stopped execution hits input `a`, then `a` appears in `stoppedPublicQueries`. -/
theorem stopped_hit_mem_publicQueries (release : Disclosure) (p : Query α)
    (s : Table) (past : Trace) {hPast : Trace} {hRole : Phase} {hInput : Bytes}
    (hit : stopped false release p s past = .hit hPast hRole hInput) :
    hInput ∈ stoppedPublicQueries release p s past := by
  induction p generalizing s past with
  | done _ => cases hit
  | ask role a next ih =>
      simp only [stopped,Bool.false_and,Bool.false_eq_true,ite_false] at hit
      by_cases h : hidden release past s role a = true
      · simp only [h,ite_true,Outcome.hit.injEq] at hit
        obtain ⟨_,_,rfl⟩ := hit
        simp [stoppedPublicQueries,h]
      · simp only [h] at hit
        cases ans : s.answer a with
        | none => simp [ans] at hit
        | some v =>
            simp only [ans] at hit
            have tail := ih v.1 v.2 (⟨role,a,v.1⟩ :: past) hit
            simp only [stoppedPublicQueries,h,ans]
            cases ordinary role
            · exact tail
            · exact List.mem_cons_of_mem _ tail

/-- On any completed sample, `stoppedPublicQueries` has length at most the full trace length. -/
theorem stoppedPublicQueries_length_le (release : Disclosure) {p : Query α}
    {s last : Table} {x : α} {tr : Trace} (past : Trace)
    (run : p.sample s = some (x, tr, last)) :
    (stoppedPublicQueries release p s past).length ≤ tr.length := by
  induction p generalizing s last x tr past with
  | done _ =>
      cases run
      exact Nat.le_refl 0
  | ask role a next ih =>
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,ans,⟨y,es,ft⟩,sub,eq⟩ := run
      cases eq
      simp only [stoppedPublicQueries]
      by_cases h : hidden release past s role a = true
      · simp [h]
      · simp only [h,ans]
        have tail := ih d (⟨role,a,d⟩ :: past) sub
        dsimp only at tail
        cases ordinary role <;> simp <;> omega

/-! ### Generic Canonical-Run Fiber Counting Lemma -/

private theorem prefix_le_eq {xs ys : List α}
    (hpre : xs <+: ys ∨ ys <+: xs) (hlen : xs.length ≤ ys.length) :
    xs <+: ys := by
  rcases hpre with h | h
  · exact h
  · obtain ⟨t,ht⟩ := h
    have htlen : t.length = 0 := by
      have := congrArg List.length ht
      simp only [List.length_append] at this
      omega
    have htnil : t = [] := List.eq_nil_of_length_eq_zero htlen
    rw [htnil,List.append_nil] at ht
    rw [ht]
    exact List.prefix_refl xs

private theorem exists_max_len {α : Type} (qs : α → List Bytes)
    (xs : List α) (ne : xs ≠ []) :
    ∃ m ∈ xs, ∀ x ∈ xs, (qs x).length ≤ (qs m).length := by
  induction xs with
  | nil => exact False.elim (ne rfl)
  | cons a xs ih =>
      cases xs with
      | nil => exact ⟨a,List.mem_cons_self,fun x hx => by simp at hx; subst hx; exact Nat.le_refl _⟩
      | cons b rest =>
          obtain ⟨m,hm,hmax⟩ := ih (by simp)
          by_cases h : (qs a).length ≤ (qs m).length
          · refine ⟨m,List.mem_cons_of_mem _ hm,fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact h
            · exact hmax x hx'
          · refine ⟨a,List.mem_cons_self,fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Nat.le_refl _
            · exact Nat.le_trans (hmax x hx') (by omega)

private theorem countP_any_le_sum {α β : Type} (xs : List α) (ys : List β)
    (p : α → β → Bool) :
    xs.countP (fun x => ys.any (p x)) ≤ (ys.map (fun y => xs.countP (fun x => p x y))).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
      have union (zs : List α) (f g : α → Bool) :
          zs.countP (fun z => f z || g z) ≤ zs.countP f + zs.countP g := by
        induction zs with
        | nil => simp
        | cons z zs ihz =>
            cases hf : f z <;> cases hg : g z <;> simp [hf,hg] <;> omega
      simp only [List.any_cons,List.map_cons,List.sum_cons]
      exact Nat.le_trans (union xs _ _) (Nat.add_le_add_left ih _)

/-- **Canonical-run fiber bound:**
    Suppose every element `d ∈ fiber` with `good d = true` has a public query
    list `qs d` of length `≤ L`, any two `good` elements have prefix-comparable
    query lists, any hitting `good` element satisfies `matchKey d q = true` for
    some `q ∈ qs d`, and each fixed `q` matches at most `K` elements of `fiber`.
    Then at most `L * K` elements of `fiber` can hit. -/
theorem canonical_fiber_bound {α : Type} (fiber : List α)
    (good : α → Bool) (qs : α → List Bytes) (hit : α → Bool)
    (matchKey : α → Bytes → Bool) (L K : Nat)
    (lenBound : ∀ d ∈ fiber, good d = true → (qs d).length ≤ L)
    (comparable : ∀ d₁ ∈ fiber, ∀ d₂ ∈ fiber, good d₁ = true → good d₂ = true →
      qs d₁ <+: qs d₂ ∨ qs d₂ <+: qs d₁)
    (hitWitness : ∀ d ∈ fiber, good d = true → hit d = true →
      ∃ q ∈ qs d, matchKey d q = true)
    (perQuery : ∀ q : Bytes, fiber.countP (fun d => matchKey d q) ≤ K) :
    fiber.countP (fun d => good d && hit d) ≤ L * K := by
  let goods := fiber.filter good
  by_cases hEmpty : goods = []
  · have hzero : fiber.countP (fun d => good d && hit d) = 0 := by
      apply List.countP_eq_zero.mpr
      intro d hd hgh
      have hg : good d = true := (Bool.and_eq_true_iff.mp hgh).1
      have hmem : d ∈ goods := List.mem_filter.mpr ⟨hd,hg⟩
      rw [hEmpty] at hmem
      cases hmem
    rw [hzero]
    exact Nat.zero_le _
  · obtain ⟨m,hm,hmax⟩ := exists_max_len qs goods hEmpty
    obtain ⟨hmFiber,hmGood⟩ := List.mem_filter.mp hm
    have hsub : ∀ d ∈ fiber, (good d && hit d) = true → (qs m).any (matchKey d) = true := by
      intro d hd hgh
      obtain ⟨hg,hh⟩ := Bool.and_eq_true_iff.mp hgh
      obtain ⟨q,hq,hmatch⟩ := hitWitness d hd hg hh
      have hlen : (qs d).length ≤ (qs m).length :=
        hmax d (List.mem_filter.mpr ⟨hd,hg⟩)
      have hpre : qs d <+: qs m :=
        prefix_le_eq (comparable d hd m hmFiber hg hmGood) hlen
      exact List.any_eq_true.mpr ⟨q,List.IsPrefix.subset hpre hq,hmatch⟩
    have h1 := List.countP_mono_left hsub
    have h2 := countP_any_le_sum fiber (qs m) matchKey
    have h3 : ((qs m).map (fun q => fiber.countP (fun d => matchKey d q))).sum ≤
        (qs m).length * K := by
      have aux (ys : List Bytes) :
          (ys.map (fun q => fiber.countP (fun d => matchKey d q))).sum ≤ ys.length * K := by
        induction ys with
        | nil => simp
        | cons y ys ih =>
            simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
            have hy := perQuery y
            omega
      exact aux (qs m)
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3
      (Nat.mul_le_mul_right K (lenBound m hmFiber hmGood))))

/-! ### Stopped-Execution Coupling under `TableAway` -/

/-- A query program whose every oracle call is `ordinary` (direct or verification). -/
inductive OrdOnly : Query α → Prop where
  | done (x : α) : OrdOnly (.done x)
  | ask {role : Phase} {a : Bytes} {next : Digest → Query α}
      (ord : ordinary role = true) (rest : ∀ d, OrdOnly (next d)) :
      OrdOnly (.ask role a next)

private theorem ordInputs_any_eq {pastL pastR : Trace} {a : Bytes}
    (same : (pastL.filter (fun e => ordinary e.phase)).map Entry.input =
            (pastR.filter (fun e => ordinary e.phase)).map Entry.input) :
    pastL.any (fun e => ordinary e.phase && e.input == a) =
    pastR.any (fun e => ordinary e.phase && e.input == a) := by
  have iff_mem (tr : Trace) :
      tr.any (fun e => ordinary e.phase && e.input == a) = true ↔
        a ∈ (tr.filter (fun e => ordinary e.phase)).map Entry.input := by
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.mem_map,List.mem_filter]
    constructor
    · rintro ⟨e,he,ho,rfl⟩
      exact ⟨e,⟨he,ho⟩,rfl⟩
    · rintro ⟨e,⟨he,ho⟩,rfl⟩
      exact ⟨e,he,ho,rfl⟩
  cases hL : pastL.any (fun e => ordinary e.phase && e.input == a) <;>
    cases hR : pastR.any (fun e => ordinary e.phase && e.input == a)
  · rfl
  · exfalso
    have hmem := (iff_mem pastR).mp hR
    rw [← same] at hmem
    have hL' := (iff_mem pastL).mpr hmem
    rw [hL] at hL'
    cases hL'
  · exfalso
    have hmem := (iff_mem pastL).mp hL
    rw [same] at hmem
    have hR' := (iff_mem pastR).mpr hmem
    rw [hR] at hR'
    cases hR'
  · rfl

private theorem answer_preserves_isSome {s u : Table} {a b : Bytes} {d : Digest}
    (ans : s.answer a = some (d, u))
    (h : (s.answers.lookup b).isSome = true) :
    (u.answers.lookup b).isSome = true := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
  unfold Table.answer at ans
  cases hl : s.answers.lookup a with
  | some d' =>
      simp only [hl,Option.some.injEq,Prod.mk.injEq] at ans
      rcases ans with ⟨_,rfl⟩
      simp [hv]
  | none =>
      cases hf : s.fresh with
      | nil => simp [hl,hf] at ans
      | cons df rest =>
          simp only [hl,hf,Option.some.injEq,Prod.mk.injEq] at ans
          rcases ans with ⟨_,rfl⟩
          by_cases eq : b = a
          · subst eq; simp [hv] at hl
          · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,hv]

/-- Whenever two tables satisfy `TableAway forbidden sL sR`, every key in `forbidden`
    is cached on at least one side and never released by `releaseL`/`releaseR`, and
    `releaseL`/`releaseR` agree outside `forbidden` at equal trace lengths, any
    `OrdOnly` query program produces prefix-comparable `stoppedPublicQueries`. -/
theorem stopped_ordinary_prefix_comparable (forbidden : List Bytes)
    (releaseL releaseR : Disclosure) {p : Query α} (hOrd : OrdOnly p)
    {sL sR : Table} {pastL pastR : Trace}
    (away : TableAway forbidden sL sR)
    (samePastLen : pastL.length = pastR.length)
    (sameOrd : (pastL.filter (fun e => ordinary e.phase)).map Entry.input =
               (pastR.filter (fun e => ordinary e.phase)).map Entry.input)
    (forbCached : ∀ a ∈ forbidden,
      (sL.answers.lookup a).isSome = true ∨ (sR.answers.lookup a).isSome = true)
    (forbUnseen : ∀ a ∈ forbidden,
      a ∉ (pastL.filter (fun e => ordinary e.phase)).map Entry.input)
    (forbUnreleasedL : ∀ pL a, a ∈ forbidden → releaseL pL a = false)
    (forbUnreleasedR : ∀ pR a, a ∈ forbidden → releaseR pR a = false)
    (relAgree : ∀ pL pR a, pL.length = pR.length →
      a ∉ forbidden → releaseL pL a = releaseR pR a) :
    stoppedPublicQueries releaseL p sL pastL <+: stoppedPublicQueries releaseR p sR pastR ∨
    stoppedPublicQueries releaseR p sR pastR <+: stoppedPublicQueries releaseL p sL pastL := by
  induction hOrd generalizing sL sR pastL pastR with
  | done _ => exact Or.inl (List.prefix_refl [])
  | @ask role a next hord rest ih =>
      by_cases hForb : a ∈ forbidden
      · have hNotInOrdL : pastL.any (fun e => ordinary e.phase && e.input == a) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          apply forbUnseen a hForb
          simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
          obtain ⟨e,he,ho,rfl⟩ := h
          exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,ho⟩,rfl⟩
        have hNotInOrdR : pastR.any (fun e => ordinary e.phase && e.input == a) = false := by
          rw [← ordInputs_any_eq sameOrd]; exact hNotInOrdL
        rcases forbCached a hForb with hL | hR
        · have hHitL : hidden releaseL pastL sL role a = true := by
            simp [hidden,visible,hord,forbUnreleasedL pastL a hForb,hNotInOrdL,hL]
          by_cases hHitR : hidden releaseR pastR sR role a = true
          · simp only [stoppedPublicQueries,hHitL,hHitR,ite_true]
            exact Or.inl (List.prefix_refl [a])
          · simp only [stoppedPublicQueries,hHitL,hHitR,ite_true]
            cases hAnsR : sR.answer a with
            | none => exact Or.inr List.nil_prefix
            | some vR =>
                simp only [hord,ite_true]
                exact Or.inl ⟨_,rfl⟩
        · have hHitR : hidden releaseR pastR sR role a = true := by
            simp [hidden,visible,hord,forbUnreleasedR pastR a hForb,hNotInOrdR,hR]
          by_cases hHitL : hidden releaseL pastL sL role a = true
          · simp only [stoppedPublicQueries,hHitL,hHitR,ite_true]
            exact Or.inl (List.prefix_refl [a])
          · simp only [stoppedPublicQueries,hHitL,hHitR,ite_true]
            cases hAnsL : sL.answer a with
            | none => exact Or.inl List.nil_prefix
            | some vL =>
                simp only [hord,ite_true]
                exact Or.inr ⟨_,rfl⟩
      · have hLook := away.lookup a hForb
        have hRel := relAgree pastL pastR a samePastLen hForb
        have hOrdEq := ordInputs_any_eq (a := a) sameOrd
        have hHitEq : hidden releaseL pastL sL role a = hidden releaseR pastR sR role a := by
          simp [hidden,visible,hRel,hOrdEq,hLook]
        by_cases hHit : hidden releaseL pastL sL role a = true
        · have hHitR : hidden releaseR pastR sR role a = true := hHitEq.symm.trans hHit
          simp [stoppedPublicQueries,hHit,hHitR]
        · have hHitL : hidden releaseL pastL sL role a = false := Bool.eq_false_iff.mpr hHit
          have hHitR : hidden releaseR pastR sR role a = false := hHitEq.symm.trans hHitL
          simp only [stoppedPublicQueries,hHitL,hHitR,Bool.false_eq_true,ite_false]
          rcases TableAway.answer forbidden away a hForb with ⟨hNoneL,hNoneR⟩ |
              ⟨d,uL,uR,hAnsL,hAnsR,nextAway⟩
          · simp [hNoneL,hNoneR]
          · simp only [hAnsL,hAnsR,hord,ite_true]
            have nextOrd :
                ((⟨role,a,d⟩::pastL).filter (fun e => ordinary e.phase)).map Entry.input =
                ((⟨role,a,d⟩::pastR).filter (fun e => ordinary e.phase)).map Entry.input := by
              simp [hord,sameOrd]
            have nextUnseen : ∀ b ∈ forbidden,
                b ∉ ((⟨role,a,d⟩::pastL).filter (fun e => ordinary e.phase)).map Entry.input := by
              intro b hb mem
              simp only [List.filter_cons,hord,ite_true,List.map_cons,List.mem_cons] at mem
              rcases mem with rfl | old
              · exact hForb hb
              · exact forbUnseen b hb old
            have nextCached : ∀ b ∈ forbidden,
                (uL.answers.lookup b).isSome = true ∨ (uR.answers.lookup b).isSome = true := by
              intro b hb
              rcases forbCached b hb with hL | hR
              · exact Or.inl (answer_preserves_isSome hAnsL hL)
              · exact Or.inr (answer_preserves_isSome hAnsR hR)
            have htail := ih d nextAway (by simp [samePastLen]) nextOrd nextCached nextUnseen
            rcases htail with h | h
            · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl,h⟩)
            · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl,h⟩)

/-! ### Private-only subprograms and full `interact >>= finish` coupling -/

/-- A query program whose every oracle call is private (`keygen` or `signing`). -/
inductive PrivOnly : Query α → Prop where
  | done (x : α) : PrivOnly (.done x)
  | ask {role : Phase} {a : Bytes} {next : Digest → Query α}
      (priv : ordinary role = false) (rest : ∀ d, PrivOnly (next d)) :
      PrivOnly (.ask role a next)

theorem PrivOnly.bind {p : Query α} {f : α → Query β}
    (hp : PrivOnly p) (hf : ∀ x, PrivOnly (f x)) : PrivOnly (p >>= f) := by
  induction hp with
  | done x => exact hf x
  | ask priv _ ih => exact .ask priv (fun d => ih d)

theorem PrivOnly.map {f : α → β} {p : Query α} (hp : PrivOnly p) : PrivOnly (f <$> p) :=
  hp.bind (fun _ => .done _)

theorem PrivOnly.mapM {xs : List α} {f : α → Query β}
    (h : ∀ x, PrivOnly (f x)) : PrivOnly (xs.mapM f) := by
  induction xs with
  | nil => exact .done []
  | cons x xs ih =>
      simp only [List.mapM_cons]
      exact (h x).bind (fun _ => ih.bind (fun _ => .done _))

theorem OrdOnly.bind {p : Query α} {f : α → Query β}
    (hp : OrdOnly p) (hf : ∀ x, OrdOnly (f x)) : OrdOnly (p >>= f) := by
  induction hp with
  | done x => exact hf x
  | ask ord _ ih => exact .ask ord (fun d => ih d)

theorem OrdOnly.map {f : α → β} {p : Query α} (hp : OrdOnly p) : OrdOnly (f <$> p) :=
  hp.bind (fun _ => .done _)

theorem OrdOnly.mapM {xs : List α} {f : α → Query β}
    (h : ∀ x, OrdOnly (f x)) : OrdOnly (xs.mapM f) := by
  induction xs with
  | nil => exact .done []
  | cons x xs ih =>
      simp only [List.mapM_cons]
      exact (h x).bind (fun _ => ih.bind (fun _ => .done _))

theorem privOnly_query_signing (bs : Bytes) : PrivOnly (query .signing bs) :=
  .ask rfl (fun _ => .done _)

theorem privOnly_query_keygen (bs : Bytes) : PrivOnly (query .keygen bs) :=
  .ask rfl (fun _ => .done _)

theorem ordOnly_query_verif (bs : Bytes) : OrdOnly (query .verification bs) :=
  .ask rfl (fun _ => .done _)

/-- A `PrivOnly` prefix emits no public queries and never triggers a hit. -/
theorem stoppedPublicQueries_priv_bind {p : Query α} {f : α → Query β}
    (hPriv : PrivOnly p) (release : Disclosure) {s u : Table} {x : α} {tr : Trace} (past : Trace)
    (run : p.sample s = some (x, tr, u)) :
    stoppedPublicQueries release (p >>= f) s past =
      stoppedPublicQueries release (f x) u (tr.reverse ++ past) := by
  induction hPriv generalizing s u x tr past with
  | done v =>
      cases run
      rfl
  | @ask role a next priv _ ih =>
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,mid⟩,ans,⟨y,es,ft⟩,sub,eq⟩ := run
      cases eq
      have hNotHit : hidden release past s role a = false := by simp [hidden,priv]
      change stoppedPublicQueries release (Query.ask role a (fun d => next d >>= f)) s past = _
      simp only [stoppedPublicQueries,hNotHit,Bool.false_eq_true,ite_false,ans,priv]
      rw [ih d (⟨role,a,d⟩ :: past) sub]
      simp [List.reverse_cons,List.append_assoc]

/-- If a `PrivOnly` prefix exhausts the tape, `stoppedPublicQueries` is empty. -/
theorem stoppedPublicQueries_priv_none {p : Query α} {f : α → Query β}
    (hPriv : PrivOnly p) (release : Disclosure) {s : Table} (past : Trace)
    (run : p.sample s = none) :
    stoppedPublicQueries release (p >>= f) s past = [] := by
  induction hPriv generalizing s past with
  | done v => cases run
  | @ask role a next priv _ ih =>
      simp only [Query.sample,Option.bind_eq_bind] at run
      have hNotHit : hidden release past s role a = false := by simp [hidden,priv]
      change stoppedPublicQueries release (Query.ask role a (fun d => next d >>= f)) s past = []
      simp only [stoppedPublicQueries,hNotHit,Bool.false_eq_true,ite_false,priv]
      cases ans : s.answer a with
      | none => rfl
      | some v =>
          simp only [ans,Option.bind_some] at run
          have hsub : (next v.1).sample v.2 = none := by
            cases h : (next v.1).sample v.2 with
            | none => rfl
            | some r => simp [h] at run
          exact ih v.1 (⟨role,a,v.1⟩ :: past) hsub

/-- Every entry in a `PrivOnly` trace has `ordinary e.phase = false`. -/
theorem privOnly_trace_not_ord {p : Query α} (hPriv : PrivOnly p)
    {s u : Table} {x : α} {tr : Trace} (run : p.sample s = some (x, tr, u)) :
    ∀ e ∈ tr, ordinary e.phase = false := by
  induction hPriv generalizing s u x tr with
  | done _ =>
      cases run
      intro e he; cases he
  | @ask role a next priv _ ih =>
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,mid⟩,_,⟨y,es,ft⟩,sub,eq⟩ := run
      cases eq
      intro e he
      rcases List.mem_cons.mp he with rfl | tail
      · exact priv
      · exact ih d sub e tail

theorem filter_ord_priv_append {tr past : Trace}
    (hPriv : ∀ e ∈ tr, ordinary e.phase = false) :
    ((tr.reverse ++ past).filter (fun e => ordinary e.phase)).map Entry.input =
      (past.filter (fun e => ordinary e.phase)).map Entry.input := by
  have hnil : tr.reverse.filter (fun e => ordinary e.phase) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have := hPriv e (List.mem_reverse.mp he)
    simp [this]
  rw [List.filter_append,hnil,List.nil_append]

private theorem privOnly_walk {step : Nat → Node → Query Node}
    (h : ∀ i x, PrivOnly (step i x)) (start : Nat) (v : Node) (n : Nat) :
    PrivOnly (WotsC.walk step start v n) := by
  induction n generalizing start v with
  | zero => exact .done v
  | succ n ih => exact (h start v).bind (fun _ => ih _ _)

private theorem privOnly_tree {leaf : Nat → Query Node}
    {parent : Nat → Nat → Node → Node → Query Node}
    (hl : ∀ i, PrivOnly (leaf i)) (hp : ∀ h i l r, PrivOnly (parent h i l r)) (h i : Nat) :
    PrivOnly (Oracle.tree leaf parent h i) := by
  induction h generalizing i with
  | zero => exact hl i
  | succ h ih => exact (ih _).bind (fun _ => (ih _).bind (fun _ => hp _ _ _ _))

private theorem privOnly_path {leaf : Nat → Query Node}
    {parent : Nat → Nat → Node → Node → Query Node}
    (hl : ∀ i, PrivOnly (leaf i)) (hp : ∀ h i l r, PrivOnly (parent h i l r)) (lv i n : Nat) :
    PrivOnly (Oracle.path leaf parent lv i n) := by
  induction n generalizing lv i with
  | zero => exact .done []
  | succ n ih => exact (privOnly_tree hl hp _ _).bind (fun _ => (ih _ _).bind (fun _ => .done _))

private theorem privOnly_climb {parent : Nat → Nat → Node → Node → Query Node}
    (hp : ∀ h i l r, PrivOnly (parent h i l r)) (h i : Nat) (v : Node) (xs : List Node) :
    PrivOnly (Oracle.climb parent h i v xs) := by
  induction xs generalizing h i v with
  | nil => exact .done v
  | cons x xs ih =>
      simp only [Oracle.climb]
      split
      · exact (hp _ _ _ _).bind (fun _ => ih _ _ _)
      · exact (hp _ _ _ _).bind (fun _ => ih _ _ _)

private theorem privOnly_chains {secret : Nat → Query Node} {step : Nat → Nat → Node → Query Node}
    (hs : ∀ c, PrivOnly (secret c)) (ht : ∀ c j x, PrivOnly (step c j x)) (c : Nat) (ds : List Nat) :
    PrivOnly (Oracle.chains secret step c ds) := by
  induction ds generalizing c with
  | nil => exact .done []
  | cons d ds ih =>
      exact (hs c).bind (fun v => (privOnly_walk (ht c) 0 v d).bind (fun _ => (ih _).bind (fun _ => .done _)))

private theorem privOnly_endpoints {step : Nat → Nat → Node → Query Node}
    (ht : ∀ c j x, PrivOnly (step c j x)) (c : Nat) (ds : List Nat) (xs : List Node) :
    PrivOnly (WotsC.endpoints step c ds xs) := by
  induction ds generalizing c xs with
  | nil => exact .done []
  | cons d ds ih =>
      cases xs with
      | nil => exact .done []
      | cons x xs =>
          exact (privOnly_walk (ht c) d x (15 - d)).bind (fun _ => (ih _ _).bind (fun _ => .done _))

private theorem privOnly_grind {test : UInt16 → Query (Option (List Nat))}
    (ht : ∀ j, PrivOnly (test j)) (start n : Nat) :
    PrivOnly (Oracle.grind test start n) := by
  induction n generalizing start with
  | zero => exact .done none
  | succ n ih =>
      exact (ht _).bind (fun r => match r with | some _ => .done _ | none => ih _)

/-- The stateful signer has no ordinary oracle calls, including on its
    invalid-opening and grind-exhaustion branches. -/
theorem privOnly_sfSign (k : StatefulSecretKey) (loc : Location)
    (framed : Bytes) :
    PrivOnly (Oracle.sfSign (query .signing) k loc framed) := by
  have q : ∀ bs, PrivOnly (query .signing bs) := privOnly_query_signing
  have hSfLeaf : ∀ place, PrivOnly (Oracle.sfLeaf (query .signing) k place) :=
    fun _ => (PrivOnly.mapM (fun _ =>
      (q _).map.bind (fun v => privOnly_walk (fun _ _ => (q _).map) 0 v 15))).bind
        (fun _ => (q _).map)
  have hFxVal : ∀ n place, PrivOnly (Oracle.fxValue (query .signing) k place n) := by
    intro n; induction n with
    | zero => exact hSfLeaf
    | succ n ih =>
        intro place; simp only [Oracle.fxValue]; split
        · exact hSfLeaf place
        · exact (ih _).bind (fun _ => (ih _).bind (fun _ => (q _).map))
  have hFxOpen : ∀ n target p,
      PrivOnly (Oracle.fxOpening (query .signing) k target p n) := by
    intro n; induction n with
    | zero => intro _ _; exact .done _
    | succ n ih =>
        intro target p; simp only [Oracle.fxOpening]; split
        · exact .done _
        · exact (ih _ _).bind (fun r => match r with
            | none => .done _
            | some _ => (hFxVal n _).bind (fun _ => .done _))
  unfold Oracle.sfSign
  exact ((q _).bind (fun _ => (q _).map)).bind (fun _ =>
    ((q _).bind (fun _ => q _)).bind (fun _ =>
      (privOnly_grind (fun _ => (q _).map.map) 0 65536).bind (fun g =>
        match g with
        | none => .done _
        | some _ => (hFxOpen _ _ _).bind (fun a =>
            match a with
            | none => .done _
            | some _ => (privOnly_chains (fun _ => (q _).map)
                (fun _ _ _ => (q _).map) 0 _).bind (fun _ => .done _)))))

/-- FORS and all stateless hypertree signing calls are private oracle calls. -/
theorem privOnly_slSign (k : StatefulSecretKey) (framed : Bytes)
    (rand : Option Node) :
    PrivOnly (Oracle.slSign (query .signing) k framed rand) := by
  have q : ∀ bs, PrivOnly (query .signing bs) := privOnly_query_signing
  have hHmac : ∀ a b, PrivOnly (Oracle.hmac (query .signing) a b) :=
    fun _ _ => (q _).bind (fun _ => (q _).map)
  have hForestAny : ∀ s is xs,
      PrivOnly (Oracle.forest (query .signing) k.publicKey.seed s is xs) := by
    intro s is; induction is with
    | nil => intro _; exact .done []
    | cons i is ih =>
        intro xs; cases xs with
        | nil => exact .done []
        | cons v vs =>
            exact (q _).map.bind (fun _ =>
              (privOnly_climb (fun _ _ _ _ => (q _).map) _ _ _ _).bind
                (fun _ => (ih _).bind (fun _ => .done _)))
  have hSlLeaf : ∀ p i,
      PrivOnly (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p i) :=
    fun _ _ => (PrivOnly.mapM (fun _ =>
      (q _).map.bind (fun v => privOnly_walk (fun _ _ => (q _).map)
        0 v 15))).bind (fun _ => (q _).map)
  have hSignLayers : ∀ ss msg,
      PrivOnly (Oracle.signLayers (query .signing) k.publicKey.seed k.skSeed
        msg ss) := by
    intro ss; induction ss with
    | nil => intro _; exact .done []
    | cons s ss ih =>
        intro msg
        exact (privOnly_chains (fun _ => (q _).map)
          (fun _ _ _ => (q _).map) 0 _).bind (fun _ =>
          (privOnly_path (hSlLeaf _) (fun _ _ _ _ => (q _).map)
            0 _ _).bind (fun _ =>
            ((privOnly_endpoints (fun _ _ _ => (q _).map) 0 _ _).bind
              (fun _ => (q _).map.bind (fun _ =>
                privOnly_climb (fun _ _ _ _ => (q _).map) 0 _ _ _))).bind
                (fun _ => (ih _).bind (fun _ => .done _))))
  unfold Oracle.slSign
  exact (hHmac _ _).bind (fun _ =>
    ((q _).bind (fun _ => (q _).map)).bind (fun _ =>
      (PrivOnly.mapM (fun _ => (q _).map.bind (fun _ =>
        (privOnly_path (fun _ => (q _).map.bind (fun _ => (q _).map))
          (fun _ _ _ _ => (q _).map) 0 _ _).bind (fun _ => .done _)))).bind
        (fun _ => ((hForestAny _ _ _).bind (fun _ => (q _).map)).bind
          (fun _ => (hSignLayers _ _).bind (fun _ => .done _)))))

theorem privOnly_sign (msg ctx : Bytes) (k : StatefulSecretKey)
    (counter : Option UInt64) (rand : Option Node) :
    PrivOnly (Oracle.sign (query .signing) msg ctx k counter rand) := by
  have q : ∀ bs, PrivOnly (query .signing bs) := privOnly_query_signing
  have hHmac : ∀ a b, PrivOnly (Oracle.hmac (query .signing) a b) :=
    fun _ _ => (q _).bind (fun _ => (q _).map)
  have hSfLeaf : ∀ loc, PrivOnly (Oracle.sfLeaf (query .signing) k loc) := fun loc =>
    (PrivOnly.mapM (fun c => (q _).map.bind (fun v => privOnly_walk (fun _ _ => (q _).map) 0 v 15))).bind
      (fun _ => (q _).map)
  have hFxVal : ∀ n loc, PrivOnly (Oracle.fxValue (query .signing) k loc n) := by
    intro n; induction n with
    | zero => exact hSfLeaf
    | succ n ih =>
        intro loc; simp only [Oracle.fxValue]; split
        · exact hSfLeaf loc
        · exact (ih _).bind (fun _ => (ih _).bind (fun _ => (q _).map))
  have hFxOpen : ∀ n target p, PrivOnly (Oracle.fxOpening (query .signing) k target p n) := by
    intro n; induction n with
    | zero => intro _ _; exact .done _
    | succ n ih =>
        intro target p; simp only [Oracle.fxOpening]; split
        · exact .done _
        · exact (ih _ _).bind (fun r => match r with | none => .done _ | some _ => (hFxVal n _).bind (fun _ => .done _))
  unfold Oracle.sign
  split
  · exact .done _
  · split
    · split
      · exact .done _
      · unfold Oracle.sfSign
        exact (hHmac _ _).bind (fun _ =>
          ((q _).bind (fun _ => q _)).bind (fun _ =>
            (privOnly_grind (fun _ => (q _).map.map) 0 65536).bind (fun g =>
              match g with
              | none => .done _
              | some _ => (hFxOpen _ _ _).bind (fun a =>
                  match a with
                  | none => .done _
                  | some _ => (privOnly_chains (fun _ => (q _).map) (fun _ _ _ => (q _).map) 0 _).bind
                      (fun _ => .done _)))))
    · split
      · exact .done _
      · have hSlSign : ∀ f, PrivOnly (Oracle.slSign (query .signing) k f rand) := by
          intro f
          unfold Oracle.slSign
          have hForestAny : ∀ s is xs, PrivOnly (Oracle.forest (query .signing) k.publicKey.seed s is xs) := by
            intro s is; induction is with
            | nil => intro _; exact .done []
            | cons i is ih =>
                intro xs; cases xs with
                | nil => exact .done []
                | cons v vs =>
                    exact (q _).map.bind (fun _ =>
                      (privOnly_climb (fun _ _ _ _ => (q _).map) _ _ _ _).bind (fun _ =>
                        (ih _).bind (fun _ => .done _)))
          have hSlLeaf : ∀ p i, PrivOnly (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p i) := fun _ _ =>
            (PrivOnly.mapM (fun _ => (q _).map.bind (fun v => privOnly_walk (fun _ _ => (q _).map) 0 v 15))).bind
              (fun _ => (q _).map)
          have hSignLayers : ∀ ss msg, PrivOnly (Oracle.signLayers (query .signing) k.publicKey.seed k.skSeed msg ss) := by
            intro ss; induction ss with
            | nil => intro _; exact .done []
            | cons s ss ih =>
                intro msg
                exact (privOnly_chains (fun _ => (q _).map) (fun _ _ _ => (q _).map) 0 _).bind (fun _ =>
                  (privOnly_path (hSlLeaf _) (fun _ _ _ _ => (q _).map) 0 _ _).bind (fun _ =>
                    ((privOnly_endpoints (fun _ _ _ => (q _).map) 0 _ _).bind (fun _ =>
                      (q _).map.bind (fun _ => privOnly_climb (fun _ _ _ _ => (q _).map) 0 _ _ _))).bind
                      (fun _ => (ih _).bind (fun _ => .done _))))
          exact (hHmac _ _).bind (fun _ =>
            ((q _).bind (fun _ => (q _).map)).bind (fun sel =>
              (PrivOnly.mapM (fun _ => (q _).map.bind (fun _ =>
                (privOnly_path (fun _ => (q _).map.bind (fun _ => (q _).map))
                  (fun _ _ _ _ => (q _).map) 0 _ _).bind (fun _ => .done _)))).bind (fun _ =>
                ((hForestAny _ _ _).bind (fun _ => (q _).map)).bind (fun _ =>
                  (hSignLayers _ _).bind (fun _ => .done _)))))
        exact (hSlSign _).bind (fun _ => .done _)

private theorem ordOnly_walk {step : Nat → Node → Query Node}
    (h : ∀ i x, OrdOnly (step i x)) (start : Nat) (v : Node) (n : Nat) :
    OrdOnly (WotsC.walk step start v n) := by
  induction n generalizing start v with
  | zero => exact .done v
  | succ n ih => exact (h start v).bind (fun _ => ih _ _)

private theorem ordOnly_climb {parent : Nat → Nat → Node → Node → Query Node}
    (hp : ∀ h i l r, OrdOnly (parent h i l r)) (h i : Nat) (v : Node) (xs : List Node) :
    OrdOnly (Oracle.climb parent h i v xs) := by
  induction xs generalizing h i v with
  | nil => exact .done v
  | cons x xs ih =>
      simp only [Oracle.climb]
      split
      · exact (hp _ _ _ _).bind (fun _ => ih _ _ _)
      · exact (hp _ _ _ _).bind (fun _ => ih _ _ _)

private theorem ordOnly_endpoints {step : Nat → Nat → Node → Query Node}
    (ht : ∀ c j x, OrdOnly (step c j x)) (c : Nat) (ds : List Nat) (xs : List Node) :
    OrdOnly (WotsC.endpoints step c ds xs) := by
  induction ds generalizing c xs with
  | nil => exact .done []
  | cons d ds ih =>
      cases xs with
      | nil => exact .done []
      | cons x xs =>
          exact (ordOnly_walk (ht c) d x (15 - d)).bind (fun _ => (ih _ _).bind (fun _ => .done _))

private theorem ordOnly_rootFromPath (seed : Node) (p : Position) (v : Node) (xs : List Node) :
    OrdOnly (rootFromPath (query .verification) seed p v xs) := by
  induction xs generalizing p v with
  | nil => exact .done v
  | cons x xs ih =>
      simp only [rootFromPath]
      split
      · exact (ordOnly_query_verif _).map.bind (fun _ => ih _ _)
      · exact (ordOnly_query_verif _).map.bind (fun _ => ih _ _)

theorem ordOnly_verify (msg sig ctx pk : Bytes) :
    OrdOnly (Oracle.verify (query .verification) msg sig ctx pk) := by
  have q : ∀ bs, OrdOnly (query .verification bs) := ordOnly_query_verif
  unfold Oracle.verify
  split
  · split
    · split
      · split
        · have hForest : ∀ seed s is xs, OrdOnly (Oracle.forest (query .verification) seed s is xs) := by
            intro seed s is; induction is with
            | nil => intro _; exact .done []
            | cons i is ih =>
                intro xs; cases xs with
                | nil => exact .done []
                | cons v vs =>
                    exact (q _).map.bind (fun _ =>
                      (ordOnly_climb (fun _ _ _ _ => (q _).map) _ _ _ _).bind (fun _ =>
                        (ih _).bind (fun _ => .done _)))
          have hLayers : ∀ seed ss msg sig, OrdOnly (Oracle.layers (query .verification) seed msg sig ss) := by
            intro seed ss; induction ss with
            | nil => intro _ _; exact .done _
            | cons s ss ih =>
                intro msg sig
                exact ((ordOnly_endpoints (fun _ _ _ => (q _).map) 0 _ _).bind (fun _ =>
                  (q _).map.bind (fun _ => ordOnly_climb (fun _ _ _ _ => (q _).map) 0 _ _ _))).bind
                  (fun _ => ih _ _)
          exact ((q _).bind (fun _ => (q _).map)).bind (fun _ =>
            ((hForest _ _ _ _).bind (fun _ => (q _).map)).bind (fun _ =>
              (hLayers _ _ _ _).bind (fun _ => .done _)))
        · exact .done _
      · exact .done _
    · exact .done _
  · unfold verifyStatefulWith
    split
    · exact .done _
    · split
      · split
        · rename_i s _
          split
          · unfold WotsC.recover
            exact ((q _).bind (fun _ => q _)).bind (fun _ =>
              ((q _).map.bind (fun w => by
                dsimp only
                cases wotsDigits w with
                | none => exact .done none
                | some digits =>
                    by_cases hlen : (s.chains.length != digits.length) = true
                    · simp only [hlen,ite_true]; exact .done none
                    · simp only [hlen]
                      exact (ordOnly_endpoints (fun _ _ _ => (q _).map) 0 _ _).bind (fun tips => by
                        cases sized Params.chainBytes (List.flatMap Subtype.val tips) with
                        | error _ => exact .done none
                        | ok _ => exact (q _).map.bind (fun _ => .done _)))).bind (fun r =>
                match r with
                | none => .done false
                | some _ => (ordOnly_rootFromPath _ _ _ _).bind (fun _ => .done _)))
          · exact .done _
        · exact .done _
      · exact .done _

private theorem ordOnly_replay_walk (seed : Node) (k : WotsKey) (c j : Nat) (x : Node) (n : Nat) :
    OrdOnly (Replay.walk seed k c j x n) := by
  induction n generalizing j x with
  | zero => exact .done x
  | succ n ih => exact (ordOnly_query_verif _).bind (fun _ => ih _ _)

private theorem ordOnly_replay_tips (seed : Node) (k : WotsKey) (c : Nat) (ds : List Nat) (xs : List Node) :
    OrdOnly (Replay.tips seed k c ds xs) := by
  induction ds generalizing c xs with
  | nil => exact .done []
  | cons d ds ih =>
      cases xs with
      | nil => exact .done []
      | cons x xs =>
          exact (ordOnly_replay_walk seed k c d x _).bind (fun _ => (ih _ _).bind (fun _ => .done _))

private theorem ordOnly_replay_gate (seed : Node) (c : Call) : OrdOnly (Replay.gate seed c) := by
  unfold Replay.gate Replay.makeBlock
  cases c with
  | raw _ => exact (ordOnly_query_verif _).bind (fun _ => .done _)
  | chains _ _ _ =>
      exact ((ordOnly_replay_tips _ _ _ _ _).bind (fun _ => .done _)).bind (fun _ =>
        (ordOnly_query_verif _).bind (fun _ => .done _))

mutual
  private theorem ordOnly_replay_tree (seed : Node) : ∀ t : Security.Tree Node, OrdOnly (Replay.tree seed t)
    | .input _ => .done _
    | .gate op xs =>
        (ordOnly_replay_forest seed xs).bind (fun ys => ordOnly_replay_gate seed (op.call ys))

  private theorem ordOnly_replay_forest (seed : Node) : ∀ xs : Security.Forest Node, OrdOnly (Replay.forest seed xs)
    | .nil => .done []
    | .cons y ys => (ordOnly_replay_tree seed y).bind (fun _ => (ordOnly_replay_forest seed ys).bind (fun _ => .done _))
end

theorem ordOnly_finish (pk : StatefulPublicKey) (out : Option (Transcript × Triple × Bool)) :
    OrdOnly (finish pk out) := by
  unfold finish
  cases out with
  | none => exact .done _
  | some v =>
      rcases v with ⟨t,x,ok⟩
      cases ok with
      | false => exact .done _
      | true =>
          have hAll : ∀ xs, OrdOnly (inspectAll pk xs) := by
            intro xs; induction xs with
            | nil => exact .done ()
            | cons z zs ih =>
                have hOne : OrdOnly (inspect pk z) := by
                  unfold inspect
                  cases decodeSignature z.signature with
                  | none => exact .done ()
                  | some sig =>
                      cases sig with
                      | stateful s =>
                          cases boundMessage z.context pk.slRoot z.message with
                          | error _ => exact .done ()
                          | ok _ =>
                              exact (ordOnly_query_verif _).bind (fun _ =>
                                (ordOnly_query_verif _).bind (fun _ =>
                                  (ordOnly_query_verif _).bind (fun d => by
                                    dsimp only
                                    cases wotsDigits (truncate16 d) with
                                    | none => exact .done ()
                                    | some ds =>
                                        by_cases hlen : (s.chains.length == ds.length) = true
                                        · simp only [hlen,ite_true]
                                          exact (ordOnly_replay_tree pk.seed _).bind (fun _ => .done ())
                                        · simp only [hlen]
                                          exact .done ())))
                      | stateless s =>
                          cases boundMessage z.context pk.sfRoot z.message with
                          | error _ => exact .done ()
                          | ok _ =>
                              exact (ordOnly_query_verif _).bind (fun _ =>
                                (ordOnly_query_verif _).bind (fun _ =>
                                  (ordOnly_replay_tree pk.seed _).bind (fun _ => .done ())))
                exact hOne.bind (fun _ => ih)
          exact (hAll _).bind (fun _ => .done _)

theorem privOnly_generateKey (sk prf seed : Node) (layout : Layout) :
    PrivOnly (Oracle.generateKey (query .keygen) sk prf seed layout) := by
  have q : ∀ bs, PrivOnly (query .keygen bs) := privOnly_query_keygen
  have hSlLeaf : ∀ i, PrivOnly (Oracle.slLeaf (query .keygen) seed sk ⟨4,0⟩ i) := fun _ =>
    (PrivOnly.mapM (fun _ => (q _).map.bind (fun v => privOnly_walk (fun _ _ => (q _).map) 0 v 15))).bind
      (fun _ => (q _).map)
  have hSfLeaf : ∀ k loc, PrivOnly (Oracle.sfLeaf (query .keygen) k loc) := fun _ _ =>
    (PrivOnly.mapM (fun _ => (q _).map.bind (fun v => privOnly_walk (fun _ _ => (q _).map) 0 v 15))).bind
      (fun _ => (q _).map)
  have hFxVal : ∀ k n loc, PrivOnly (Oracle.fxValue (query .keygen) k loc n) := by
    intro k n; induction n with
    | zero => exact hSfLeaf k
    | succ n ih =>
        intro loc; simp only [Oracle.fxValue]; split
        · exact hSfLeaf k loc
        · exact (ih _).bind (fun _ => (ih _).bind (fun _ => (q _).map))
  unfold Oracle.generateKey
  exact (privOnly_tree hSlLeaf (fun _ _ _ _ => (q _).map) Params.xmssHeight 0).bind (fun sl =>
    (hFxVal _ layout.depth Fxmss.root).bind (fun _ => .done _))

/-- **Full stopped-execution coupling for `interact >>= finish`:**
    Given any state invariant `Inv` preserved by direct hash steps and any
    signing-coupling lemma for the layout and budget (such as
    `ux_sfSign_resampling`), the stopped public queries of `interact >>= finish`
    on two `TableAway`-related tables are prefix-comparable. -/
theorem interact_finish_prefix_comparable (forbidden : List Bytes)
    (releaseL releaseR : Disclosure)
    (Inv : Transcript → Table → Table → Prop)
    (k : StatefulSecretKey) (b : Budget) (fuel : Nat) (t : Transcript) (prog : Program)
    {sL sR : Table} {pastL pastR : Trace}
    (away : TableAway forbidden sL sR)
    (hInv : Inv t sL sR)
    (samePastLen : pastL.length = pastR.length)
    (sameOrd : (pastL.filter (fun e => ordinary e.phase)).map Entry.input =
               (pastR.filter (fun e => ordinary e.phase)).map Entry.input)
    (forbCached : ∀ a ∈ forbidden,
      (sL.answers.lookup a).isSome = true ∨ (sR.answers.lookup a).isSome = true)
    (forbUnseen : ∀ a ∈ forbidden,
      a ∉ (pastL.filter (fun e => ordinary e.phase)).map Entry.input)
    (forbUnreleasedL : ∀ pL a, a ∈ forbidden → releaseL pL a = false)
    (forbUnreleasedR : ∀ pR a, a ∈ forbidden → releaseR pR a = false)
    (relAgree : ∀ pL pR a, pL.length = pR.length →
      a ∉ forbidden → releaseL pL a = releaseR pR a)
    (invHash : ∀ t' bs d uL uR uL' uR',
      Inv t' uL uR → uL.answer bs = some (d, uL') → uR.answer bs = some (d, uR') →
      Inv {t' with direct := t'.direct + Cost.blocks bs.length} uL' uR')
    (signCoupled : ∀ (req : Request) (t' : Transcript) (uL uR : Table),
      let res := if req.reserve then Wallet.reserve k.layout t'.wallet else (t'.wallet, none)
      let sf := t'.stateful + res.2.isSome.toNat
      let sl := t'.stateless + res.2.isNone.toNat
      Inv t' uL uR →
      sf ≤ b.stateful → sl ≤ b.stateless →
      TableAway forbidden uL uR →
      (∀ a ∈ forbidden, (uL.answers.lookup a).isSome = true ∨ (uR.answers.lookup a).isSome = true) →
      let pSign := Oracle.sign (query .signing) req.message req.context k (res.2.map (·.counter)) req.randomness
      ∀ ansL trL nextL,
        pSign.sample uL = some (ansL, trL, nextL) →
        pSign.sample uR = none ∨
        ∃ trR nextR,
          pSign.sample uR = some (ansL, trR, nextR) ∧
          trL.length = trR.length ∧
          TableAway forbidden nextL nextR ∧
          Inv { wallet := res.1, stateful := sf, stateless := sl, direct := t'.direct,
                issued := match ansL with
                  | .error _ => t'.issued
                  | .ok sig => ⟨req.context, req.message, sig⟩ :: t'.issued } nextL nextR ∧
          (∀ a ∈ forbidden, (nextL.answers.lookup a).isSome = true ∨ (nextR.answers.lookup a).isSome = true)) :
    stoppedPublicQueries releaseL (interact k b fuel t prog >>= finish k.publicKey) sL pastL <+:
      stoppedPublicQueries releaseR (interact k b fuel t prog >>= finish k.publicKey) sR pastR ∨
    stoppedPublicQueries releaseR (interact k b fuel t prog >>= finish k.publicKey) sR pastR <+:
      stoppedPublicQueries releaseL (interact k b fuel t prog >>= finish k.publicKey) sL pastL := by
  induction fuel generalizing t prog sL sR pastL pastR with
  | zero =>
      simp only [interact,pure_bind]
      exact stopped_ordinary_prefix_comparable forbidden releaseL releaseR
        (ordOnly_finish k.publicKey none) away samePastLen sameOrd forbCached forbUnseen
        forbUnreleasedL forbUnreleasedR relAgree
  | succ n ih =>
      cases prog with
      | finish x =>
          have hOrd : OrdOnly (interact k b (n+1) t (.finish x) >>= finish k.publicKey) := by
            simp only [interact,bind_assoc,pure_bind]
            exact (ordOnly_verify x.message x.signature x.context k.publicKey.bytes).bind
              (fun ok => ordOnly_finish k.publicKey (some (t,x,ok)))
          exact stopped_ordinary_prefix_comparable forbidden releaseL releaseR
            hOrd away samePastLen sameOrd forbCached forbUnseen
            forbUnreleasedL forbUnreleasedR relAgree
      | hash bs next =>
          simp only [interact]
          split
          · simp only [pure_bind]
            exact stopped_ordinary_prefix_comparable forbidden releaseL releaseR
              (ordOnly_finish k.publicKey none) away samePastLen sameOrd forbCached forbUnseen
              forbUnreleasedL forbUnreleasedR relAgree
          · simp only [bind_assoc,query]
            let cont := fun d => interact k b n {t with direct := t.direct + Cost.blocks bs.length} (next d) >>= finish k.publicKey
            change stoppedPublicQueries releaseL (Query.ask .direct bs cont) sL pastL <+:
                   stoppedPublicQueries releaseR (Query.ask .direct bs cont) sR pastR ∨
                   stoppedPublicQueries releaseR (Query.ask .direct bs cont) sR pastR <+:
                   stoppedPublicQueries releaseL (Query.ask .direct bs cont) sL pastL
            have hord : ordinary .direct = true := rfl
            by_cases hForb : bs ∈ forbidden
            · have hNotInOrdL : pastL.any (fun e => ordinary e.phase && e.input == bs) = false := by
                apply Bool.eq_false_iff.mpr
                intro h
                apply forbUnseen bs hForb
                simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
                obtain ⟨e,he,ho,rfl⟩ := h
                exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,ho⟩,rfl⟩
              have hNotInOrdR : pastR.any (fun e => ordinary e.phase && e.input == bs) = false := by
                rw [← ordInputs_any_eq sameOrd]; exact hNotInOrdL
              rcases forbCached bs hForb with hL | hR
              · have hHitL : hidden releaseL pastL sL .direct bs = true := by
                  simp [hidden,visible,hord,forbUnreleasedL pastL bs hForb,hNotInOrdL,hL]
                by_cases hHitR : hidden releaseR pastR sR .direct bs = true
                · simp only [stoppedPublicQueries,hHitL,hHitR,ite_true]
                  exact Or.inl (List.prefix_refl [bs])
                · simp only [stoppedPublicQueries,hHitL,hHitR,ite_true]
                  cases hAnsR : sR.answer bs with
                  | none => exact Or.inr List.nil_prefix
                  | some vR =>
                      simp only [hord,ite_true]
                      exact Or.inl ⟨_,rfl⟩
              · have hHitR : hidden releaseR pastR sR .direct bs = true := by
                  simp [hidden,visible,hord,forbUnreleasedR pastR bs hForb,hNotInOrdR,hR]
                by_cases hHitL : hidden releaseL pastL sL .direct bs = true
                · simp only [stoppedPublicQueries,hHitL,hHitR,ite_true]
                  exact Or.inl (List.prefix_refl [bs])
                · simp only [stoppedPublicQueries,hHitL,hHitR,ite_true]
                  cases hAnsL : sL.answer bs with
                  | none => exact Or.inl List.nil_prefix
                  | some vL =>
                      simp only [hord,ite_true]
                      exact Or.inr ⟨_,rfl⟩
            · have hLook := away.lookup bs hForb
              have hRel := relAgree pastL pastR bs samePastLen hForb
              have hOrdEq := ordInputs_any_eq (a := bs) sameOrd
              have hHitEq : hidden releaseL pastL sL .direct bs = hidden releaseR pastR sR .direct bs := by
                simp [hidden,visible,hRel,hOrdEq,hLook]
              by_cases hHit : hidden releaseL pastL sL .direct bs = true
              · have hHitR : hidden releaseR pastR sR .direct bs = true := hHitEq.symm.trans hHit
                simp [stoppedPublicQueries,hHit,hHitR]
              · have hHitL : hidden releaseL pastL sL .direct bs = false := Bool.eq_false_iff.mpr hHit
                have hHitR : hidden releaseR pastR sR .direct bs = false := hHitEq.symm.trans hHitL
                simp only [stoppedPublicQueries,hHitL,hHitR,Bool.false_eq_true,ite_false]
                rcases TableAway.answer forbidden away bs hForb with ⟨hNoneL,hNoneR⟩ |
                    ⟨d,uL,uR,hAnsL,hAnsR,nextAway⟩
                · simp [hNoneL,hNoneR]
                · simp only [hAnsL,hAnsR,hord,ite_true]
                  have nextOrd :
                      ((⟨.direct,bs,d⟩::pastL).filter (fun e => ordinary e.phase)).map Entry.input =
                      ((⟨.direct,bs,d⟩::pastR).filter (fun e => ordinary e.phase)).map Entry.input := by
                    simp [hord,sameOrd]
                  have nextUnseen : ∀ b ∈ forbidden,
                      b ∉ ((⟨.direct,bs,d⟩::pastL).filter (fun e => ordinary e.phase)).map Entry.input := by
                    intro b hb mem
                    simp only [List.filter_cons,hord,ite_true,List.map_cons,List.mem_cons] at mem
                    rcases mem with rfl | old
                    · exact hForb hb
                    · exact forbUnseen b hb old
                  have nextCached : ∀ b ∈ forbidden,
                      (uL.answers.lookup b).isSome = true ∨ (uR.answers.lookup b).isSome = true := by
                    intro b hb
                    rcases forbCached b hb with hL | hR
                    · exact Or.inl (answer_preserves_isSome hAnsL hL)
                    · exact Or.inr (answer_preserves_isSome hAnsR hR)
                  have htail := ih {t with direct := t.direct + Cost.blocks bs.length} (next d)
                    nextAway (invHash t bs d sL sR uL uR hInv hAnsL hAnsR)
                    (by simp [samePastLen]) nextOrd nextCached nextUnseen
                  rcases htail with h | h
                  · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl,h⟩)
                  · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl,h⟩)
      | sign req next =>
          dsimp only [interact]
          generalize hRes : (if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet, none)) = res
          by_cases hOver : (t.stateful + res.2.isSome.toNat > b.stateful || t.stateless + res.2.isNone.toNat > b.stateless) = true
          · simp only [hOver,ite_true,pure_bind]
            exact stopped_ordinary_prefix_comparable forbidden releaseL releaseR
              (ordOnly_finish k.publicKey none) away samePastLen sameOrd forbCached forbUnseen
              forbUnreleasedL forbUnreleasedR relAgree
          · simp only [hOver,Bool.false_eq_true,ite_false,bind_assoc]
            have hBud : t.stateful + res.2.isSome.toNat ≤ b.stateful ∧
                t.stateless + res.2.isNone.toNat ≤ b.stateless := by
              simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Nat.not_lt] at hOver
              exact hOver
            let pSign := Oracle.sign (query .signing) req.message req.context k (res.2.map (·.counter)) req.randomness
            have hPriv := privOnly_sign req.message req.context k (res.2.map (·.counter)) req.randomness
            cases hRunL : pSign.sample sL with
            | none =>
                rw [stoppedPublicQueries_priv_none hPriv releaseL pastL hRunL]
                exact Or.inl List.nil_prefix
            | some valL =>
                obtain ⟨ansL,trL,nextL⟩ := valL
                have hSC := signCoupled req t sL sR
                rw [hRes] at hSC
                rcases hSC hInv hBud.1 hBud.2 away forbCached ansL trL nextL hRunL with
                  hNoneR | ⟨trR,nextR,hRunR,hLenEq,nextAway,nextInv,nextCached⟩
                · rw [stoppedPublicQueries_priv_none hPriv releaseR pastR hNoneR]
                  exact Or.inr List.nil_prefix
                · rw [stoppedPublicQueries_priv_bind hPriv releaseL pastL hRunL,
                      stoppedPublicQueries_priv_bind hPriv releaseR pastR hRunR]
                  have nextLen : (trL.reverse ++ pastL).length = (trR.reverse ++ pastR).length := by
                    simp [hLenEq,samePastLen]
                  have nextOrdL := filter_ord_priv_append (past := pastL) (privOnly_trace_not_ord hPriv hRunL)
                  have nextOrdR := filter_ord_priv_append (past := pastR) (privOnly_trace_not_ord hPriv hRunR)
                  have nextOrd :
                      ((trL.reverse ++ pastL).filter (fun e => ordinary e.phase)).map Entry.input =
                      ((trR.reverse ++ pastR).filter (fun e => ordinary e.phase)).map Entry.input := by
                    rw [nextOrdL,nextOrdR,sameOrd]
                  have nextUnseen : ∀ b ∈ forbidden,
                      b ∉ ((trL.reverse ++ pastL).filter (fun e => ordinary e.phase)).map Entry.input := by
                    rw [nextOrdL]; exact forbUnseen
                  exact ih _ (next ansL) nextAway nextInv nextLen nextOrd nextCached nextUnseen

end Shrincs.Security.ROM.FirstHidden
