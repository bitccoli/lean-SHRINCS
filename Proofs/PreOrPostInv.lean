import Proofs.DrawFullInv

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-! ### 1. Value-support invariant (`rest`) and strict relations -/

/-- Every unused tape draw and every cached digest other than the patched
    anchor `a₀` belongs to the shared tape complement `rest`. -/
structure DrawValuesInRest (rest : List Digest) (a₀ : Bytes) (sL sR : Table) : Prop where
  freshSub : ∀ d ∈ sL.fresh, d ∈ rest
  cacheSubL : ∀ a d, a ≠ a₀ → sL.answers.lookup a = some d → d ∈ rest
  cacheSubR : ∀ a d, a ≠ a₀ → sR.answers.lookup a = some d → d ∈ rest

/-- Two 32-byte digests are either equal and in `rest`, or the patched pair `(dL, dR)`. -/
def StrictDigestRel (rest : List Digest) (dL dR : Digest) (xL xR : Digest) : Prop :=
  (xL = xR ∧ xL ∈ rest) ∨ (xL = dL ∧ xR = dR)

/-- Two 16-byte nodes are either equal and in `rest.map truncate16`, or `(truncate16 dL, truncate16 dR)`. -/
def StrictNodeRel (rest : List Digest) (dL dR : Digest) (vL vR : Node) : Prop :=
  (vL = vR ∧ vL ∈ rest.map truncate16) ∨ (vL = truncate16 dL ∧ vR = truncate16 dR)

/-- Pointwise `StrictNodeRel` on two equal-length node lists. -/
def ListStrictNodeRel (rest : List Digest) (dL dR : Digest) : List Node → List Node → Prop
  | [], [] => True
  | x :: xs, y :: ys => StrictNodeRel rest dL dR x y ∧ ListStrictNodeRel rest dL dR xs ys
  | _, _ => False

theorem StrictDigestRel.to_digestRel {rest : List Digest} {dL dR xL xR : Digest}
    (h : StrictDigestRel rest dL dR xL xR) : DigestRel dL dR xL xR := by
  rcases h with ⟨rfl, _⟩ | h
  · exact Or.inl rfl
  · exact Or.inr h

theorem StrictDigestRel.truncate {rest : List Digest} {dL dR xL xR : Digest}
    (h : StrictDigestRel rest dL dR xL xR) :
    StrictNodeRel rest dL dR (truncate16 xL) (truncate16 xR) := by
  rcases h with ⟨rfl, hx⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, List.mem_map_of_mem hx⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem StrictNodeRel.to_nodeRel {rest : List Digest} {dL dR : Digest} {vL vR : Node}
    (h : StrictNodeRel rest dL dR vL vR) : NodeRel dL dR vL vR := by
  rcases h with ⟨rfl, _⟩ | h
  · exact Or.inl rfl
  · exact Or.inr h

theorem ListStrictNodeRel.to_listNodeRel {rest : List Digest} {dL dR : Digest} :
    ∀ {xs ys}, ListStrictNodeRel rest dL dR xs ys → ListNodeRel dL dR xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hr⟩ => ⟨h.to_nodeRel, hr.to_listNodeRel⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem ListStrictNodeRel.append {rest : List Digest} {dL dR : Digest} :
    ∀ {xs₁ ys₁ xs₂ ys₂},
      ListStrictNodeRel rest dL dR xs₁ ys₁ → ListStrictNodeRel rest dL dR xs₂ ys₂ →
      ListStrictNodeRel rest dL dR (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | [], [], _, _, _, h2 => h2
  | _ :: _, _ :: _, _, _, ⟨h1, hr⟩, h2 => ⟨h1, hr.append h2⟩
  | [], _ :: _, _, _, h1, _ => False.elim h1
  | _ :: _, [], _, _, h1, _ => False.elim h1

theorem ListStrictNodeRel.take {rest : List Digest} {dL dR : Digest} :
    ∀ (n : Nat) {xs ys}, ListStrictNodeRel rest dL dR xs ys →
      ListStrictNodeRel rest dL dR (xs.take n) (ys.take n)
  | 0, _, _, _ => trivial
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, ⟨h1, hr⟩ => ⟨h1, hr.take n⟩
  | _ + 1, [], _ :: _, h => False.elim h
  | _ + 1, _ :: _, [], h => False.elim h

theorem ListStrictNodeRel.drop {rest : List Digest} {dL dR : Digest} :
    ∀ (n : Nat) {xs ys}, ListStrictNodeRel rest dL dR xs ys →
      ListStrictNodeRel rest dL dR (xs.drop n) (ys.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, ⟨_, hr⟩ => hr.drop n
  | _ + 1, [], _ :: _, h => False.elim h
  | _ + 1, _ :: _, [], h => False.elim h

theorem StrictDigestRel.swap_ite {e : Fin (2^384)} {rest : List Digest} {dL dR xL xR : Digest}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (h : StrictDigestRel rest dL dR xL xR) :
    (if xL == dL then dR else xL) = xR ∧ (if xR == dR then dL else xR) = xL := by
  rcases h with ⟨rfl, hx⟩ | ⟨rfl, rfl⟩
  · have hneL : xL ≠ dL := fun eq => not_digest_mem_rest_of_goodDraw goodL (eq ▸ hx)
    have hneR : xL ≠ dR := fun eq => not_digest_mem_rest_of_goodDraw goodR (eq ▸ hx)
    simp [beq_eq_false_iff_ne.mpr hneL, beq_eq_false_iff_ne.mpr hneR]
  · simp

theorem StrictNodeRel.swap_ite {e : Fin (2^384)} {rest : List Digest} {dL dR : Digest} {vL vR : Node}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false)
    (h : StrictNodeRel rest dL dR vL vR) :
    (if vL == truncate16 dL then truncate16 dR else vL) = vR ∧
    (if vR == truncate16 dR then truncate16 dL else vR) = vL := by
  rcases h with ⟨rfl, hv⟩ | ⟨rfl, rfl⟩
  · have hneL : vL ≠ truncate16 dL := fun eq => not_mem_rest_of_goodDraw goodL (eq ▸ hv)
    have hneR : vL ≠ truncate16 dR := fun eq => not_mem_rest_of_goodDraw goodR (eq ▸ hv)
    simp [beq_eq_false_iff_ne.mpr hneL, beq_eq_false_iff_ne.mpr hneR]
  · simp

theorem ListStrictNodeRel.swap_map {e : Fin (2^384)} {rest : List Digest} {dL dR : Digest}
    (goodL : badDrawBool e rest dL = false) (goodR : badDrawBool e rest dR = false) :
    ∀ {xs ys}, ListStrictNodeRel rest dL dR xs ys →
      (xs.map fun v => if v == truncate16 dL then truncate16 dR else v) = ys ∧
      (ys.map fun v => if v == truncate16 dR then truncate16 dL else v) = xs
  | [], [], _ => ⟨rfl, rfl⟩
  | x :: xs, y :: ys, ⟨hxy, hrest⟩ => by
      have ⟨h1, h2⟩ := hxy.swap_ite goodL goodR
      have ⟨r1, r2⟩ := hrest.swap_map goodL goodR
      exact ⟨by simp only [List.map_cons, h1, r1], by simp only [List.map_cons, h2, r2]⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

/-- `HitsAtFreshLen BadAnchor targetLen p s` holds iff executing `p` from table `s`
    reaches a fresh draw when `s.fresh.length = targetLen` whose call is either
    ordinary or satisfies `BadAnchor`. -/
def HitsAtFreshLen (BadAnchor : Bytes → Prop) (targetLen : Nat) : Query α → Table → Prop
  | .done _, _ => False
  | .ask role a next, s =>
      match s.answers.lookup a with
      | some d => HitsAtFreshLen BadAnchor targetLen (next d) s
      | none =>
          match s.fresh with
          | [] => False
          | d :: rest =>
              (s.fresh.length = targetLen ∧ (ordinary role = true ∨ BadAnchor a)) ∨
              HitsAtFreshLen BadAnchor targetLen (next d) ⟨(a, d) :: s.answers, rest⟩

theorem HitsAtFreshLen.bind_left {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {p : Query α} {f : α → Query β} {s : Table}
    (h : HitsAtFreshLen BadAnchor targetLen p s) :
    HitsAtFreshLen BadAnchor targetLen (p >>= f) s := by
  induction p generalizing s with
  | done _ => exact False.elim h
  | ask role a next ih =>
      simp only [Bind.bind, Query.bind, HitsAtFreshLen] at h ⊢
      cases hlook : s.answers.lookup a with
      | some d =>
          simp only [hlook] at h ⊢
          exact ih d h
      | none =>
          simp only [hlook] at h ⊢
          cases hfr : s.fresh with
          | nil => simp [hfr] at h
          | cons d rest =>
              simp only [hfr] at h ⊢
              rcases h with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (ih d h2)

theorem HitsAtFreshLen.bind_right {BadAnchor : Bytes → Prop} {targetLen : Nat}
    {p : Query α} {f : α → Query β} {s nextTable : Table} {v : α} {tr : Trace}
    (run : p.sample s = some (v, tr, nextTable))
    (h : HitsAtFreshLen BadAnchor targetLen (f v) nextTable) :
    HitsAtFreshLen BadAnchor targetLen (p >>= f) s := by
  induction p generalizing s tr with
  | done v' =>
      simp only [Query.sample, Option.some.injEq, Prod.mk.injEq] at run
      rcases run with ⟨rfl, _, rfl⟩
      exact h
  | ask role a next ih =>
      simp only [Query.sample] at run
      simp only [Bind.bind, Query.bind, HitsAtFreshLen]
      cases hlook : s.answers.lookup a with
      | some d =>
          have hans : s.answer a = some (d, s) := by simp [Table.answer, hlook]
          simp only [hans, Bind.bind, Option.bind] at run
          cases htail : (next d).sample s with
          | none => simp [htail] at run
          | some res =>
              rcases res with ⟨v', tr', last'⟩
              simp only [htail, Pure.pure, Option.some.injEq, Prod.mk.injEq] at run
              rcases run with ⟨rfl, _, rfl⟩
              exact ih d htail
      | none =>
          cases hfr : s.fresh with
          | nil =>
              have hans : s.answer a = none := by simp [Table.answer, hlook, hfr]
              simp [hans] at run
          | cons d rest =>
              have hans : s.answer a = some (d, ⟨(a, d) :: s.answers, rest⟩) := by
                simp [Table.answer, hlook, hfr]
              simp only [hans, Bind.bind, Option.bind] at run
              cases htail : (next d).sample ⟨(a, d) :: s.answers, rest⟩ with
              | none => simp [htail] at run
              | some res =>
                  rcases res with ⟨v', tr', last'⟩
                  simp only [htail, Pure.pure, Option.some.injEq, Prod.mk.injEq] at run
                  rcases run with ⟨rfl, _, rfl⟩
                  exact Or.inr (ih d htail)

private theorem hitsAtFreshLen_lt_fresh_false {BadAnchor : Bytes → Prop} {targetLen : Nat} :
    ∀ (p : Query α) (s : Table), s.fresh.length < targetLen →
      ¬ HitsAtFreshLen BadAnchor targetLen p s
  | .done _, _, _ => fun h => h
  | .ask role a next, s, hlt => by
      intro h
      simp only [HitsAtFreshLen] at h
      cases hlook : s.answers.lookup a with
      | some d =>
          simp only [hlook] at h
          exact hitsAtFreshLen_lt_fresh_false (next d) s hlt h
      | none =>
          simp only [hlook] at h
          cases hfr : s.fresh with
          | nil => simp [hfr] at h
          | cons d rest =>
              simp only [hfr] at h hlt
              rcases h with ⟨heq, _⟩ | hrest
              · omega
              · exact hitsAtFreshLen_lt_fresh_false (next d) ⟨(a, d) :: s.answers, rest⟩
                  (by simp at hlt ⊢; omega) hrest

/-- On any sampled run where `beforeFreshDraw` locates fresh draw `idx` at
    `firstRow`, if `firstRow` is private and not `BadAnchor`, then
    `HitsAtFreshLen BadAnchor (s.fresh.length - idx)` is false! -/
theorem not_hitsAtFreshLen_of_beforeFreshDraw {BadAnchor : Bytes → Prop}
    {α : Type} (p : Query α) (s : Table) (idx : Nat) (pref : DrawPrefix)
    (out : α) (tr : Trace) (last : Table) (firstRow : Entry) (after : Trace)
    (hidx : idx < s.fresh.length)
    (run : p.sample s = some (out, tr, last))
    (hbfd : beforeFreshDraw p s idx = some pref)
    (hsplit : tr = pref.trace ++ firstRow :: after)
    (hpriv : ordinary firstRow.phase = false)
    (hnb : ¬ BadAnchor firstRow.input) :
    ¬ HitsAtFreshLen BadAnchor (s.fresh.length - idx) p s := by
  induction p generalizing s idx pref tr with
  | done _ => simp [beforeFreshDraw] at hbfd
  | ask role a next ih =>
      intro hhit
      simp only [HitsAtFreshLen] at hhit
      simp only [Query.sample] at run
      cases hlook : s.answers.lookup a with
      | some d =>
          have hans : s.answer a = some (d, s) := by simp [Table.answer, hlook]
          simp only [hlook] at hhit
          simp only [hans, Bind.bind, Option.bind] at run
          cases htail : (next d).sample s with
          | none => simp [htail] at run
          | some res =>
              rcases res with ⟨out', restTr, last'⟩
              simp only [htail, Pure.pure, Option.some.injEq, Prod.mk.injEq] at run
              rcases run with ⟨rfl, rfl, rfl⟩
              simp only [beforeFreshDraw, hlook] at hbfd
              cases hbfd' : beforeFreshDraw (next d) s idx with
              | none => simp [hbfd'] at hbfd
              | some pref' =>
                  simp only [hbfd', Option.map_some, Option.some.injEq] at hbfd
                  subst hbfd
                  simp only [List.cons_append, List.cons.injEq] at hsplit
                  exact ih d s idx pref' restTr hidx htail hbfd' hsplit.2 hhit
      | none =>
          simp only [hlook] at hhit
          cases hfr : s.fresh with
          | nil => simp [hfr] at hhit
          | cons d rest =>
              have hans : s.answer a = some (d, ⟨(a, d) :: s.answers, rest⟩) := by
                simp [Table.answer, hlook, hfr]
              simp only [hfr] at hhit hidx
              simp only [hans, Bind.bind, Option.bind] at run
              cases htail : (next d).sample ⟨(a, d) :: s.answers, rest⟩ with
              | none => simp [htail] at run
              | some res =>
                  rcases res with ⟨out', restTr, last'⟩
                  simp only [htail, Pure.pure, Option.some.injEq, Prod.mk.injEq] at run
                  rcases run with ⟨rfl, rfl, rfl⟩
                  cases idx with
                  | zero =>
                      simp only [beforeFreshDraw, hlook, hfr, ↓reduceIte, Option.some.injEq] at hbfd
                      subst hbfd
                      simp only [List.nil_append, List.cons.injEq] at hsplit
                      rcases hsplit with ⟨rfl, _⟩
                      rcases hhit with ⟨_, hord | hbad⟩ | hrest
                      · simp [hpriv] at hord
                      · exact hnb hbad
                      · exact hitsAtFreshLen_lt_fresh_false (next d) ⟨(a, d) :: s.answers, rest⟩
                          (by simp) hrest
                  | succ k =>
                      simp only [beforeFreshDraw, hlook, hfr, Nat.succ_ne_zero, ↓reduceIte,
                        Nat.add_sub_cancel] at hbfd
                      cases hbfd' : beforeFreshDraw (next d) ⟨(a, d) :: s.answers, rest⟩ k with
                      | none => simp [hbfd'] at hbfd
                      | some pref' =>
                          simp only [hbfd', Option.map_some, Option.some.injEq] at hbfd
                          subst hbfd
                          simp only [List.cons_append, List.cons.injEq] at hsplit
                          rcases hhit with ⟨hlen, _⟩ | hrest
                          · simp only [List.length_cons] at hlen; omega
                          · have heqLen : (d :: rest).length - (k + 1) =
                                (⟨(a, d) :: s.answers, rest⟩ : Table).fresh.length - k := by
                              simp
                            rw [heqLen] at hrest
                            exact ih d ⟨(a, d) :: s.answers, rest⟩ k pref' restTr
                              (by simp at hidx ⊢; omega) htail hbfd' hsplit.2 hrest

/-! ### 2. `PreDrawInv` and `PostDrawInv` -/

/-- Phase 1 invariant: before the patched draw `idx` has been consumed, both
    tables have identical caches and traces, while their fresh tapes agree on
    a prefix `pre` and suffix `suf` drawn from `rest` around `(dL, dR)`. -/
structure PreDrawInv (targetLen : Nat) (rest : List Digest) (dL dR : Digest)
    (sL sR : Table) (pastL pastR : Trace) : Prop where
  sameAnswers : sL.answers = sR.answers
  samePast : pastL = pastR
  exact : CacheTraceExact sL pastL
  freshSplit : ∃ pre suf : List Digest,
    sL.fresh = pre ++ dL :: suf ∧ sR.fresh = pre ++ dR :: suf ∧
    suf.length + 1 = targetLen ∧
    (∀ d ∈ pre, d ∈ rest) ∧ (∀ d ∈ suf, d ∈ rest)
  cacheSub : ∀ a d, sL.answers.lookup a = some d → d ∈ rest
  cacheFixedL : ∀ c, sL.answers.lookup c ≠ none → prequeryReuse pastL .signing c = false →
    swapDraw dL dR c = c
  cacheFixedR : ∀ c, sR.answers.lookup c ≠ none → prequeryReuse pastR .signing c = false →
    swapDraw dR dL c = c

/-- Phase 2 invariant: after the patched draw `idx`, `DrawFullInv` holds along
    with `DrawValuesInRest`. -/
structure PostDrawInv (rest : List Digest) (a₀ : Bytes) (dL dR : Digest)
    (forbidden : List Bytes) (pairs : List (Bytes × Bytes))
    (sL sR : Table) (pastL pastR : Trace) : Prop where
  full : DrawFullInv a₀ dL dR forbidden pairs sL sR pastL pastR
  vals : DrawValuesInRest rest a₀ sL sR

/-- Unified two-phase single-draw invariant covering both pre-draw and post-draw
    execution seamlessly across `Oracle.sign` and `interact`. -/
def PreOrPostInv (BadAnchor : Bytes → Prop) (targetLen : Nat) (rest : List Digest) (dL dR : Digest)
    (forbidden : List Bytes) (pairs : List (Bytes × Bytes))
    (sL sR : Table) (pastL pastR : Trace) : Prop :=
  PreDrawInv targetLen rest dL dR sL sR pastL pastR ∨
  ∃ a₀, ¬ BadAnchor a₀ ∧ PostDrawInv rest a₀ dL dR forbidden pairs sL sR pastL pastR

/-! ### 3. Step preservation for `DrawValuesInRest` and `PostDrawInv` -/

private theorem valuesInRest_of_answer_common {rest : List Digest} {a₀ : Bytes}
    {sL sR nextL nextR : Table} (vals : DrawValuesInRest rest a₀ sL sR)
    (a : Bytes) (d : Digest) (hne : a ≠ a₀)
    (ansL : sL.answer a = some (d, nextL))
    (ansR : sR.answer a = some (d, nextR)) :
    d ∈ rest ∧ DrawValuesInRest rest a₀ nextL nextR := by
  have hd : d ∈ rest := by
    cases hL : sL.answers.lookup a with
    | some v =>
        simp only [Table.answer, hL, Option.some.injEq, Prod.mk.injEq] at ansL
        exact ansL.1 ▸ vals.cacheSubL a v hne hL
    | none =>
        cases hf : sL.fresh with
        | nil => simp [Table.answer, hL, hf] at ansL
        | cons v vs =>
            simp only [Table.answer, hL, hf, Option.some.injEq, Prod.mk.injEq] at ansL
            exact ansL.1 ▸ vals.freshSub v (by simp [hf])
  refine ⟨hd, ?_, ?_, ?_⟩
  · intro x hx
    cases hL : sL.answers.lookup a with
    | some v =>
        simp only [Table.answer, hL, Option.some.injEq, Prod.mk.injEq] at ansL
        exact vals.freshSub x (ansL.2 ▸ hx)
    | none =>
        cases hf : sL.fresh with
        | nil => simp [Table.answer, hL, hf] at ansL
        | cons v vs =>
            simp only [Table.answer, hL, hf, Option.some.injEq, Prod.mk.injEq] at ansL
            rw [← ansL.2] at hx
            exact vals.freshSub x (by simp [hf, hx])
  · intro c v hc hlook
    by_cases hca : c = a
    · subst hca
      cases hL : sL.answers.lookup c with
      | some w =>
          simp only [Table.answer, hL, Option.some.injEq, Prod.mk.injEq] at ansL
          rw [← ansL.2] at hlook
          exact vals.cacheSubL c v hc hlook
      | none =>
          cases hf : sL.fresh with
          | nil => simp [Table.answer, hL, hf] at ansL
          | cons w ws =>
              simp only [Table.answer, hL, hf, Option.some.injEq, Prod.mk.injEq] at ansL
              rw [← ansL.2] at hlook
              simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlook
              exact hlook ▸ ansL.1 ▸ hd
    · cases hL : sL.answers.lookup a with
      | some w =>
          simp only [Table.answer, hL, Option.some.injEq, Prod.mk.injEq] at ansL
          exact vals.cacheSubL c v hc (ansL.2 ▸ hlook)
      | none =>
          cases hf : sL.fresh with
          | nil => simp [Table.answer, hL, hf] at ansL
          | cons w ws =>
              simp only [Table.answer, hL, hf, Option.some.injEq, Prod.mk.injEq] at ansL
              rw [← ansL.2] at hlook
              simp only [List.lookup, beq_eq_false_iff_ne.mpr hca] at hlook
              exact vals.cacheSubL c v hc hlook
  · intro c v hc hlook
    by_cases hca : c = a
    · subst hca
      cases hR : sR.answers.lookup c with
      | some w =>
          simp only [Table.answer, hR, Option.some.injEq, Prod.mk.injEq] at ansR
          rw [← ansR.2] at hlook
          exact vals.cacheSubR c v hc hlook
      | none =>
          cases hf : sR.fresh with
          | nil => simp [Table.answer, hR, hf] at ansR
          | cons w ws =>
              simp only [Table.answer, hR, hf, Option.some.injEq, Prod.mk.injEq] at ansR
              rw [← ansR.2] at hlook
              simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlook
              exact hlook ▸ ansR.1 ▸ hd
    · cases hR : sR.answers.lookup a with
      | some w =>
          simp only [Table.answer, hR, Option.some.injEq, Prod.mk.injEq] at ansR
          exact vals.cacheSubR c v hc (ansR.2 ▸ hlook)
      | none =>
          cases hf : sR.fresh with
          | nil => simp [Table.answer, hR, hf] at ansR
          | cons w ws =>
              simp only [Table.answer, hR, hf, Option.some.injEq, Prod.mk.injEq] at ansR
              rw [← ansR.2] at hlook
              simp only [List.lookup, beq_eq_false_iff_ne.mpr hca] at hlook
              exact vals.cacheSubR c v hc hlook

private theorem valuesInRest_of_answer_paired {rest : List Digest} {a₀ : Bytes}
    {sL sR nextL nextR : Table} (vals : DrawValuesInRest rest a₀ sL sR)
    (aL aR : Bytes) (d : Digest)
    (missL : sL.answers.lookup aL = none) (missR : sR.answers.lookup aR = none)
    (ansL : sL.answer aL = some (d, nextL))
    (ansR : sR.answer aR = some (d, nextR)) :
    d ∈ rest ∧ DrawValuesInRest rest a₀ nextL nextR := by
  cases hf : sL.fresh with
  | nil => simp [Table.answer, missL, hf] at ansL
  | cons v vs =>
      simp only [Table.answer, missL, hf, Option.some.injEq, Prod.mk.injEq] at ansL
      have hd : d ∈ rest := ansL.1 ▸ vals.freshSub v (by simp [hf])
      refine ⟨hd, ?_, ?_, ?_⟩
      · intro x hx
        rw [← ansL.2] at hx
        exact vals.freshSub x (by simp [hf, hx])
      · intro c w hc hlook
        rw [← ansL.2] at hlook
        by_cases hca : c = aL
        · subst hca
          simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlook
          exact hlook ▸ ansL.1 ▸ hd
        · simp only [List.lookup, beq_eq_false_iff_ne.mpr hca] at hlook
          exact vals.cacheSubL c w hc hlook
      · intro c w hc hlook
        cases hfR : sR.fresh with
        | nil => simp [Table.answer, missR, hfR] at ansR
        | cons vR vsR =>
            simp only [Table.answer, missR, hfR, Option.some.injEq, Prod.mk.injEq] at ansR
            rw [← ansR.2] at hlook
            by_cases hca : c = aR
            · subst hca
              simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlook
              exact hlook ▸ ansR.1 ▸ hd
            · simp only [List.lookup, beq_eq_false_iff_ne.mpr hca] at hlook
              exact vals.cacheSubR c w hc hlook

theorem PostDrawInv.ordinary_step
    {rest : List Digest} {a₀ : Bytes} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PostDrawInv rest a₀ dL dR f p sL sR pastL pastR)
    (role : Phase) (hord : ordinary role = true) (a : Bytes) (away : a ∉ f) :
    (sL.answer a = none ∧ sR.answer a = none) ∨
    ∃ (d : Digest) (nextL nextR : Table),
      sL.answer a = some (d, nextL) ∧
      sR.answer a = some (d, nextR) ∧
      PostDrawInv rest a₀ dL dR f p nextL nextR (⟨role, a, d⟩ :: pastL) (⟨role, a, d⟩ :: pastR) := by
  have hne : a ≠ a₀ := fun eq => away (eq ▸ inv.full.sign.anchorForb)
  rcases inv.full.ordinary_step role hord a away with hnone | ⟨d, nextL, nextR, ansL, ansR, nextFull⟩
  · exact Or.inl hnone
  · have ⟨_, nextVals⟩ := valuesInRest_of_answer_common inv.vals a d hne ansL ansR
    exact Or.inr ⟨d, nextL, nextR, ansL, ansR, ⟨nextFull, nextVals⟩⟩

private theorem lookup_after_answer_ne' {s next : Table} {a x : Bytes} {d : Digest}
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

theorem PostDrawInv.private_step
    {rest : List Digest} {a₀ : Bytes} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PostDrawInv rest a₀ dL dR f p sL sR pastL pastR)
    (role : Phase) (priv : ordinary role = false) (aL aR : Bytes)
    (hLR : aR = swapDraw dL dR aL) (hRL : aL = swapDraw dR dL aR)
    (noL : prequeryReuse pastL .signing aL = false)
    (noR : prequeryReuse pastR .signing aR = false) :
    (sL.answer aL = none ∧ sR.answer aR = none) ∨
    ∃ (vL vR : Digest) (nextL nextR : Table) (f' : List Bytes) (p' : List (Bytes × Bytes)),
      StrictDigestRel rest dL dR vL vR ∧
      ((aL ≠ a₀ ∨ aR ≠ a₀) → vL = vR) ∧
      sL.answer aL = some (vL, nextL) ∧
      sR.answer aR = some (vR, nextR) ∧
      PostDrawInv rest a₀ dL dR f' p' nextL nextR (⟨role, aL, vL⟩ :: pastL) (⟨role, aR, vR⟩ :: pastR) := by
  rcases inv.full.closed.queryStep hLR hRL noL noR with ⟨rfl, away⟩ | ⟨rfl, rfl⟩ | hmem | ⟨missL, missR⟩
  · have hne : aL ≠ a₀ := fun eq => away (eq ▸ inv.full.sign.anchorForb)
    rcases inv.full.sign.private_common_step role priv aL away with
        hnone | ⟨d, nextL, nextR, ansL, ansR, nextSign⟩
    · exact Or.inl hnone
    · have ⟨hd, nextVals⟩ := valuesInRest_of_answer_common inv.vals aL d hne ansL ansR
      exact Or.inr ⟨d, d, nextL, nextR, f, p, Or.inl ⟨rfl, hd⟩, fun _ => rfl, ansL, ansR,
        ⟨⟨nextSign, inv.full.closed.private_common_step role aL d hLR.symm hRL.symm ansL ansR,
          inv.full.anchorFixL, inv.full.anchorFixR,
          fun x hx hlook => inv.full.forbSwapL x hx (by
            rwa [lookup_after_answer_ne' ansL (fun h => away (h ▸ hx))] at hlook),
          fun x hx hlook => inv.full.forbSwapR x hx (by
            rwa [lookup_after_answer_ne' ansR (fun h => away (h ▸ hx))] at hlook)⟩, nextVals⟩⟩
  · obtain ⟨ansL, ansR, nextSign⟩ := inv.full.sign.private_anchor_step role priv
    exact Or.inr ⟨dL, dR, sL, sR, f, p, Or.inr ⟨rfl, rfl⟩,
      fun h => by rcases h with h | h <;> exact absurd rfl h, ansL, ansR,
      ⟨⟨nextSign, inv.full.closed.private_anchor_step role inv.full.anchorFixL inv.full.anchorFixR,
        inv.full.anchorFixL, inv.full.anchorFixR, inv.full.forbSwapL, inv.full.forbSwapR⟩, inv.vals⟩⟩
  · obtain ⟨d, ansL, ansR, nextSign⟩ := inv.full.sign.private_paired_cached_step role priv aL aR hmem
    have hrel : StrictDigestRel rest dL dR d d := by
      by_cases hne : aL = a₀
      · subst hne
        have hbr := (inv.full.closed.pairsSwap aL aR hmem).1
        rw [inv.full.anchorFixL] at hbr
        subst hbr
        have hL := inv.full.sign.anchorL
        have hR := inv.full.sign.anchorR
        simp only [Table.answer, hL, Option.some.injEq, Prod.mk.injEq] at ansL
        simp only [Table.answer, hR, Option.some.injEq, Prod.mk.injEq] at ansR
        exact Or.inr ⟨ansL.1.symm, ansR.1.symm⟩
      · have ⟨d', hL', _⟩ := inv.full.sign.paired aL aR hmem
        simp only [Table.answer, hL', Option.some.injEq, Prod.mk.injEq] at ansL
        exact Or.inl ⟨rfl, ansL.1 ▸ inv.vals.cacheSubL aL d' hne hL'⟩
    exact Or.inr ⟨d, d, sL, sR, f, p, hrel, fun _ => rfl, ansL, ansR,
      ⟨⟨nextSign, inv.full.closed.private_paired_cached_step role aL aR d hmem,
        inv.full.anchorFixL, inv.full.anchorFixR, inv.full.forbSwapL, inv.full.forbSwapR⟩, inv.vals⟩⟩
  · by_cases heq : aL = aR
    · subst heq
      have away : aL ∉ f := fun hm => by
        rcases inv.full.sign.forbCached aL hm with cL | cR
        · simp [missL] at cL
        · simp [missR] at cR
      have hne : aL ≠ a₀ := fun eq => away (eq ▸ inv.full.sign.anchorForb)
      rcases inv.full.sign.private_common_step role priv aL away with
          hnone | ⟨d, nextL, nextR, ansL, ansR, nextSign⟩
      · exact Or.inl hnone
      · have ⟨hd, nextVals⟩ := valuesInRest_of_answer_common inv.vals aL d hne ansL ansR
        exact Or.inr ⟨d, d, nextL, nextR, f, p, Or.inl ⟨rfl, hd⟩, fun _ => rfl, ansL, ansR,
          ⟨⟨nextSign, inv.full.closed.private_common_step role aL d hLR.symm hRL.symm ansL ansR,
            inv.full.anchorFixL, inv.full.anchorFixR,
            fun x hx hlook => inv.full.forbSwapL x hx (by
              rwa [lookup_after_answer_ne' ansL (fun h => away (h ▸ hx))] at hlook),
            fun x hx hlook => inv.full.forbSwapR x hx (by
              rwa [lookup_after_answer_ne' ansR (fun h => away (h ▸ hx))] at hlook)⟩, nextVals⟩⟩
    · rcases inv.full.sign.private_paired_fresh_step role priv aL aR missL missR with
          hnone | ⟨d, nextL, nextR, ansL, ansR, nextSign⟩
      · exact Or.inl hnone
      · have ⟨hd, nextVals⟩ := valuesInRest_of_answer_paired inv.vals aL aR d missL missR ansL ansR
        refine Or.inr ⟨d, d, nextL, nextR, aL :: aR :: f, (aL, aR) :: p, Or.inl ⟨rfl, hd⟩, fun _ => rfl,
          ansL, ansR,
          ⟨⟨nextSign, inv.full.closed.private_paired_fresh_step role aL aR d hLR hRL ansL ansR,
            inv.full.anchorFixL, inv.full.anchorFixR, ?_, ?_⟩, nextVals⟩⟩
        · intro x hx hlook
          by_cases hxaL : x = aL
          · subst hxaL; exact Or.inr (by rw [← hLR]; exact Ne.symm heq)
          · have hlook' : sL.answers.lookup x ≠ none := by
              rwa [lookup_after_answer_ne' ansL hxaL] at hlook
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | hxf
            · exact absurd rfl hxaL
            · by_cases haRf : x ∈ f
              · exact inv.full.forbSwapL x haRf hlook'
              · have hsame := inv.full.sign.rel.away.lookup x haRf
                rw [missR] at hsame
                exact absurd hsame hlook'
            · exact inv.full.forbSwapL x hxf hlook'
        · intro x hx hlook
          by_cases hxaR : x = aR
          · subst hxaR; exact Or.inr (by rw [← hRL]; exact heq)
          · have hlook' : sR.answers.lookup x ≠ none := by
              rwa [lookup_after_answer_ne' ansR hxaR] at hlook
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | hxf
            · by_cases haLf : x ∈ f
              · exact inv.full.forbSwapR x haLf hlook'
              · have hsame := inv.full.sign.rel.away.lookup x haLf
                rw [missL] at hsame
                exact absurd hsame.symm hlook'
            · exact absurd rfl hxaR
            · exact inv.full.forbSwapR x hxf hlook'

/-! ### 4. Step preservation & transition for `PreDrawInv` -/

private theorem prequeryReuse_cons_ne' (past : Trace) (role : Phase) (a c : Bytes) (d : Digest)
    (hne : c ≠ a) :
    prequeryReuse (⟨role, a, d⟩ :: past) .signing c = prequeryReuse past .signing c := by
  have hbeq : (a == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
  simp [prequeryReuse, publicBeforePrivate, ordinary, hbeq]

private theorem prequeryReuse_cons_ord_mono' (past : Trace) (role : Phase) (a c : Bytes) (d : Digest)
    (hord : ordinary role = true)
    (hfalse : prequeryReuse (⟨role, a, d⟩ :: past) .signing c = false) :
    prequeryReuse past .signing c = false := by
  by_cases hca : c = a
  · subst hca
    cases role <;> simp [prequeryReuse, publicBeforePrivate, ordinary] at hord hfalse ⊢
    · exact fun _ _ _ _ => hfalse
    · exact fun _ _ _ _ => hfalse
  · rwa [prequeryReuse_cons_ne' past role a c d hca] at hfalse

private theorem prequeryReuse_cons_ord_fresh' (past : Trace) (role : Phase) (a : Bytes) (d : Digest)
    (hord : ordinary role = true) (hfresh : a ∉ past.map Entry.input) :
    prequeryReuse (⟨role, a, d⟩ :: past) .signing a = true := by
  cases role <;> simp [prequeryReuse, publicBeforePrivate, ordinary] at hord ⊢
  · exact fun x hx _ hxa => hfresh (List.mem_map.mpr ⟨x, hx, hxa⟩)
  · exact fun x hx _ hxa => hfresh (List.mem_map.mpr ⟨x, hx, hxa⟩)

theorem PreDrawInv.ordinary_step
    {targetLen : Nat} {rest : List Digest} {dL dR : Digest}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PreDrawInv targetLen rest dL dR sL sR pastL pastR)
    (role : Phase) (hord : ordinary role = true) (a : Bytes)
    (notAtZero : sL.answers.lookup a = none → sL.fresh.length ≠ targetLen) :
    ∃ (d : Digest) (nextL nextR : Table),
      sL.answer a = some (d, nextL) ∧
      sR.answer a = some (d, nextR) ∧
      PreDrawInv targetLen rest dL dR nextL nextR (⟨role, a, d⟩ :: pastL) (⟨role, a, d⟩ :: pastR) := by
  obtain ⟨pre, suf, hfL, hfR, hsufLen, hpre, hsuf⟩ := inv.freshSplit
  cases hlook : sL.answers.lookup a with
  | some d =>
      have hlookR : sR.answers.lookup a = some d := by rw [← inv.sameAnswers]; exact hlook
      refine ⟨d, sL, sR, by simp [Table.answer, hlook], by simp [Table.answer, hlookR],
        ⟨inv.sameAnswers, by rw [inv.samePast], inv.exact.answer role (by simp [Table.answer, hlook]),
          ⟨pre, suf, hfL, hfR, hsufLen, hpre, hsuf⟩, inv.cacheSub, ?_, ?_⟩⟩
      · intro c hc hno
        exact inv.cacheFixedL c hc (prequeryReuse_cons_ord_mono' pastL role a c d hord hno)
      · intro c hc hno
        exact inv.cacheFixedR c hc (prequeryReuse_cons_ord_mono' pastR role a c d hord hno)
  | none =>
      cases pre with
      | nil =>
          exact False.elim (notAtZero hlook (by simp [hfL, hsufLen]))
      | cons v pre' =>
          have hlookR : sR.answers.lookup a = none := by rw [← inv.sameAnswers]; exact hlook
          have ansL : sL.answer a = some (v, ⟨(a, v) :: sL.answers, pre' ++ dL :: suf⟩) := by
            simp [Table.answer, hlook, hfL]
          have ansR : sR.answer a = some (v, ⟨(a, v) :: sR.answers, pre' ++ dR :: suf⟩) := by
            simp [Table.answer, hlookR, hfR]
          have hv : v ∈ rest := hpre v List.mem_cons_self
          have hfreshPast : a ∉ pastL.map Entry.input := by
            intro hmem
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
            have hs := inv.exact.traceCached e he
            rw [hlook] at hs; cases hs
          refine ⟨v, ⟨(a, v) :: sL.answers, pre' ++ dL :: suf⟩,
            ⟨(a, v) :: sR.answers, pre' ++ dR :: suf⟩, ansL, ansR,
            ⟨by simp [inv.sameAnswers], by rw [inv.samePast],
              inv.exact.answer role ansL,
              ⟨pre', suf, rfl, rfl, hsufLen, fun d hd => hpre d (List.mem_cons_of_mem _ hd), hsuf⟩,
              ?_, ?_, ?_⟩⟩
          · intro c w hc
            by_cases hca : c = a
            · subst hca; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hc; exact hc ▸ hv
            · simp only [List.lookup, beq_eq_false_iff_ne.mpr hca] at hc
              exact inv.cacheSub c w hc
          · intro c hc hno
            by_cases hca : c = a
            · subst hca
              have ht := prequeryReuse_cons_ord_fresh' pastL role c v hord hfreshPast
              rw [ht] at hno; cases hno
            · simp only [List.lookup, beq_eq_false_iff_ne.mpr hca] at hc
              exact inv.cacheFixedL c hc (by rwa [prequeryReuse_cons_ne' pastL role a c v hca] at hno)
          · intro c hc hno
            by_cases hca : c = a
            · subst hca
              have ht := prequeryReuse_cons_ord_fresh' pastR role c v hord (inv.samePast ▸ hfreshPast)
              rw [ht] at hno; cases hno
            · simp only [List.lookup, beq_eq_false_iff_ne.mpr hca] at hc
              exact inv.cacheFixedR c hc (by rwa [prequeryReuse_cons_ne' pastR role a c v hca] at hno)

/-- Private query step in `PreDrawInv`: either stays in `PreDrawInv` (returning
    an equal digest in `rest`) or consumes the patched draw `(dL, dR)` and
    transitions to `PostDrawInv` (when `¬ BadAnchor a`)! -/
theorem PreDrawInv.private_step
    {BadAnchor : Bytes → Prop} {targetLen : Nat} {rest : List Digest} {dL dR : Digest}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : PreDrawInv targetLen rest dL dR sL sR pastL pastR)
    (role : Phase) (priv : ordinary role = false) (a : Bytes)
    (hfixL : swapDraw dL dR a = a) (hfixR : swapDraw dR dL a = a)
    (hnb : sL.answers.lookup a = none → sL.fresh.length = targetLen → ¬ BadAnchor a) :
    ∃ (vL vR : Digest) (nextL nextR : Table) (f' : List Bytes) (p' : List (Bytes × Bytes)),
      StrictDigestRel rest dL dR vL vR ∧
      sL.answer a = some (vL, nextL) ∧
      sR.answer a = some (vR, nextR) ∧
      PreOrPostInv BadAnchor targetLen rest dL dR f' p' nextL nextR (⟨role, a, vL⟩ :: pastL) (⟨role, a, vR⟩ :: pastR) := by
  obtain ⟨pre, suf, hfL, hfR, hsufLen, hpre, hsuf⟩ := inv.freshSplit
  cases hlook : sL.answers.lookup a with
  | some d =>
      have hlookR : sR.answers.lookup a = some d := by rw [← inv.sameAnswers]; exact hlook
      have hd : d ∈ rest := inv.cacheSub a d hlook
      refine ⟨d, d, sL, sR, [], [], Or.inl ⟨rfl, hd⟩,
        by simp [Table.answer, hlook], by simp [Table.answer, hlookR], Or.inl ?_⟩
      refine ⟨inv.sameAnswers, by rw [inv.samePast], inv.exact.answer role (by simp [Table.answer, hlook]),
        ⟨pre, suf, hfL, hfR, hsufLen, hpre, hsuf⟩, inv.cacheSub, ?_, ?_⟩
      · intro c hc hno
        by_cases hca : c = a
        · subst hca; exact hfixL
        · exact inv.cacheFixedL c hc (by rwa [prequeryReuse_cons_ne' pastL role a c d hca] at hno)
      · intro c hc hno
        by_cases hca : c = a
        · subst hca; exact hfixR
        · exact inv.cacheFixedR c hc (by rwa [prequeryReuse_cons_ne' pastR role a c d hca] at hno)
  | none =>
      have hlookR : sR.answers.lookup a = none := by rw [← inv.sameAnswers]; exact hlook
      cases pre with
      | cons v pre' =>
          have ansL : sL.answer a = some (v, ⟨(a, v) :: sL.answers, pre' ++ dL :: suf⟩) := by
            simp [Table.answer, hlook, hfL]
          have ansR : sR.answer a = some (v, ⟨(a, v) :: sR.answers, pre' ++ dR :: suf⟩) := by
            simp [Table.answer, hlookR, hfR]
          have hv : v ∈ rest := hpre v List.mem_cons_self
          refine ⟨v, v, ⟨(a, v) :: sL.answers, pre' ++ dL :: suf⟩,
            ⟨(a, v) :: sR.answers, pre' ++ dR :: suf⟩, [], [], Or.inl ⟨rfl, hv⟩, ansL, ansR, Or.inl ?_⟩
          refine ⟨by simp [inv.sameAnswers], by rw [inv.samePast], inv.exact.answer role ansL,
            ⟨pre', suf, rfl, rfl, hsufLen, fun d hd => hpre d (List.mem_cons_of_mem _ hd), hsuf⟩, ?_, ?_, ?_⟩
          · intro c w hc
            by_cases hca : c = a
            · subst hca; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hc; exact hc ▸ hv
            · simp only [List.lookup, beq_eq_false_iff_ne.mpr hca] at hc
              exact inv.cacheSub c w hc
          · intro c hc hno
            by_cases hca : c = a
            · subst hca; exact hfixL
            · simp only [List.lookup, beq_eq_false_iff_ne.mpr hca] at hc
              exact inv.cacheFixedL c hc (by rwa [prequeryReuse_cons_ne' pastL role a c v hca] at hno)
          · intro c hc hno
            by_cases hca : c = a
            · subst hca; exact hfixR
            · simp only [List.lookup, beq_eq_false_iff_ne.mpr hca] at hc
              exact inv.cacheFixedR c hc (by rwa [prequeryReuse_cons_ne' pastR role a c v hca] at hno)
      | nil =>
          have hfL' : sL.fresh = dL :: suf := by simpa using hfL
          have hfR' : sR.fresh = dR :: suf := by simpa using hfR
          have ansL : sL.answer a = some (dL, ⟨(a, dL) :: sL.answers, suf⟩) := by
            simp [Table.answer, hlook, hfL']
          have ansR : sR.answer a = some (dR, ⟨(a, dR) :: sR.answers, suf⟩) := by
            simp [Table.answer, hlookR, hfR']
          have hex : CacheTraceExact ⟨sL.answers, dL :: suf⟩ pastL := by
            cases sL with
            | mk ans fr =>
                simp only at hfL'
                subst hfL'
                exact inv.exact
          have hfull := DrawFullInv.init_at_draw (a₀ := a) (answers := sL.answers) (past := pastL)
            (dL := dL) (dR := dR) (rest := suf) (role := role) priv hlook hex hfixL hfixR
            inv.cacheFixedL (by
              intro c hc hno
              rw [inv.sameAnswers] at hc
              rw [inv.samePast] at hno
              exact inv.cacheFixedR c hc hno)
          have hvals : DrawValuesInRest rest a ⟨(a, dL) :: sL.answers, suf⟩ ⟨(a, dR) :: sR.answers, suf⟩ := by
            refine ⟨hsuf, ?_, ?_⟩
            · intro c w hc hck
              simp only [List.lookup, beq_eq_false_iff_ne.mpr hc] at hck
              exact inv.cacheSub c w hck
            · intro c w hc hck
              simp only [List.lookup, beq_eq_false_iff_ne.mpr hc] at hck
              rw [← inv.sameAnswers] at hck
              exact inv.cacheSub c w hck
          refine ⟨dL, dR, ⟨(a, dL) :: sL.answers, suf⟩, ⟨(a, dR) :: sR.answers, suf⟩,
            [a], [], Or.inr ⟨rfl, rfl⟩, ansL, ansR, Or.inr ⟨a, hnb hlook (by simp [hfL', hsufLen]), ?_, hvals⟩⟩
          rw [← inv.sameAnswers, ← inv.samePast]
          exact hfull

end Shrincs.Security.ROM.FirstHidden
