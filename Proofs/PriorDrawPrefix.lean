import Proofs.KeygenPrePostInit
import Proofs.PreOrPostDispatch
import Proofs.PublishedNodeReleased

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay DigestSpace

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512
attribute [local irreducible] Oracle.generateKey

/-! ### 1. Uncapped aligned chunks `fullStopChunks` and `swapDraw` coverage -/

/-- All 16-byte candidate chunks at descriptor offsets `[0, 32, 64, 74]` plus
    all aligned 16-byte payload slots `86 + 16*k` (without the 35-slot cap). -/
def fullStopChunks (a : Bytes) : List Node :=
  ([0, 32, 64, 74].filterMap fun off =>
    let slice := (a.drop off).take 16
    if h : slice.length = 16 then some ⟨slice, h⟩ else none) ++
  ((List.range ((a.length - 86) / 16)).filterMap fun k =>
    let slice := (a.drop (86 + 16 * k)).take 16
    if h : slice.length = 16 then some ⟨slice, h⟩ else none)

theorem fullStopChunks_length_le (a : Bytes) :
    (fullStopChunks a).length ≤ 4 * Cost.blocks a.length := by
  unfold fullStopChunks
  rw [List.length_append]
  have h1 : ([0, 32, 64, 74].filterMap fun off =>
      let slice := (a.drop off).take 16
      if h : slice.length = 16 then some (⟨slice, h⟩ : Node) else none).length ≤ 4 := by
    simpa using List.length_filterMap_le
      (fun off => let slice := (a.drop off).take 16
        if h : slice.length = 16 then some (⟨slice, h⟩ : Node) else none)
      [0, 32, 64, 74]
  have h2 : ((List.range ((a.length - 86) / 16)).filterMap fun k =>
      let slice := (a.drop (86 + 16 * k)).take 16
      if h : slice.length = 16 then some (⟨slice, h⟩ : Node) else none).length ≤
      (a.length - 86) / 16 := by
    simpa [List.length_range] using List.length_filterMap_le
      (fun k => let slice := (a.drop (86 + 16 * k)).take 16
        if h : slice.length = 16 then some (⟨slice, h⟩ : Node) else none)
      (List.range ((a.length - 86) / 16))
  have hblk : Cost.blocks a.length = (a.length + 72) / 64 := by
    unfold Cost.blocks; omega
  omega

theorem stopChunks_subset_fullStopChunks {a : Bytes} {v : Node}
    (h : v ∈ stopChunks a) : v ∈ fullStopChunks a := by
  unfold stopChunks at h
  unfold fullStopChunks
  rcases List.mem_append.mp h with hd | hi
  · apply List.mem_append_left
    unfold descriptorChunks at hd
    obtain ⟨off, hoff, hval⟩ := List.mem_filterMap.mp hd
    apply List.mem_filterMap.mpr
    refine ⟨off, ?_, hval⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff ⊢
    rcases hoff with rfl | rfl | rfl <;> simp
  · apply List.mem_append_right
    unfold inputChunks at hi
    obtain ⟨k, _, hval⟩ := List.mem_filterMap.mp hi
    apply List.mem_filterMap.mpr
    by_cases hlen : ((a.drop (86 + 16 * k)).take 16).length = 16
    · simp only [hlen, ↓reduceDIte] at hval
      have hk : k < (a.length - 86) / 16 := by
        simp only [List.length_take, List.length_drop] at hlen
        omega
      refine ⟨k, List.mem_range.mpr hk, ?_⟩
      simp only [hlen, ↓reduceDIte]
      exact hval
    · simp only [hlen, ↓reduceDIte] at hval
      cases hval

private theorem fullStopChunks_of_offset {a : Bytes} {off : Nat} {v : Node}
    (hoff : off ∈ [0, 32, 64, 74])
    (hslice : (a.drop off).take 16 = v.val) :
    v ∈ fullStopChunks a := by
  unfold fullStopChunks
  apply List.mem_append_left
  apply List.mem_filterMap.mpr
  refine ⟨off, hoff, ?_⟩
  have hlen : ((a.drop off).take 16).length = 16 := by rw [hslice]; exact v.property
  simp only [hlen, ↓reduceDIte]
  exact congrArg some (Subtype.ext hslice)

private theorem swapChunks16_ne_imp_mem (nL nR : Bytes) :
    ∀ (bs : Bytes), bs.length % 16 = 0 →
      swapChunks16 nL nR bs ≠ bs →
      ∃ k < bs.length / 16, (bs.drop (16 * k)).take 16 = nL := by
  intro bs
  induction hlen : bs.length using Nat.strongRecOn generalizing bs with
  | ind m ih =>
      intro hmod hne
      by_cases hge : 16 ≤ bs.length
      · have hstep : swapChunks16 nL nR bs =
            (if bs.take 16 == nL then nR else bs.take 16) ++ swapChunks16 nL nR (bs.drop 16) := by
          cases bs with
          | nil => simp at hge
          | cons b bs' =>
              have hnot : ¬ (b :: bs').length < 16 := by omega
              rw [swapChunks16.eq_def]
              simp only [hnot, ↓reduceIte]
        by_cases hhit : bs.take 16 = nL
        · refine ⟨0, by omega, ?_⟩
          simpa using hhit
        · have hbeq : (bs.take 16 == nL) = false := beq_eq_false_iff_ne.mpr hhit
          rw [hstep, hbeq] at hne
          simp only [Bool.false_eq_true, ↓reduceIte] at hne
          have htailNe : swapChunks16 nL nR (bs.drop 16) ≠ bs.drop 16 := by
            intro heq
            apply hne
            rw [heq, List.take_append_drop]
          have hlt : (bs.drop 16).length < m := by simp [List.length_drop]; omega
          have hmod' : (bs.drop 16).length % 16 = 0 := by simp [List.length_drop]; omega
          obtain ⟨k, hk, hslice⟩ := ih (bs.drop 16).length hlt (bs.drop 16) rfl hmod' htailNe
          refine ⟨k + 1, ?_, ?_⟩
          · simp only [List.length_drop] at hk; omega
          · rw [List.drop_drop] at hslice
            have : 16 + 16 * k = 16 * (k + 1) := by omega
            rwa [this] at hslice
      · exfalso
        apply hne
        have hlt : bs.length < 16 := by omega
        cases bs with
        | nil => rw [swapChunks16.eq_def]
        | cons b bs' =>
            rw [swapChunks16.eq_def]
            simp only [hlt, ↓reduceIte]

/-- Any input modified by `swapDraw dL dR` contains `truncate16 dL` in its
    `fullStopChunks`. -/
theorem swapDraw_ne_imp_mem_fullStopChunks (dL dR : Digest) (a : Bytes)
    (hne : swapDraw dL dR a ≠ a) :
    truncate16 dL ∈ fullStopChunks a := by
  unfold swapDraw at hne
  dsimp only at hne
  split at hne
  · rename_i h96
    by_cases heq : a.drop 64 = dL.val
    · apply fullStopChunks_of_offset (off := 64) (by simp)
      rw [heq]; rfl
    · exfalso; apply hne
      rw [beq_eq_false_iff_ne.mpr heq]; simp [List.take_append_drop]
  · split at hne
    · rename_i h116
      by_cases heq : (a.drop 74).take 32 = dL.val
      · apply fullStopChunks_of_offset (off := 74) (by simp)
        have h16 : (a.drop 74).take 16 = ((a.drop 74).take 32).take 16 := by
          rw [List.take_take]; rfl
        rw [h16, heq]; rfl
      · exfalso; apply hne
        rw [beq_eq_false_iff_ne.mpr heq]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hsplit : a.take 74 ++ (a.drop 74).take 32 ++ a.drop 106 = a := by
          rw [List.append_assoc, show a.drop 106 = (a.drop 74).drop 32 by simp [List.drop_drop],
            List.take_append_drop, List.take_append_drop]
        exact hsplit
    · split at hne
      · rename_i h86
        have htailNe : swapChunks16 (truncate16 dL).val (truncate16 dR).val (a.drop 86) ≠ a.drop 86 := by
          intro heq; apply hne; rw [heq, List.take_append_drop]
        have hmod : (a.drop 86).length % 16 = 0 := by simp [List.length_drop, h86.2.2]
        obtain ⟨k, hk, hslice⟩ := swapChunks16_ne_imp_mem _ _ (a.drop 86) hmod htailNe
        simp only [List.length_drop] at hk
        rw [List.drop_drop] at hslice
        unfold fullStopChunks
        apply List.mem_append_right
        apply List.mem_filterMap.mpr
        refine ⟨k, List.mem_range.mpr hk, ?_⟩
        have hlen : ((a.drop (86 + 16 * k)).take 16).length = 16 := by
          rw [hslice]; exact (truncate16 dL).property
        simp only [hlen, ↓reduceDIte]
        exact congrArg some (Subtype.ext hslice)
      · split at hne
        · by_cases h0 : a.take 16 = (truncate16 dL).val
          · apply fullStopChunks_of_offset (off := 0) (by simp)
            simpa using h0
          · by_cases h32 : (a.drop 32).take 32 = dL.val
            · apply fullStopChunks_of_offset (off := 32) (by simp)
              have h16 : (a.drop 32).take 16 = ((a.drop 32).take 32).take 16 := by
                rw [List.take_take]; rfl
              rw [h16, h32]; rfl
            · exfalso; apply hne
              rw [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h32]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have h1 : (a.drop 16).take 16 ++ ((a.drop 32).take 32 ++ a.drop 64) = a.drop 16 := by
                have h32' : a.drop 32 = (a.drop 16).drop 16 := by simp [List.drop_drop]
                have h64' : a.drop 64 = (a.drop 32).drop 32 := by simp [List.drop_drop]
                rw [h64', List.take_append_drop, h32', List.take_append_drop]
              rw [List.append_assoc, List.append_assoc, h1, List.take_append_drop]
        · exact absurd rfl hne

/-! ### 2. Draw-aware disclosure `releaseFor` and publish-stopped prior-draw queries `qs_prior` -/

/-- Strengthened disclosure that never releases the anchor `a₀` or any input
    containing `truncate16 d` in `fullStopChunks`. -/
def releaseFor (a₀ : Bytes) (d : Digest) (base : Disclosure) : Disclosure :=
  fun past a => base past a && !decide (a = a₀) && !decide (truncate16 d ∈ fullStopChunks a)

/-- Public queries collected on tape `ds` for slot `idx` using `releaseFor` and
    stopping at the first joint stop or signature publishing `truncate16 ds[idx]`. -/
noncomputable def qs_prior (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2 ^ 384)) (r : Fin n) (idx : Nat) (ds : List Digest) : List Bytes :=
  match ds[idx]? with
  | none => []
  | some d =>
      match (game l b A e r).sample ⟨[], ds⟩ with
      | none => []
      | some (_, _, last) =>
          match beforeFreshDraw (game l b A e r) ⟨[], ds⟩ idx with
          | none => []
          | some pref =>
              match (keyProgram l e).sample ⟨[], ds⟩ with
              | none => []
              | some (k, tr1, s1) =>
                  letI : HashSemantics := world last
                  let base := released k.publicKey (bitcoinSchedule l b A e r)
                  jointPublicQueriesUntilPublish (releaseFor pref.input d base) (truncate16 d)
                    k b (b.stateful + b.stateless + b.hash + 1) {}
                    (A r k.publicKey.bytes) s1 tr1.reverse

/-- `jointPublicQueries` is monotone-prefix when disclosure is tightened (`r₁ ≤ r₂`):
    Wait: tightening disclosure can cause an EARLIER `hiddenHit`, which STILL yields a prefix! -/
private theorem jointPublicQueries_mono_prefix
    (r₁ r₂ : Disclosure) (hle : ∀ past a, r₁ past a = true → r₂ past a = true) :
    ∀ (p : Query α) (s : Table) (past : Trace),
      jointPublicQueries r₁ p s past <+: jointPublicQueries r₂ p s past
  | .done _, _, _ => List.prefix_refl []
  | .ask role a next, s, past => by
      have hhid : hidden r₂ past s role a = true → hidden r₁ past s role a = true := by
        intro h2
        simp only [hidden, visible, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h2 ⊢
        refine ⟨⟨h2.1.1, ?_, h2.1.2.2⟩, h2.2⟩
        cases h1 : r₁ past a
        · rfl
        · exact absurd (hle past a h1) (by simp [h2.1.2.1])
      by_cases hit2 : hidden r₂ past s role a = true
      · have hit1 := hhid hit2
        simp [jointPublicQueries, hit1, hit2]
      · have no2 : hidden r₂ past s role a = false := Bool.eq_false_iff.mpr hit2
        by_cases hit1 : hidden r₁ past s role a = true
        · have ord : ordinary role = true := by
            simp only [hidden, Bool.and_eq_true] at hit1; exact hit1.1.1
          have noRe2 : prequeryReuse past role a = false := by simp [prequeryReuse, ord]
          simp only [jointPublicQueries, hit1, no2, noRe2, Bool.false_eq_true, ↓reduceIte, ord]
          cases hans : s.answer a with
          | none =>
              have hcached : (s.answers.lookup a).isSome = true := by
                simp only [hidden, Bool.and_eq_true] at hit1; exact hit1.2
              cases hl : s.answers.lookup a with
              | none => simp [hl] at hcached
              | some d =>
                  exfalso
                  have : s.answer a = some (d, s) := by simp [Table.answer, hl]
                  rw [this] at hans; cases hans
          | some pair =>
              exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩
        · have no1 : hidden r₁ past s role a = false := Bool.eq_false_iff.mpr hit1
          by_cases reuse : prequeryReuse past role a = true
          · simp [jointPublicQueries, no1, no2, reuse]
          · have noRe : prequeryReuse past role a = false := Bool.eq_false_iff.mpr reuse
            simp only [jointPublicQueries, no1, no2, noRe, Bool.false_eq_true, ↓reduceIte]
            cases s.answer a with
            | none => exact List.prefix_refl []
            | some pair =>
                rcases pair with ⟨d, nextS⟩
                by_cases ord : ordinary role = true
                · simp only [ord, ↓reduceIte]
                  exact List.cons_prefix_cons.mpr ⟨rfl, jointPublicQueries_mono_prefix r₁ r₂ hle (next d) nextS (⟨role, a, d⟩ :: past)⟩
                · have noOrd : ordinary role = false := Bool.eq_false_iff.mpr ord
                  simp only [noOrd, Bool.false_eq_true, ↓reduceIte]
                  exact jointPublicQueries_mono_prefix r₁ r₂ hle (next d) nextS (⟨role, a, d⟩ :: past)

private theorem jointPublicQueries_prefix_bind {α β : Type} (release : Disclosure) :
    ∀ (p : Query α) (f : α → Query β) (s : Table) (past : Trace),
      jointPublicQueries release p s past <+: jointPublicQueries release (p >>= f) s past
  | .done _, _, _, _ => List.nil_prefix
  | .ask role a next, f, s, past => by
      change jointPublicQueries release (.ask role a next) s past <+:
        jointPublicQueries release (.ask role a fun d => next d >>= f) s past
      simp only [jointPublicQueries]
      by_cases h1 : hidden release past s role a = true
      · simp [h1]
      · by_cases h2 : prequeryReuse past role a = true
        · simp [h1, h2]
        · simp only [h1, h2]
          cases s.answer a with
          | none => exact List.prefix_refl _
          | some pair =>
              rcases pair with ⟨d, nextS⟩
              by_cases hord : ordinary role = true
              · simp only [hord, ↓reduceIte]
                exact List.cons_prefix_cons.mpr ⟨rfl, jointPublicQueries_prefix_bind release (next d) f nextS (⟨role, a, d⟩ :: past)⟩
              · simp only [hord]
                exact jointPublicQueries_prefix_bind release (next d) f nextS (⟨role, a, d⟩ :: past)

/-- `qs_prior` is always a prefix of `sampledJointQueries` on any winning run. -/
theorem qs_prior_prefix_sampledJointQueries
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {idx : Nat} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last)) :
    qs_prior l b A e r idx ds <+: sampledJointQueries l b A e r ds := by
  unfold qs_prior
  cases hds : ds[idx]? with
  | none => exact List.nil_prefix
  | some d =>
      rw [run]
      cases hbfd : beforeFreshDraw (game l b A e r) ⟨[], ds⟩ idx with
      | none => exact List.nil_prefix
      | some pref =>
          cases hgen : (keyProgram l e).sample ⟨[], ds⟩ with
          | none => exact List.nil_prefix
          | some triple =>
              rcases triple with ⟨k, tr1, s1⟩
              letI : HashSemantics := world last
              let base := released k.publicKey (bitcoinSchedule l b A e r)
              have h1 := jointPublicQueriesUntilPublish_prefix (releaseFor pref.input d base) (truncate16 d)
                k b (b.stateful + b.stateless + b.hash + 1) {} (A r k.publicKey.bytes) s1 tr1.reverse
              have h2 := jointPublicQueries_mono_prefix (releaseFor pref.input d base) base
                (fun past a h => by
                  simp only [releaseFor, Bool.and_eq_true] at h; exact h.1.1)
                (interact k b (b.stateful + b.stateless + b.hash + 1) {} (A r k.publicKey.bytes))
                s1 tr1.reverse
              have hpk : k.publicKey = pk := by
                obtain ⟨key, keyTrace, afterKey, _, _, res, finTr, genRun, _, finishRun, _, _, _⟩ :=
                  sampled_game_sign_segments run
                change (keyProgram l e).sample ⟨[], ds⟩ = some (key, keyTrace, afterKey) at genRun
                rw [hgen] at genRun
                cases genRun
                have hfinAudit := audit_of_sample finishRun evalHash (fun row hrow => by
                  change (last.answers.lookup row.input).getD _ = row.output
                  rw [(sample_lookup finishRun).1 row hrow]; rfl)
                have hread : (finish k.publicKey res).read evalHash = (pk, some (t, x, true)) := by
                  rw [← audit_read, hfinAudit]
                rw [finish_read] at hread
                exact (Prod.mk.inj hread).1
              rw [sampledJointQueries_of_winning_run run, ← hpk]
              have hgenPriv : PrivOnly (keyProgram l e) :=
                privOnly_generateKey _ _ _ l
              have hgenDone : jointStopped base (keyProgram l e) ⟨[], ds⟩ [] = .done k (tr1.reverse ++ []) :=
                privOnly_joint_done_no_public base hgenPriv (past := []) (fun _ h => by cases h) hgen
              have hnil : (tr1.filter fun entry => ordinary entry.phase) = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro entry hentry hord
                rw [privOnly_trace_not_ord hgenPriv hgen entry hentry] at hord
                cases hord
              have hgameEq : game l b A e r =
                  (keyProgram l e >>= fun k' =>
                    interact k' b (b.stateful + b.stateless + b.hash + 1) {} (A r k'.publicKey.bytes) >>=
                    finish k'.publicKey) := rfl
              rw [hgameEq, jointPublicQueries_bind_done base (keyProgram l e) _ ⟨[], ds⟩ s1 [] tr1 k hgen hgenDone,
                hnil, List.map_nil, List.nil_append, List.append_nil]
              have hbindPref : jointPublicQueries base
                  (interact k b (b.stateful + b.stateless + b.hash + 1) {} (A r k.publicKey.bytes)) s1 tr1.reverse <+:
                  jointPublicQueries base
                    (interact k b (b.stateful + b.stateless + b.hash + 1) {} (A r k.publicKey.bytes) >>= finish k.publicKey)
                    s1 tr1.reverse :=
                jointPublicQueries_prefix_bind base _ _ s1 tr1.reverse
              exact h1.trans (h2.trans hbindPref)

/-! ### 3. Unconditional prefix comparability of `qs_prior` across resampled slot `idx` -/

private theorem keyProgram_eq_splitSeed (l : Layout) (e : Fin (2 ^ 384)) :
    keyProgram l e =
      Oracle.generateKey (query .keygen)
        (seedNode (splitSeed e).1) (seedNode (splitSeed e).2.1) (seedNode (splitSeed e).2.2) l := by
  have hbase : SeedRange = 256 ^ 16 := by decide
  have h1 : (⟨beBytes 16 (e.val / 2 ^ 256), beBytes_length ..⟩ : Node) = seedNode (splitSeed e).1 := rfl
  have h2 : (⟨beBytes 16 (e.val / 2 ^ 128), beBytes_length ..⟩ : Node) = seedNode (splitSeed e).2.1 := by
    apply Subtype.ext
    change beBytes 16 (e.val / 2 ^ 128) = beBytes 16 ((e.val / 2 ^ 128) % SeedRange)
    rw [hbase]; exact (seedWordBytes 16 (e.val / 2 ^ 128)).symm
  have h3 : (⟨beBytes 16 e.val, beBytes_length ..⟩ : Node) = seedNode (splitSeed e).2.2 := by
    apply Subtype.ext
    change beBytes 16 e.val = beBytes 16 (e.val % SeedRange)
    rw [hbase]; exact (seedWordBytes 16 e.val).symm
  unfold keyProgram
  dsimp only
  rw [h1, h2, h3]

private theorem beforeFreshDraw_insertAt_eq {α : Type} :
    ∀ (p : Query α) (answers : List (Bytes × Digest))
      (idx : Nat) (d₁ d₂ : Digest) (rest : List Digest),
      idx ≤ rest.length →
      beforeFreshDraw p ⟨answers, insertAt idx d₁ rest⟩ idx =
        beforeFreshDraw p ⟨answers, insertAt idx d₂ rest⟩ idx
  | .done _, _, _, _, _, _, _ => rfl
  | .ask role a next, answers, idx, d₁, d₂, rest, hidx => by
      simp only [beforeFreshDraw]
      cases hl : answers.lookup a with
      | some v =>
          exact congrArg (Option.map _) (beforeFreshDraw_insertAt_eq (next v) answers idx d₁ d₂ rest hidx)
      | none =>
          cases idx with
          | zero =>
              cases rest <;> simp [insertAt]
          | succ k =>
              cases rest with
              | nil => simp at hidx
              | cons r₀ rs =>
                  simp only [insertAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                  exact congrArg (Option.map _)
                    (beforeFreshDraw_insertAt_eq (next r₀) ((a, r₀) :: answers) k d₁ d₂ rs (by simp at hidx; omega))

private theorem insertAt_getElem_self {α : Type} :
    ∀ (idx : Nat) (d : α) (rest : List α), idx ≤ rest.length →
      (insertAt idx d rest)[idx]? = some d
  | 0, d, rest, _ => by cases rest <;> simp [insertAt]
  | k + 1, d, [], h => by simp at h
  | k + 1, d, x :: xs, h => by
      simp only [insertAt, List.getElem?_cons_succ]
      exact insertAt_getElem_self k d xs (by simp at h; omega)

private theorem insertAt_length_eq {α : Type} :
    ∀ (idx : Nat) (d : α) (rest : List α), idx ≤ rest.length →
      (insertAt idx d rest).length = rest.length + 1
  | 0, d, rest, _ => by cases rest <;> simp [insertAt]
  | k + 1, d, [], h => by simp at h
  | k + 1, d, x :: xs, h => by
      simp only [insertAt, List.length_cons]
      exact congrArg Nat.succ (insertAt_length_eq k d xs (by simp at h; omega))

/-- Unconditional prefix comparability of `qs_prior` when slot `idx` is resampled
    between two good draws `d₁` and `d₂` on a fixed complement `rest`. -/
theorem qs_prior_comparable
    {l : Layout} (hpos : 0 < l.depth) {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {idx : Nat} {rest : List Digest}
    (hidx : idx ≤ rest.length)
    (hseedGood : goodPubSeed e)
    {d₁ d₂ : Digest}
    (good₁ : badDrawBool e rest d₁ = false)
    (good₂ : badDrawBool e rest d₂ = false)
    {out₁ : Output} {tr₁ : Trace} {last₁ : Table}
    {pref₁ : DrawPrefix} {firstRow₁ : Entry} {after₁ : Trace}
    (hrun₁ : (game l b A e r).sample ⟨[], insertAt idx d₁ rest⟩ = some (out₁, tr₁, last₁))
    (hbfd₁ : beforeFreshDraw (game l b A e r) ⟨[], insertAt idx d₁ rest⟩ idx = some pref₁)
    (hsplit₁ : tr₁ = pref₁.trace ++ firstRow₁ :: after₁)
    (hpriv₁ : ordinary firstRow₁.phase = false)
    (hnc₁ : ¬ IsControlOrRootInput (seedNode (splitSeed e).2.2) firstRow₁.input)
    (hinp₁ : firstRow₁.input = pref₁.input) :
    qs_prior l b A e r idx (insertAt idx d₁ rest) <+:
      qs_prior l b A e r idx (insertAt idx d₂ rest) ∨
    qs_prior l b A e r idx (insertAt idx d₂ rest) <+:
      qs_prior l b A e r idx (insertAt idx d₁ rest) := by
  let ds₁ := insertAt idx d₁ rest
  let ds₂ := insertAt idx d₂ rest
  have hget₁ : ds₁[idx]? = some d₁ := insertAt_getElem_self idx d₁ rest hidx
  have hget₂ : ds₂[idx]? = some d₂ := insertAt_getElem_self idx d₂ rest hidx
  have hbfd₂ : beforeFreshDraw (game l b A e r) ⟨[], ds₂⟩ idx = some pref₁ := by
    rw [← beforeFreshDraw_insertAt_eq (game l b A e r) [] idx d₁ d₂ rest hidx]
    exact hbfd₁
  unfold qs_prior
  rw [hget₁, hget₂, hrun₁]
  cases hrun₂ : (game l b A e r).sample ⟨[], ds₂⟩ with
  | none => exact Or.inr List.nil_prefix
  | some out₂ =>
      rcases out₂ with ⟨v₂, tr₂, last₂⟩
      rw [hbfd₁, hbfd₂]
      cases hgen₁ : (keyProgram l e).sample ⟨[], ds₁⟩ with
      | none => exact Or.inl List.nil_prefix
      | some kg₁ =>
          cases hgen₂ : (keyProgram l e).sample ⟨[], ds₂⟩ with
          | none => exact Or.inr List.nil_prefix
          | some kg₂ =>
              rcases kg₁ with ⟨k₁, kgTr₁, s₁⟩
              rcases kg₂ with ⟨k₂, kgTr₂, s₂⟩
              letI : HashSemantics := world last₁
              let base₁ := released k₁.publicKey (bitcoinSchedule l b A e r)
              let base₂ := @released (world last₂) k₂.publicKey (@bitcoinSchedule (world last₂) n l b A e r)
              let rel₁ := releaseFor pref₁.input d₁ base₁
              let rel₂ := releaseFor pref₁.input d₂ base₂
              let BadAnchor : Bytes → Prop := fun a =>
                IsControlOrRootInput (seedNode (splitSeed e).2.2) a ∨ a ≠ pref₁.input
              have hbad : ∀ a, IsControlOrRootInput (seedNode (splitSeed e).2.2) a → BadAnchor a :=
                fun _ h => Or.inl h
              have hnotBad : ¬ BadAnchor firstRow₁.input :=
                fun h => h.elim hnc₁ (fun hne => hne hinp₁)
              have hlen₁ : ds₁.length = rest.length + 1 := insertAt_length_eq idx d₁ rest hidx
              have htLen : ds₁.length - idx = rest.length - idx + 1 := by omega
              have hnoHitGame : ¬ HitsAtFreshLen BadAnchor (rest.length - idx + 1)
                  (game l b A e r) ⟨[], ds₁⟩ := by
                rw [← htLen]
                exact not_hitsAtFreshLen_of_beforeFreshDraw (game l b A e r) ⟨[], ds₁⟩ idx pref₁
                  out₁ tr₁ last₁ firstRow₁ after₁ (by simp [hlen₁]; omega) hrun₁ hbfd₁ hsplit₁ hpriv₁ hnotBad
              have hkgEq := keyProgram_eq_splitSeed l e
              have hkgCoupled := generateKey_phase_coupled (BadAnchor := BadAnchor)
                (releaseL := rel₁) (releaseR := rel₂) good₁ good₂ hbad l hpos idx hidx
              rw [← hkgEq] at hkgCoupled
              rcases hkgCoupled with
                  ⟨kL, kR, trL, trR, nextL, nextR, f₁, p₁, hrelK, runL, runR, jL, jR, inv₁⟩ |
                  stopL | stopR | ⟨_, _, exhL, _⟩ | hbadKg
              · rw [hgen₁] at runL; cases runL
                rw [hgen₂] at runR; cases runR
                rcases hrelK with ⟨hskL, hskR, hprfL, hprfR, hpkEq, hpubR, hslRootR, hsfRootR, hlayL, hlayR⟩
                have hlayEq : k₁.layout = k₂.layout := hlayL.trans hlayR.symm
                have hnoHitInter : ¬ HitsAtFreshLen BadAnchor (rest.length - idx + 1)
                    (interact k₁ b (b.stateful + b.stateless + b.hash + 1) {} (A r k₁.publicKey.bytes)) s₁ := by
                  intro hhit
                  apply hnoHitGame
                  have hgameEq : game l b A e r =
                      (keyProgram l e >>= fun k' =>
                        interact k' b (b.stateful + b.stateless + b.hash + 1) {} (A r k'.publicKey.bytes) >>=
                        finish k'.publicKey) := rfl
                  rw [hgameEq]
                  exact HitsAtFreshLen.bind_right hgen₁ (HitsAtFreshLen.bind_left hhit)
                have hunrel : ∀ a₀ f' p' uL uR pL pR,
                    ¬ BadAnchor a₀ →
                    PostDrawInv rest a₀ d₁ d₂ f' p' uL uR pL pR →
                    (∀ a ∈ f', uL.answers.lookup a ≠ none → rel₁ pL a = false) ∧
                    (∀ a ∈ f', uR.answers.lookup a ≠ none → rel₂ pR a = false) := by
                  intro a₀ f' p' uL uR pL pR hnb postInv
                  have ha₀ : a₀ = pref₁.input :=
                    Classical.byContradiction (fun hne => hnb (Or.inr hne))
                  subst ha₀
                  constructor
                  · intro a ha hlook
                    rcases postInv.full.forbSwapL a ha hlook with rfl | hswapNe
                    · simp [rel₁, releaseFor]
                    · have hmem := swapDraw_ne_imp_mem_fullStopChunks d₁ d₂ a hswapNe
                      simp [rel₁, releaseFor, hmem]
                  · intro a ha hlook
                    rcases postInv.full.forbSwapR a ha hlook with rfl | hswapNe
                    · simp [rel₂, releaseFor]
                    · have hmem := swapDraw_ne_imp_mem_fullStopChunks d₂ d₁ a hswapNe
                      simp [rel₂, releaseFor, hmem]
                have hsign : ∀ (req : Request) (counter : Option UInt64)
                    (f' : List Bytes) (p' : List (Bytes × Bytes))
                    (uL uR : Table) (pL pR : Trace),
                    PreOrPostInv BadAnchor (rest.length - idx + 1) rest d₁ d₂ f' p' uL uR pL pR →
                    PrePostCoupled BadAnchor (rest.length - idx + 1) rest d₁ d₂ rel₁ rel₂ (SigFieldRel d₁ d₂) f' p'
                      (Oracle.sign (query .signing) req.message req.context k₁ counter req.randomness)
                      (Oracle.sign (query .signing) req.message req.context k₂ counter req.randomness)
                      uL uR pL pR := by
                  intro req counter f' p' uL uR pL pR inv'
                  exact sign_prepost_coupled good₁ good₂ hseedGood k₁ k₂ hskL hskR hprfL hprfR
                    hpkEq hpubR hsfRootR hslRootR hlayEq req.message req.context counter req.randomness
                    inv' (by rw [hpubR]; exact hbad)
                have hres := inv₁.interact_public_prefix_until_publish_auto k₁ k₂ hpkEq hlayEq
                  b (b.stateful + b.stateless + b.hash + 1) {} (A r k₁.publicKey.bytes)
                  rel₁ rel₂ hnoHitInter hunrel hsign
                simpa only [List.append_nil, hpkEq, rel₁, rel₂, base₁, base₂] using hres
              · have hgenPriv : PrivOnly (keyProgram l e) := privOnly_generateKey _ _ _ l
                have hdone := privOnly_joint_done_no_public rel₁ hgenPriv (past := []) (fun _ h => by cases h) hgen₁
                rw [hdone] at stopL; simp [JointOutcome.isStop] at stopL
              · have hgenPriv : PrivOnly (keyProgram l e) := privOnly_generateKey _ _ _ l
                have hdone := privOnly_joint_done_no_public rel₂ hgenPriv (past := []) (fun _ h => by cases h) hgen₂
                rw [hdone] at stopR; simp [JointOutcome.isStop] at stopR
              · have hgenPriv : PrivOnly (keyProgram l e) := privOnly_generateKey _ _ _ l
                have hdone := privOnly_joint_done_no_public rel₁ hgenPriv (past := []) (fun _ h => by cases h) hgen₁
                rw [hdone] at exhL; cases exhL
              · exfalso; apply hnoHitGame
                have hgameEq : game l b A e r =
                    (keyProgram l e >>= fun k' =>
                      interact k' b (b.stateful + b.stateless + b.hash + 1) {} (A r k'.publicKey.bytes) >>=
                      finish k'.publicKey) := rfl
                rw [hgameEq]
                exact HitsAtFreshLen.bind_left hbadKg

end Shrincs.Security.ROM.FirstHidden
