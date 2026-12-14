import Proofs.ROMBound
import Proofs.JointStopClassified
import Proofs.PreOrPostCoupling
import Proofs.ScheduledSignSegment
import Proofs.StatefulInspectInputs
import Proofs.VerifyInspectInputs
import Proofs.BxSignCache
import Proofs.IssuedSignerShape

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay DigestSpace Stateless

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512
attribute [local irreducible] domain

/-! ### 1. Tape-level 16-byte truncation distinctness -/

/-- Decidable predicate asserting that all 16-byte truncations of digests on a
    tape `ds` are pairwise distinct. -/
def tapeTruncDistinct : List Digest → Bool
  | [] => true
  | d :: ds => !(ds.map truncate16).contains (truncate16 d) && tapeTruncDistinct ds

theorem tapeTruncDistinct_cons {d : Digest} {ds : List Digest} :
    tapeTruncDistinct (d :: ds) = true ↔
      truncate16 d ∉ ds.map truncate16 ∧ tapeTruncDistinct ds = true := by
  simp [tapeTruncDistinct]

theorem tapeTruncDistinct_nodup :
    ∀ {ds : List Digest}, tapeTruncDistinct ds = true → (ds.map truncate16).Nodup
  | [], _ => List.nodup_nil
  | d :: ds, h => by
      obtain ⟨hnot, hrest⟩ := tapeTruncDistinct_cons.mp h
      exact List.nodup_cons.mpr ⟨hnot, tapeTruncDistinct_nodup hrest⟩

theorem tapeTruncDistinct_not_mem_eraseIdx :
    ∀ {ds : List Digest} {idx : Nat} (h : idx < ds.length),
      tapeTruncDistinct ds = true →
      truncate16 (ds[idx]'h) ∉ (ds.eraseIdx idx).map truncate16
  | [], _, h, _ => by simp at h
  | d :: ds, 0, _, hdist => by
      simpa using (tapeTruncDistinct_cons.mp hdist).1
  | d :: ds, idx + 1, h, hdist => by
      obtain ⟨hnot, hrest⟩ := tapeTruncDistinct_cons.mp hdist
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, List.map_cons, List.mem_cons, not_or]
      refine ⟨fun heq => hnot (heq ▸ List.mem_map_of_mem (List.getElem_mem (by simp at h; omega))),
        tapeTruncDistinct_not_mem_eraseIdx (by simp at h; omega) hrest⟩

/-- A table invariant ensuring every cached 16-byte output uniquely identifies
    its key and is disjoint from all remaining fresh tape truncations. -/
private structure TruncUniqueTable (s : Table) : Prop where
  freshDist : tapeTruncDistinct s.fresh = true
  cacheInj : ∀ a₁ a₂ d₁ d₂,
    s.answers.lookup a₁ = some d₁ →
    s.answers.lookup a₂ = some d₂ →
    truncate16 d₁ = truncate16 d₂ →
    a₁ = a₂
  cacheFreshDisj : ∀ a d,
    s.answers.lookup a = some d →
    truncate16 d ∉ s.fresh.map truncate16

private theorem truncUniqueTable_answer {s next : Table} {a : Bytes} {d : Digest}
    (inv : TruncUniqueTable s) (hans : s.answer a = some (d, next)) :
    TruncUniqueTable next ∧ next.answers.lookup a = some d ∧
    (∀ x dx, s.answers.lookup x = some dx → next.answers.lookup x = some dx) := by
  unfold Table.answer at hans
  cases hl : s.answers.lookup a with
  | some d' =>
      simp only [hl, Option.some.injEq, Prod.mk.injEq] at hans
      rcases hans with ⟨rfl, rfl⟩
      exact ⟨inv, hl, fun _ _ h => h⟩
  | none =>
      cases hf : s.fresh with
      | nil => simp [hl, hf] at hans
      | cons d' rest' =>
          simp only [hl, hf, Option.some.injEq, Prod.mk.injEq] at hans
          rcases hans with ⟨rfl, rfl⟩
          have hfresh := inv.freshDist
          rw [hf] at hfresh
          obtain ⟨hnot, hrest⟩ := tapeTruncDistinct_cons.mp hfresh
          have hdisj := inv.cacheFreshDisj
          rw [hf] at hdisj
          refine ⟨⟨hrest, ?_, ?_⟩, by simp [List.lookup], ?_⟩
          · intro a₁ a₂ d₁ d₂ h₁ h₂ htr
            by_cases h1 : a₁ = a
            · subst h1
              simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h₁
              subst h₁
              by_cases h2 : a₂ = a₁
              · exact h2.symm
              · simp only [List.lookup, beq_eq_false_iff_ne.mpr h2] at h₂
                exact absurd (htr ▸ List.mem_cons_self) (hdisj a₂ d₂ h₂)
            · simp only [List.lookup, beq_eq_false_iff_ne.mpr h1] at h₁
              by_cases h2 : a₂ = a
              · subst h2
                simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h₂
                subst h₂
                exact absurd (htr.symm ▸ List.mem_cons_self) (hdisj a₁ d₁ h₁)
              · simp only [List.lookup, beq_eq_false_iff_ne.mpr h2] at h₂
                exact inv.cacheInj a₁ a₂ d₁ d₂ h₁ h₂ htr
          · intro x dx hx
            by_cases hxa : x = a
            · subst hxa
              simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hx
              subst hx
              exact hnot
            · simp only [List.lookup, beq_eq_false_iff_ne.mpr hxa] at hx
              intro hmem
              exact hdisj x dx hx (List.mem_cons_of_mem _ hmem)
          · intro x dx hx
            have hne : x ≠ a := fun h => by rw [h, hl] at hx; cases hx
            simp [List.lookup, beq_eq_false_iff_ne.mpr hne, hx]

private theorem sample_truncUnique {p : Query α} {s last : Table} {v : α} {tr : Trace}
    (inv : TruncUniqueTable s)
    (run : p.sample s = some (v, tr, last)) :
    TruncUniqueTable last ∧
    (∀ e ∈ tr, last.answers.lookup e.input = some e.output) ∧
    (∀ x dx, s.answers.lookup x = some dx → last.answers.lookup x = some dx) := by
  induction p generalizing s last v tr with
  | done _ =>
      cases run
      exact ⟨inv, fun _ h => by simp at h, fun _ _ h => h⟩
  | ask role a next ih =>
      simp only [Query.sample, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
      obtain ⟨⟨d, mid⟩, hans, ⟨v', es, fin⟩, hsub, heq⟩ := run
      cases heq
      obtain ⟨invMid, hmidA, hmonoMid⟩ := truncUniqueTable_answer inv hans
      obtain ⟨invFin, hes, hmonoFin⟩ := ih d invMid hsub
      refine ⟨invFin, ?_, fun x dx hx => hmonoFin x dx (hmonoMid x dx hx)⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · exact hmonoFin a d hmidA
      · exact hes e hmem

/-- Distinct 16-byte tape truncations imply zero 16-byte output collisions
    across the entire sampled execution trace. -/
theorem tapeTruncDistinct_imp_no_conflict {p : Query α} {ds : List Digest}
    {v : α} {tr : Trace} {last : Table}
    (hdist : tapeTruncDistinct ds = true)
    (run : p.sample ⟨[], ds⟩ = some (v, tr, last)) :
    ¬ TraceConflict truncate16 tr := by
  have inv0 : TruncUniqueTable ⟨[], ds⟩ := ⟨hdist,
    fun _ _ _ _ h => by simp [List.lookup] at h,
    fun _ _ h => by simp [List.lookup] at h⟩
  obtain ⟨invLast, htr, _⟩ := sample_truncUnique inv0 run
  intro ⟨e₁, h₁, e₂, h₂, hne, htrEq⟩
  exact hne (invLast.cacheInj e₁.input e₂.input e₁.output e₂.output (htr e₁ h₁) (htr e₂ h₂) htrEq)

private theorem countP_contains_truncate16_le (xs : List Node) :
    domain.countP (fun d => xs.contains (truncate16 d)) ≤ xs.length * 2 ^ 128 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      have hsub : ∀ d ∈ domain, (y :: ys).contains (truncate16 d) = true →
          decide (truncate16 d = y) = true ∨ ys.contains (truncate16 d) = true := by
        intro d _ h
        simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with heq | hmem
        · exact Or.inl (decide_eq_true heq)
        · exact Or.inr hmem
      have hunion : domain.countP (fun d => (y :: ys).contains (truncate16 d)) ≤
          domain.countP (fun d => decide (truncate16 d = y)) +
          domain.countP (fun d => ys.contains (truncate16 d)) := by
        clear ih
        generalize domain = dom at hsub ⊢
        induction dom with
        | nil => simp
        | cons d rest ihd =>
            have hd := hsub d List.mem_cons_self
            have hrest := ihd (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
            simp only [List.countP_cons]
            cases hc : (y :: ys).contains (truncate16 d)
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              cases decide (truncate16 d = y) <;> cases ys.contains (truncate16 d) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega
            · rcases hd hc with h1 | h2
              · rw [h1]; cases ys.contains (truncate16 d) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega
              · rw [h2]; cases decide (truncate16 d = y) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega
      have hfib : domain.countP (fun d => decide (truncate16 d = y)) ≤ 2 ^ 128 :=
        prefix_fiber y
      have hlen : (y :: ys).length * 2 ^ 128 = 2 ^ 128 + ys.length * 2 ^ 128 := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hlen]
      exact Nat.le_trans hunion (Nat.add_le_add hfib ih)

private theorem countP_map_const_add {α : Type} (xs : List α) (f g : α → Bool) :
    xs.countP (fun x => f x || g x) ≤ xs.countP f + xs.countP g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.countP_cons]
      cases f x <;> cases g x <;> simp <;> omega

private theorem sum_map_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem draws_length_eq (q : Nat) :
    (Grinding.draws domain q).length = domain.length ^ q := by
  induction q with
  | zero => simp [Grinding.draws]
  | succ q ih =>
      simp only [Grinding.draws, List.length_flatMap, List.length_map, ih]
      rw [sum_map_const, Nat.pow_succ, Nat.mul_comm]

private theorem mem_draws_length {q : Nat} {ds : List Digest}
    (h : ds ∈ Grinding.draws domain q) : ds.length = q := by
  induction q generalizing ds with
  | zero =>
      simp only [Grinding.draws, List.mem_singleton] at h
      subst h; rfl
  | succ q ih =>
      simp only [Grinding.draws, List.mem_flatMap, List.mem_map] at h
      obtain ⟨_, _, ds', hds', rfl⟩ := h
      simp [ih hds']

/-- Counting bound on tapes with a 16-byte truncation collision:
    at most `q * q * 2^128 / 2^256` fraction of `domain^q`. -/
theorem countP_not_tapeTruncDistinct_le (q : Nat) :
    (Grinding.draws domain q).countP (fun ds => !tapeTruncDistinct ds) * domain.length ≤
      domain.length ^ q * (q * q * 2 ^ 128) := by
  induction q with
  | zero => simp [Grinding.draws, tapeTruncDistinct]
  | succ q ih =>
      have hsplit : (Grinding.draws domain (q + 1)).countP (fun ds => !tapeTruncDistinct ds) =
          (domain.map fun d =>
            (Grinding.draws domain q).countP (fun ds =>
              (ds.map truncate16).contains (truncate16 d) || !tapeTruncDistinct ds)).sum := by
        simp only [Grinding.draws, List.countP_flatMap, List.countP_map,
          Function.comp_def, tapeTruncDistinct, Bool.not_and, Bool.not_not]
      rw [hsplit]
      have hterm : ∀ d ∈ domain,
          (Grinding.draws domain q).countP (fun ds =>
            (ds.map truncate16).contains (truncate16 d) || !tapeTruncDistinct ds) ≤
          (Grinding.draws domain q).countP (fun ds => (ds.map truncate16).contains (truncate16 d)) +
          (Grinding.draws domain q).countP (fun ds => !tapeTruncDistinct ds) := fun d _ =>
        countP_map_const_add _ _ _
      have hsum_le : ∀ (xs : List Digest) (f g : Digest → Nat),
          (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
        intro xs f g hle
        induction xs with
        | nil => simp
        | cons x xs ihx =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (hle x List.mem_cons_self)
              (ihx (fun y hy => hle y (List.mem_cons_of_mem _ hy)))
      have h1 := hsum_le domain _ _ hterm
      have hsum_add : ∀ (xs : List Digest) (f g : Digest → Nat),
          (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
        intro xs f g
        induction xs with
        | nil => simp
        | cons x xs ihx => simp [ihx]; omega
      rw [hsum_add] at h1
      have h2 : (domain.map fun _ => (Grinding.draws domain q).countP (fun ds => !tapeTruncDistinct ds)).sum =
          domain.length * (Grinding.draws domain q).countP (fun ds => !tapeTruncDistinct ds) :=
        sum_map_const domain _
      rw [h2] at h1
      have hswap : (domain.map fun d =>
          (Grinding.draws domain q).countP (fun ds => (ds.map truncate16).contains (truncate16 d))).sum =
          ((Grinding.draws domain q).map fun ds =>
            domain.countP (fun d => (ds.map truncate16).contains (truncate16 d))).sum := by
        clear h1 h2 ih hterm hsplit
        generalize domain = dom
        generalize Grinding.draws dom q = tapes
        induction dom with
        | nil => simp [sum_map_const]
        | cons d ds ihd =>
            simp only [List.map_cons, List.sum_cons, ihd]
            clear ihd
            induction tapes with
            | nil => simp
            | cons t ts iht =>
                simp only [List.countP_cons, List.map_cons, List.sum_cons] at iht ⊢
                cases (t.map truncate16).contains (truncate16 d) <;>
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega
      rw [hswap] at h1
      have hcoll : ((Grinding.draws domain q).map fun ds =>
          domain.countP (fun d => (ds.map truncate16).contains (truncate16 d))).sum ≤
          domain.length ^ q * (q * 2 ^ 128) := by
        have hle : ((Grinding.draws domain q).map fun ds =>
            domain.countP (fun d => (ds.map truncate16).contains (truncate16 d))).sum ≤
            ((Grinding.draws domain q).map fun _ => q * 2 ^ 128).sum := by
          have : ∀ (xs : List (List Digest)) (f g : List Digest → Nat),
              (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
            intro xs f g hle'
            induction xs with
            | nil => simp
            | cons x xs ihx =>
                simp only [List.map_cons, List.sum_cons]
                exact Nat.add_le_add (hle' x List.mem_cons_self)
                  (ihx (fun y hy => hle' y (List.mem_cons_of_mem _ hy)))
          apply this
          intro ds hds
          have hlen : (ds.map truncate16).length = q := by
            simp [mem_draws_length hds]
          rw [← hlen]
          exact countP_contains_truncate16_le (ds.map truncate16)
        rw [sum_map_const, draws_length_eq] at hle
        exact hle
      have hmul := Nat.mul_le_mul_right domain.length h1
      rw [Nat.add_mul] at hmul
      have hrec : domain.length * (Grinding.draws domain q).countP (fun ds => !tapeTruncDistinct ds) * domain.length ≤
          domain.length ^ (q + 1) * (q * q * 2 ^ 128) := by
        calc domain.length * (Grinding.draws domain q).countP (fun ds => !tapeTruncDistinct ds) * domain.length
            = domain.length * ((Grinding.draws domain q).countP (fun ds => !tapeTruncDistinct ds) * domain.length) := by
                rw [Nat.mul_assoc]
          _ ≤ domain.length * (domain.length ^ q * (q * q * 2 ^ 128)) := Nat.mul_le_mul_left _ ih
          _ = domain.length ^ (q + 1) * (q * q * 2 ^ 128) := by
                rw [← Nat.mul_assoc, Nat.pow_succ domain.length q, Nat.mul_comm domain.length (domain.length ^ q)]
      have hcoll' : ((Grinding.draws domain q).map fun ds =>
          domain.countP (fun d => (ds.map truncate16).contains (truncate16 d))).sum * domain.length ≤
          domain.length ^ (q + 1) * (q * 2 ^ 128) := by
        calc _ ≤ domain.length ^ q * (q * 2 ^ 128) * domain.length := Nat.mul_le_mul_right _ hcoll
          _ = domain.length ^ (q + 1) * (q * 2 ^ 128) := by
                rw [Nat.pow_succ domain.length q]; ac_rfl
      have hsum_bound : domain.length ^ (q + 1) * (q * 2 ^ 128) +
          domain.length ^ (q + 1) * (q * q * 2 ^ 128) ≤
          domain.length ^ (q + 1) * ((q + 1) * (q + 1) * 2 ^ 128) := by
        rw [← Nat.mul_add]
        apply Nat.mul_le_mul_left
        have hq : q + q * q ≤ (q + 1) * (q + 1) := by
          have : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
          omega
        calc q * 2 ^ 128 + q * q * 2 ^ 128 = (q + q * q) * 2 ^ 128 := (Nat.add_mul _ _ _).symm
          _ ≤ (q + 1) * (q + 1) * 2 ^ 128 := Nat.mul_le_mul_right _ hq
      exact Nat.le_trans hmul (Nat.le_trans (Nat.add_le_add hcoll' hrec) hsum_bound)

/-! ### 2. Scheduled-response clocks, `publicGrind` exclusion, and `joint_stop_not_released_earlier` -/

/-- Any non-control, non-root input fails `publicGrind` for every signature. -/
theorem publicGrind_false_of_not_controlOrRoot [HashSemantics]
    {pk : StatefulPublicKey} {z : Triple} {a : Bytes}
    (hnc : ¬ IsControlOrRootInput pk.seed a) :
    publicGrind pk z a = false := by
  by_cases h : publicGrind pk z a = true
  · exfalso
    unfold publicGrind at h
    cases hdec : decodeSignature z.signature with
    | none => simp [hdec] at h
    | some sig =>
        cases sig with
        | stateless _ => simp [hdec] at h
        | stateful s =>
            simp only [hdec] at h
            cases hbm : boundMessage z.context pk.slRoot z.message with
            | error _ => simp [hbm] at h
            | ok f =>
                simp only [hbm, Id.run] at h
                obtain ⟨j, _, ha⟩ := List.any_eq_true.mp h
                rw [beq_iff_eq] at ha
                exact hnc (Or.inl ⟨s.position, messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f, j.toUInt16, ha⟩)
  · exact Bool.eq_false_iff.mpr h

/-- Clock-preserving version of `responses_signed_segment`: the signer segment
    finishes at exact trace clock `event.1`. -/
theorem responses_signed_segment_clock [HashSemantics]
    (k : StatefulSecretKey) (b : Budget) :
    ∀ fuel (t : Transcript) (program : Program) (past : Trace)
      (event : Nat × Reply) (z : Triple),
      event ∈ responses k b fuel t program past.length →
      signed event = some z →
      ∃ segment ∈ signSegments k b evalHash fuel t program past,
        SignedSegment k z segment ∧
        segment.1.length + segment.2.length = event.1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro t program past event z member _
      cases program <;> simp [responses] at member
  | succ fuel ih =>
      intro t program past event z member signedZ
      cases program with
      | finish _ => simp [responses] at member
      | hash a next =>
          let used := t.direct + Cost.blocks a.length
          by_cases over : used > b.hash
          · have denied : ¬ used ≤ b.hash := by omega
            simp [responses, used, denied] at member
          · have admitted : used ≤ b.hash := by omega
            simp [responses, used, admitted] at member
            rcases member with head | rest
            · subst event; simp [signed] at signedZ
            · let row : Entry := ⟨.direct, a, evalHash a⟩
              have clock : (past ++ [row]).length = past.length + 1 := by simp
              obtain ⟨segment, segMem, src, hclk⟩ := ih {t with direct := used} (next (evalHash a))
                (past ++ [row]) event z (by simpa [clock] using rest) signedZ
              refine ⟨segment, ?_, src, hclk⟩
              simpa [signSegments, used, over, row] using segMem
      | sign req next =>
          let res := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet, none)
          let sf := t.stateful + res.2.isSome.toNat
          let sl := t.stateless + res.2.isNone.toNat
          let counter := res.2.map (·.counter)
          let signer := Oracle.sign (query .signing) req.message req.context k counter req.randomness
          let result := Shrincs.sign req.message req.context k.bytes counter req.randomness
          let now := past.length + (signer.audit evalHash).2.length
          let issued := match result with
            | .error _ => t.issued
            | .ok sig => ⟨req.context, req.message, sig⟩ :: t.issued
          let nextT : Transcript := {t with wallet := res.1, issued, stateful := sf, stateless := sl}
          by_cases over : sf > b.stateful ∨ sl > b.stateless
          · simp [responses, res, sf, sl, over] at member
          · have readEq : signer.read evalHash = result := by
              simp only [signer, result, Shared.read_sign, Oracle.sign_sha256]
            have noSf : ¬ sf > b.stateful := by omega
            have noSl : ¬ sl > b.stateless := by omega
            simp only [responses] at member
            simp [res, sf, sl, noSf, noSl] at member
            rcases member with head | rest
            · subst event
              change signed (now, .sign req.context req.message result) = some z at signedZ
              cases hresult : result with
              | error _ => simp [signed, hresult] at signedZ
              | ok sig =>
                  have triple : z = ⟨req.context, req.message, sig⟩ := by
                    simpa [signed, hresult] using signedZ.symm
                  subst z
                  refine ⟨(past, (signer.audit evalHash).2), ?_, ⟨counter, req.randomness, by simpa [result] using hresult, rfl⟩, rfl⟩
                  simp [signSegments, res, sf, sl, over, signer, readEq, result, counter]
            · have clock : (past ++ (signer.audit evalHash).2).length = now := by simp [now]
              have rest' : event ∈ responses k b fuel nextT (next result) now := rest
              obtain ⟨segment, segMem, src, hclk⟩ := ih nextT (next result)
                (past ++ (signer.audit evalHash).2) event z (by simpa [clock] using rest') signedZ
              refine ⟨segment, ?_, src, hclk⟩
              simp only [signSegments]
              simp [res, sf, sl, noSf, noSl, readEq, signer, result, counter]
              exact Or.inr segMem

/-- Clock-preserving version of `sampled_scheduled_signed_segment`: the signer
    segment finishes at exact trace clock `event.1`, after `keyTrace`. -/
theorem sampled_scheduled_signed_segment_clock
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some (out, tr, last))
    {event : Nat × Reply} {z : Triple}
    (member : event ∈ @bitcoinSchedule (world last) n l b A e r)
    (signedZ : signed event = some z) :
    letI : HashSemantics := world last
    ∃ (keyTrace : Trace) (segment : Trace × Trace) (suffix : Trace),
      (keyProgram l e).audit evalHash = (keyFromTape l e, keyTrace) ∧
      SignedSegment (keyFromTape l e) z segment ∧
      keyTrace <+: segment.1 ∧
      segment.1.length + segment.2.length = event.1 ∧
      tr = segment.1 ++ segment.2 ++ suffix := by
  letI : HashSemantics := world last
  obtain ⟨key, keyTrace, afterKey, interTrace, afterInter, result, finalTrace,
    genRun, interRun, finishRun, traceEq, _, _⟩ := sampled_game_sign_segments run
  have agreed (row : Entry) (rowMem : row ∈ interTrace) :
      evalHash row.input = row.output := by
    have inFull : row ∈ tr := by
      rw [traceEq]
      exact List.mem_append_left _ (List.mem_append_right _ rowMem)
    change (last.answers.lookup row.input).getD _ = row.output
    rw [(sample_lookup run).1 row inFull]; rfl
  have interAudit :
      (interact key b (b.stateful + b.stateless + b.hash + 1) {}
        (A r key.publicKey.bytes)).audit evalHash = (result, interTrace) :=
    audit_of_sample interRun evalHash agreed
  have genAgreed (row : Entry) (rowMem : row ∈ keyTrace) :
      evalHash row.input = row.output := by
    have inFull : row ∈ tr := by
      rw [traceEq]
      exact List.mem_append_left _ (List.mem_append_left _ rowMem)
    change (last.answers.lookup row.input).getD _ = row.output
    rw [(sample_lookup run).1 row inFull]; rfl
  have genAudit : (keyProgram l e).audit evalHash = (key, keyTrace) :=
    audit_of_sample genRun evalHash genAgreed
  have keyEq : key = keyFromTape l e := by
    have h := congrArg Prod.fst genAudit
    rw [audit_read, keyProgram_read] at h
    simpa only [] using h.symm
  subst key
  have scheduleClock :
      ((Oracle.generateKey (query .keygen)
        (keyFromTape l e).skSeed (keyFromTape l e).skPrf
        (keyFromTape l e).publicKey.seed l).audit evalHash).2.length = keyTrace.length := by
    change ((keyProgram l e).audit evalHash).2.length = keyTrace.length
    rw [genAudit]
  have scheduleMem : event ∈ responses (keyFromTape l e) b
      (b.stateful + b.stateless + b.hash + 1) {}
      (A r (keyFromTape l e).publicKey.bytes) keyTrace.length := by
    change event ∈ responses (keyFromTape l e) b
      (b.stateful + b.stateless + b.hash + 1) {}
      (A r (keyFromTape l e).publicKey.bytes)
      ((Oracle.generateKey (query .keygen)
        (keyFromTape l e).skSeed (keyFromTape l e).skPrf
        (keyFromTape l e).publicKey.seed l).audit evalHash).2.length at member
    rwa [scheduleClock] at member
  obtain ⟨segment, segmentMem, source, hclk⟩ :=
    responses_signed_segment_clock (keyFromTape l e) b
      (b.stateful + b.stateless + b.hash + 1) {}
      (A r (keyFromTape l e).publicKey.bytes) keyTrace event z scheduleMem signedZ
  obtain ⟨suffix, embedded⟩ := all_game_sign_segments_embedded
    (keyFromTape l e) b evalHash
    (b.stateful + b.stateless + b.hash + 1) {}
    (A r (keyFromTape l e).publicKey.bytes) keyTrace segment segmentMem
  rw [interAudit] at embedded
  have hprefKg : keyTrace <+: segment.1 := by
    clear embedded
    suffices ∀ fuel t prog past seg,
        seg ∈ signSegments (keyFromTape l e) b evalHash fuel t prog past → past <+: seg.1 by
      exact this _ _ _ _ _ segmentMem
    intro fuel
    induction fuel with
    | zero => intro t prog past seg h; cases prog <;> simp [signSegments] at h
    | succ fuel ih =>
        intro t prog past seg h
        cases prog with
        | finish _ => simp [signSegments] at h
        | hash a next =>
            simp only [signSegments] at h
            split at h
            · cases h
            · exact (List.prefix_append past _).trans (ih _ _ _ _ h)
        | sign req next =>
            simp only [signSegments] at h
            by_cases over : t.stateful + (if req.reserve then Wallet.reserve (keyFromTape l e).layout t.wallet else (t.wallet, none)).2.isSome.toNat > b.stateful ∨
                t.stateless + (if req.reserve then Wallet.reserve (keyFromTape l e).layout t.wallet else (t.wallet, none)).2.isNone.toNat > b.stateless
            · simp [over] at h
            · simp only [over, ↓reduceIte, List.mem_cons] at h
              rcases h with rfl | rest
              · exact List.prefix_refl _
              · exact (List.prefix_append past _).trans (ih _ _ _ _ rest)
  refine ⟨keyTrace, segment, suffix ++ finalTrace, genAudit, source, hprefKg, hclk, ?_⟩
  rw [traceEq]
  simpa [List.append_assoc] using congrArg (fun xs => xs ++ finalTrace) embedded

private theorem grind_inputs_contains_le [HashSemantics]
    (role : Phase) (seed : Node) (p : Position) (msg : Digest) :
    ∀ (start fuel : Nat) (c : UInt16) (ds : List Nat),
      (Oracle.grind (fun j => wotsDigits <$> grindHash (query role) seed p msg j) start fuel).read evalHash =
        some (c, ds) →
      start + fuel ≤ 65536 →
      ∀ (j : Nat), start ≤ j → j ≤ c.toNat →
        grindInput seed p msg j.toUInt16 ∈
          inputs evalHash (Oracle.grind (fun j => wotsDigits <$> grindHash (query role) seed p msg j) start fuel)
  | _, 0, _, _, h, _ => by simp [Oracle.grind, Query.read, pure] at h
  | start, fuel + 1, c, ds, h, hle => by
      intro j hge hleC
      simp only [Oracle.grind, inputs_bind] at h ⊢
      have hread : (wotsDigits <$> grindHash (query role) seed p msg start.toUInt16).read evalHash =
          wotsDigits (truncate16 (evalHash (grindInput seed p msg start.toUInt16))) := rfl
      have hinp : inputs evalHash (wotsDigits <$> grindHash (query role) seed p msg start.toUInt16) =
          [grindInput seed p msg start.toUInt16] := rfl
      rw [hinp]
      cases hdig : wotsDigits (truncate16 (evalHash (grindInput seed p msg start.toUInt16))) with
      | some ds' =>
          simp only [Shared.read_bind, hread, hdig, Shared.read_pure, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hst : start.toUInt16.toNat = start := Nat.mod_eq_of_lt (by omega)
          have hjeq : j = start := by omega
          subst hjeq; exact List.mem_cons_self
      | none =>
          simp only [Shared.read_bind, hread, hdig] at h
          by_cases hjeq : j = start
          · subst hjeq; exact List.mem_cons_self
          · apply List.mem_cons_of_mem
            rw [hread, hdig]
            exact grind_inputs_contains_le role seed p msg (start + 1) fuel c ds h (by omega) j (by omega) hleC

private theorem oracle_chains_read_length [HashSemantics]
    (sec : Nat → Query Node) (step : Nat → Nat → Node → Query Node) :
    ∀ (c : Nat) (ds : List Nat),
      ((Oracle.chains sec step c ds).read evalHash).length = ds.length
  | _, [] => rfl
  | c, d :: ds => by
      simp only [Oracle.chains, Shared.read_bind, List.length_cons]
      exact congrArg Nat.succ (oracle_chains_read_length sec step (c + 1) ds)

private theorem oracle_path_read_length [HashSemantics]
    (leaf : Nat → Query Node) (par : Nat → Nat → Node → Node → Query Node) :
    ∀ (h i n : Nat),
      ((Oracle.path leaf par h i n).read evalHash).length = n
  | _, _, 0 => rfl
  | h, i, n + 1 => by
      simp only [Oracle.path, Shared.read_bind]
      exact congrArg Nat.succ (oracle_path_read_length leaf par (h + 1) (i / 2) n)

private theorem xmss_phase_indep [HashSemantics]
    (r₁ r₂ : Phase) (seed : Node) (s : Stateless.Site) (msg : Node) (sig : List Node) :
    inputs evalHash (Oracle.xmss (query r₁) seed s msg sig) =
      inputs evalHash (Oracle.xmss (query r₂) seed s msg sig) ∧
    (Oracle.xmss (query r₁) seed s msg sig).read evalHash =
      (Oracle.xmss (query r₂) seed s msg sig).read evalHash := by
  have hq : ∀ bs, inputs evalHash (query r₁ bs) = inputs evalHash (query r₂ bs) := fun _ => rfl
  have hw : ∀ (c n j : Nat) (v : Node),
      inputs evalHash (WotsC.walk (Oracle.slStep (query r₁) seed s c) j v n) =
      inputs evalHash (WotsC.walk (Oracle.slStep (query r₂) seed s c) j v n) ∧
      (WotsC.walk (Oracle.slStep (query r₁) seed s c) j v n).read evalHash =
      (WotsC.walk (Oracle.slStep (query r₂) seed s c) j v n).read evalHash := by
    intro c n
    induction n with
    | zero => intro j v; simp [WotsC.walk, inputs, Query.audit, pure]
    | succ n ihn =>
        intro j v
        simp only [WotsC.walk, inputs_bind, Oracle.slStep, Oracle.tweak, inputs_map,
          Shared.read_bind, Shared.read_map, Shared.read_query]
        have hrec := ihn (j + 1) (truncate16 (evalHash (paddedSeed seed ++ statelessAddressBytes s.position (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32) ++ v.val)))
        exact ⟨by rw [hq, hrec.1], hrec.2⟩
  have hep : ∀ (c : Nat) (ds : List Nat) (xs : List Node),
      inputs evalHash (WotsC.endpoints (Oracle.slStep (query r₁) seed s) c ds xs) =
      inputs evalHash (WotsC.endpoints (Oracle.slStep (query r₂) seed s) c ds xs) ∧
      (WotsC.endpoints (Oracle.slStep (query r₁) seed s) c ds xs).read evalHash =
      (WotsC.endpoints (Oracle.slStep (query r₂) seed s) c ds xs).read evalHash := by
    intro c ds xs
    induction ds generalizing c xs with
    | nil => cases xs <;> exact ⟨rfl, rfl⟩
    | cons d ds ihd =>
        cases xs with
        | nil => exact ⟨rfl, rfl⟩
        | cons x xs =>
            simp only [WotsC.endpoints, inputs_bind, Shared.read_bind]
            have h1 := hw c (WotsC.remaining d) d x
            have h2 := ihd (c + 1) xs
            exact ⟨by rw [h1.1, h1.2, h2.1, h2.2], by rw [h1.2, h2.2]⟩
  have hcl : ∀ (h i : Nat) (v : Node) (path : List Node),
      inputs evalHash (Oracle.climb (Oracle.slParent (query r₁) seed s.position) h i v path) =
      inputs evalHash (Oracle.climb (Oracle.slParent (query r₂) seed s.position) h i v path) ∧
      (Oracle.climb (Oracle.slParent (query r₁) seed s.position) h i v path).read evalHash =
      (Oracle.climb (Oracle.slParent (query r₂) seed s.position) h i v path).read evalHash := by
    intro h i v path
    induction path generalizing h i v with
    | nil => exact ⟨rfl, rfl⟩
    | cons x xs ihp =>
        simp only [Oracle.climb]
        split
        · simp only [inputs_bind, Oracle.slParent, Oracle.tweak, inputs_map,
            Shared.read_bind, Shared.read_map, Shared.read_query]
          have hrec := ihp (h + 1) (i / 2) (truncate16 (evalHash (paddedSeed seed ++ statelessAddressBytes s.position (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (v.val ++ x.val))))
          exact ⟨by rw [hq, hrec.1], hrec.2⟩
        · simp only [inputs_bind, Oracle.slParent, Oracle.tweak, inputs_map,
            Shared.read_bind, Shared.read_map, Shared.read_query]
          have hrec := ihp (h + 1) (i / 2) (truncate16 (evalHash (paddedSeed seed ++ statelessAddressBytes s.position (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (x.val ++ v.val))))
          exact ⟨by rw [hq, hrec.1], hrec.2⟩
  unfold Oracle.xmss
  simp only [inputs_bind, Shared.read_bind, Oracle.tweak, inputs_map, Shared.read_map, Shared.read_query]
  have he := hep 0 (twDigits msg) (sig.take 35)
  refine ⟨?_, ?_⟩
  · rw [he.1, he.2, hq]
    exact congrArg (_ ++ ·) (congrArg (_ ++ ·) (hcl 0 s.keypair _ (sig.drop 35)).1)
  · rw [he.2]
    exact (hcl 0 s.keypair _ (sig.drop 35)).2

private theorem layers_inputs_subset_signLayers [HashSemantics]
    (r₁ r₂ : Phase) (seed sk : Node) :
    ∀ (sites : List Stateless.Site) (msg : Node),
      let sig := (Oracle.signLayers (query r₂) seed sk msg sites).read evalHash
      inputs evalHash (Oracle.layers (query r₁) seed msg sig sites) ⊆
        inputs evalHash (Oracle.signLayers (query r₂) seed sk msg sites)
  | [], _ => by simp [Oracle.layers, Oracle.signLayers, inputs, Query.audit, pure]
  | s :: ss, msg => by
      dsimp only
      intro a ha
      let vs := (Oracle.chains (Oracle.slSecret (query r₂) seed sk s) (Oracle.slStep (query r₂) seed s) 0 (twDigits msg)).read evalHash
      let auth := (Oracle.path (Oracle.slLeaf (query r₂) seed sk s.position) (Oracle.slParent (query r₂) seed s.position)
        0 s.keypair Params.xmssHeight).read evalHash
      let root := (Oracle.xmss (query r₂) seed s msg (vs ++ auth)).read evalHash
      let rest := (Oracle.signLayers (query r₂) seed sk root ss).read evalHash
      have hsigEq : (Oracle.signLayers (query r₂) seed sk msg (s :: ss)).read evalHash = (vs ++ auth) ++ rest := by
        simp [Oracle.signLayers, Shared.read_bind, Shared.read_map, vs, auth, root, rest, List.append_assoc]
      have hlen : (vs ++ auth).length = 44 := by
        have hv : vs.length = 35 := by
          rw [oracle_chains_read_length, twDigits_length]
        have ha' : auth.length = 9 := oracle_path_read_length _ _ _ _ _
        simp [hv, ha']
      have htake : ((vs ++ auth) ++ rest).take 44 = vs ++ auth := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hdrop : ((vs ++ auth) ++ rest).drop 44 = rest := by
        rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
      rw [hsigEq] at ha
      simp only [Oracle.layers, inputs_bind, htake, hdrop] at ha
      have ⟨hxmssIn, hxmssRead⟩ := xmss_phase_indep r₁ r₂ seed s msg (vs ++ auth)
      rw [hxmssRead] at ha
      simp only [Oracle.signLayers, inputs_bind]
      rcases List.mem_append.mp ha with h1 | h2
      · rw [hxmssIn] at h1
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h1))
      · have hsub := layers_inputs_subset_signLayers r₁ r₂ seed sk ss root h2
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hsub)))

private theorem selection_phase_indep [HashSemantics]
    (r₁ r₂ : Phase) (pk : StatefulPublicKey) (r : Node) (framed : Bytes) :
    inputs evalHash (Oracle.selection (query r₁) pk r framed) =
      inputs evalHash (Oracle.selection (query r₂) pk r framed) ∧
    (Oracle.selection (query r₁) pk r framed).read evalHash =
      (Oracle.selection (query r₂) pk r framed).read evalHash := by
  unfold Oracle.selection
  have hq : ∀ bs, inputs evalHash (query r₁ bs) = inputs evalHash (query r₂ bs) := fun _ => rfl
  simp only [inputs_bind, inputs_map, Shared.read_bind, Shared.read_map, Shared.read_query]
  exact ⟨by rw [hq, hq], trivial⟩

private theorem recoverForest_phase_indep [HashSemantics]
    (r₁ r₂ : Phase) (seed : Node) (sel : Selection) (sig : List Node) :
    inputs evalHash (Oracle.recoverForest (query r₁) seed sel sig) =
      inputs evalHash (Oracle.recoverForest (query r₂) seed sel sig) ∧
    (Oracle.recoverForest (query r₁) seed sel sig).read evalHash =
      (Oracle.recoverForest (query r₂) seed sel sig).read evalHash := by
  have hq : ∀ bs, inputs evalHash (query r₁ bs) = inputs evalHash (query r₂ bs) := fun _ => rfl
  have hcl : ∀ (h i : Nat) (v : Node) (path : List Node),
      inputs evalHash (Oracle.climb (Oracle.forsParent (query r₁) seed sel.bottom) h i v path) =
      inputs evalHash (Oracle.climb (Oracle.forsParent (query r₂) seed sel.bottom) h i v path) ∧
      (Oracle.climb (Oracle.forsParent (query r₁) seed sel.bottom) h i v path).read evalHash =
      (Oracle.climb (Oracle.forsParent (query r₂) seed sel.bottom) h i v path).read evalHash := by
    intro h i v path
    induction path generalizing h i v with
    | nil => exact ⟨rfl, rfl⟩
    | cons x xs ihp =>
        simp only [Oracle.climb]
        split
        · simp only [inputs_bind, Oracle.forsParent, Oracle.forsHash, Oracle.tweak, inputs_map,
            Shared.read_bind, Shared.read_map, Shared.read_query]
          have hrec := ihp (h + 1) (i / 2) (truncate16 (evalHash (paddedSeed seed ++ statelessAddressBytes sel.bottom.position (.forsTree sel.bottom.keypair.toUInt32 (h + 1).toUInt32 (i / 2).toUInt32) ++ (v.val ++ x.val))))
          exact ⟨by rw [hq, hrec.1], hrec.2⟩
        · simp only [inputs_bind, Oracle.forsParent, Oracle.forsHash, Oracle.tweak, inputs_map,
            Shared.read_bind, Shared.read_map, Shared.read_query]
          have hrec := ihp (h + 1) (i / 2) (truncate16 (evalHash (paddedSeed seed ++ statelessAddressBytes sel.bottom.position (.forsTree sel.bottom.keypair.toUInt32 (h + 1).toUInt32 (i / 2).toUInt32) ++ (x.val ++ v.val))))
          exact ⟨by rw [hq, hrec.1], hrec.2⟩
  have hfor : ∀ (is : List Nat) (vs : List Node),
      inputs evalHash (Oracle.forest (query r₁) seed sel.bottom is vs) =
      inputs evalHash (Oracle.forest (query r₂) seed sel.bottom is vs) ∧
      (Oracle.forest (query r₁) seed sel.bottom is vs).read evalHash =
      (Oracle.forest (query r₂) seed sel.bottom is vs).read evalHash := by
    intro is vs
    induction is generalizing vs with
    | nil => cases vs <;> exact ⟨rfl, rfl⟩
    | cons i is ihf =>
        cases vs with
        | nil => exact ⟨rfl, rfl⟩
        | cons v vs =>
            simp only [Oracle.forest, inputs_bind, Oracle.forsHash, Oracle.tweak, inputs_map,
              Shared.read_bind, Shared.read_map, Shared.read_query]
            have hc := hcl 0 i (truncate16 (evalHash (paddedSeed seed ++ statelessAddressBytes sel.bottom.position (.forsTree sel.bottom.keypair.toUInt32 (0 : Nat).toUInt32 i.toUInt32) ++ v.val))) (vs.take Params.forsHeight)
            have hf := ihf (vs.drop Params.forsHeight)
            exact ⟨by rw [hq, hc.1, hc.2, hf.1, hf.2], by rw [hc.2, hf.2]⟩
  unfold Oracle.recoverForest
  simp only [inputs_bind, Oracle.tweak, inputs_map, Shared.read_bind, Shared.read_map, Shared.read_query]
  have hf := hfor sel.indices sig
  exact ⟨by rw [hf.1, hf.2, hq], by rw [hf.2]⟩

attribute [local irreducible] Stateless.sign

theorem read_slSign_bytes [HashSemantics]
    (k : StatefulSecretKey) (z : Triple) (framed : Bytes) (rand : Option Node)
    (hbm : boundMessage z.context k.publicKey.sfRoot z.message = .ok framed) :
    (Oracle.slSign (query .signing) k framed rand).read evalHash =
      (Stateless.sign k framed rand).bytes := by
  have hsign := Shared.read_sign (H := evalHash) .signing z.message z.context k none rand
  rw [Oracle.sign_sha256] at hsign
  have hshort : ¬ 255 < z.context.length := by
    unfold boundMessage at hbm; split at hbm <;> simp_all
  simp only [Oracle.sign, Shrincs.sign, parse_secretKey, hshort, ↓reduceIte,
    Option.bind_none, Option.filter, hbm] at hsign
  rw [Shared.read_bind, Shared.read_pure] at hsign
  change Except.ok _ = (boundMessage z.context k.publicKey.sfRoot z.message).bind
    (fun f' => Except.ok (Stateless.sign k f' rand).bytes) at hsign
  rw [hbm] at hsign
  exact Except.ok.inj hsign

theorem sig_eq_of_bytes_eq {r₀ : Node} {fs₀ ht₀ : List Node}
    (hfsLen : fs₀.length = 140) (hhtLen : ht₀.length = 220)
    (s : Stateless.Signature)
    (hb : 255 :: (r₀.val ++ (fs₀.flatMap Subtype.val ++ ht₀.flatMap Subtype.val)) = s.bytes) :
    r₀ = s.r ∧ fs₀ = s.fors.val ∧ ht₀ = s.ht.val := by
  let sig₀ : Stateless.Signature := ⟨r₀, ⟨fs₀, hfsLen⟩, ⟨ht₀, hhtLen⟩⟩
  have hbytes : sig₀.bytes = s.bytes := hb
  have hd1 := decode_encode (.stateless sig₀) trivial
  have hd2 := decode_encode (.stateless s) trivial
  change decodeSignature sig₀.bytes = some (.stateless sig₀) at hd1
  change decodeSignature s.bytes = some (.stateless s) at hd2
  rw [hbytes, hd2] at hd1
  have heq : sig₀ = s := Signature.stateless.inj (Option.some.inj hd1.symm)
  exact ⟨congrArg Stateless.Signature.r heq,
    congrArg (fun x => x.fors.val) heq,
    congrArg (fun x => x.ht.val) heq⟩

/-- Every public inspection query of an honestly issued stateless signature is
    already queried privately by `Oracle.slSign`. -/
theorem slSign_contains_inspect [HashSemantics]
    (k : StatefulSecretKey) (z : Triple) (framed : Bytes) (rand : Option Node)
    (hbm : boundMessage z.context k.publicKey.sfRoot z.message = .ok framed)
    (hwire : z.signature = (Stateless.sign k framed rand).bytes) :
    inputs evalHash (inspect k.publicKey z) ⊆
      inputs evalHash (Oracle.slSign (query .signing) k framed rand) := by
  have hbody : ∃ body, z.signature = 255 :: body ∧ parseStatelessBody body = some (Stateless.sign k framed rand) := by
    refine ⟨(Stateless.sign k framed rand).r.val ++
      ((Stateless.sign k framed rand).fors.val.flatMap Subtype.val ++
        (Stateless.sign k framed rand).ht.val.flatMap Subtype.val),
      by rw [hwire]; rfl, ?_⟩
    exact parse_stateless_written (Stateless.sign k framed rand)
  obtain ⟨body, h255, hparsed⟩ := hbody
  rw [stateless_inspect_inputs_eq_verify k.publicKey z body (Stateless.sign k framed rand) framed h255 hparsed hbm]
  intro a ha
  simp only [Oracle.verify, h255, hparsed, hbm, parse_publicKey, inputs_bind] at ha
  have hslRead := read_slSign_bytes k z framed rand hbm
  unfold Oracle.slSign
  simp only [inputs_bind]
  let r₀ := (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 0)
    ((rand.getD k.publicKey.seed).val ++ framed)).read evalHash
  let sel₀ := (Oracle.selection (query .signing) k.publicKey r₀ framed).read evalHash
  let fs₀ := ((sel₀.indices.mapM (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed sel₀.bottom)).read evalHash).flatten
  let root₀ := (Oracle.recoverForest (query .signing) k.publicKey.seed sel₀ fs₀).read evalHash
  let ht₀ := (Oracle.signLayers (query .signing) k.publicKey.seed k.skSeed root₀ sel₀.sites).read evalHash
  have hslBytes : (Oracle.slSign (query .signing) k framed rand).read evalHash =
      255 :: (r₀.val ++ (fs₀.flatMap Subtype.val ++ ht₀.flatMap Subtype.val)) := by
    simp only [Oracle.slSign, Shared.read_bind, Shared.read_pure, r₀, sel₀, fs₀, root₀, ht₀]
  have hfsLen : fs₀.length = 140 := by
    have hselInd : sel₀.indices.length = 10 := by
      simp only [sel₀, Oracle.selection, Shared.read_bind, Shared.read_map, Shared.read_query, selectDigest]
      simp
    have hopenLen : ∀ i, ((Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed sel₀.bottom i).read evalHash).length = 14 := by
      intro i
      simp only [Oracle.forsOpen, Shared.read_bind, Shared.read_pure, List.length_cons]
      rw [oracle_path_read_length]; decide
    have hmapLen : ∀ (is : List Nat),
        ((is.mapM (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed sel₀.bottom)).read evalHash).flatten.length = is.length * 14 := by
      intro is
      induction is with
      | nil => rfl
      | cons i is ih =>
          simp only [List.mapM_cons, Shared.read_bind, Shared.read_pure, List.flatten_cons,
            List.length_append, hopenLen i, ih, List.length_cons, Nat.succ_mul]
          omega
    rw [hmapLen, hselInd]
  have hhtLen : ht₀.length = 220 := by
    have hselSites : sel₀.sites.length = 5 := by
      simp [Stateless.Selection.sites, Params.layers]
    have hslLen : ∀ (ss : List Site) (m : Node),
        ((Oracle.signLayers (query .signing) k.publicKey.seed k.skSeed m ss).read evalHash).length = ss.length * 44 := by
      intro ss
      induction ss with
      | nil => intro m; rfl
      | cons s ss ih =>
          intro m
          simp only [Oracle.signLayers, Shared.read_bind, Shared.read_pure, List.length_append,
            oracle_chains_read_length, twDigits_length, oracle_path_read_length, ih,
            List.length_cons, Nat.succ_mul, Params.xmssHeight]
          omega
    rw [hslLen, hselSites]
  obtain ⟨hr, hforsEq, hhtEq⟩ := sig_eq_of_bytes_eq hfsLen hhtLen (Stateless.sign k framed rand)
    (hslBytes.symm.trans hslRead)
  have ⟨hselIn, hselRd⟩ := selection_phase_indep .verification .signing k.publicKey r₀ framed
  have ⟨hrecIn, hrecRd⟩ := recoverForest_phase_indep .verification .signing k.publicKey.seed sel₀ fs₀
  rw [← hr, ← hforsEq, ← hhtEq] at ha
  rw [hselRd] at ha
  change a ∈ inputs evalHash (Oracle.selection (query .verification) k.publicKey r₀ framed) ++
      (inputs evalHash (Oracle.recoverForest (query .verification) k.publicKey.seed sel₀ fs₀) ++
        (inputs evalHash (Oracle.layers (query .verification) k.publicKey.seed
          ((Oracle.recoverForest (query .verification) k.publicKey.seed sel₀ fs₀).read evalHash) ht₀ sel₀.sites) ++
          inputs evalHash (pure _))) at ha
  rw [hrecRd] at ha
  rcases List.mem_append.mp ha with h1 | h2
  · rw [hselIn] at h1
    exact List.mem_append_right _ (List.mem_append_left _ h1)
  · rcases List.mem_append.mp h2 with h3 | h4
    · rw [hrecIn] at h3
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h3)))
    · rcases List.mem_append.mp h4 with h5 | h6
      · have hsub := layers_inputs_subset_signLayers .verification .signing k.publicKey.seed k.skSeed sel₀.sites root₀ h5
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hsub))))
      · simp [inputs, Query.audit, pure] at h6

private theorem walk_split_inputs [HashSemantics]
    (step : Nat → Node → Query Node) :
    ∀ (d m j : Nat) (v : Node),
      inputs evalHash (WotsC.walk step j v (d + m)) =
        inputs evalHash (WotsC.walk step j v d) ++
          inputs evalHash (WotsC.walk step (j + d) ((WotsC.walk step j v d).read evalHash) m) ∧
      (WotsC.walk step j v (d + m)).read evalHash =
        (WotsC.walk step (j + d) ((WotsC.walk step j v d).read evalHash) m).read evalHash
  | 0, m, j, v => by simp [WotsC.walk, Shared.read_pure]
  | d + 1, m, j, v => by
      have hsucc : d + 1 + m = (d + m) + 1 := by omega
      rw [hsucc]
      simp only [WotsC.walk, inputs_bind, Shared.read_bind]
      have ih := walk_split_inputs step d m (j + 1) ((step j v).read evalHash)
      have hj : j + 1 + d = j + (d + 1) := by omega
      rw [hj] at ih
      exact ⟨by rw [ih.1, List.append_assoc], ih.2⟩

private theorem sfStep_phase_indep [HashSemantics]
    (r₁ r₂ : Phase) (seed : Node) (p : Position) (c : Nat) :
    ∀ (n j : Nat) (v : Node),
      inputs evalHash (WotsC.walk (Oracle.sfStep (query r₁) seed p c) j v n) =
        inputs evalHash (WotsC.walk (Oracle.sfStep (query r₂) seed p c) j v n) ∧
      (WotsC.walk (Oracle.sfStep (query r₁) seed p c) j v n).read evalHash =
        (WotsC.walk (Oracle.sfStep (query r₂) seed p c) j v n).read evalHash
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, j, v => by
      simp only [WotsC.walk, inputs_bind, Shared.read_bind]
      have h1 : inputs evalHash (Oracle.sfStep (query r₁) seed p c j v) =
          inputs evalHash (Oracle.sfStep (query r₂) seed p c j v) ∧
        (Oracle.sfStep (query r₁) seed p c j v).read evalHash =
          (Oracle.sfStep (query r₂) seed p c j v).read evalHash := ⟨rfl, rfl⟩
      have ih := sfStep_phase_indep r₁ r₂ seed p c n (j + 1)
        ((Oracle.sfStep (query r₂) seed p c j v).read evalHash)
      exact ⟨by rw [h1.1, h1.2, ih.1], by rw [h1.2, ih.2]⟩

private theorem fxValue_phase_indep [HashSemantics]
    (r₁ r₂ : Phase) (k : StatefulSecretKey) :
    ∀ (n : Nat) (p : Location),
      inputs evalHash (Oracle.fxValue (query r₁) k p n) =
        inputs evalHash (Oracle.fxValue (query r₂) k p n) ∧
      (Oracle.fxValue (query r₁) k p n).read evalHash =
        (Oracle.fxValue (query r₂) k p n).read evalHash
  | 0, p => by
      simp only [Oracle.fxValue, Oracle.sfLeaf, inputs_bind, Shared.read_bind]
      have hsec : ∀ c, inputs evalHash (Oracle.sfSecret (query r₁) k p.position c) =
          inputs evalHash (Oracle.sfSecret (query r₂) k p.position c) ∧
          (Oracle.sfSecret (query r₁) k p.position c).read evalHash =
          (Oracle.sfSecret (query r₂) k p.position c).read evalHash := fun _ => ⟨rfl, rfl⟩
      have hmap : ∀ (cs : List Nat),
          inputs evalHash (cs.mapM fun c => Oracle.sfSecret (query r₁) k p.position c >>= fun s =>
            WotsC.walk (Oracle.sfStep (query r₁) k.publicKey.seed p.position c) 0 s 15) =
          inputs evalHash (cs.mapM fun c => Oracle.sfSecret (query r₂) k p.position c >>= fun s =>
            WotsC.walk (Oracle.sfStep (query r₂) k.publicKey.seed p.position c) 0 s 15) ∧
          (cs.mapM fun c => Oracle.sfSecret (query r₁) k p.position c >>= fun s =>
            WotsC.walk (Oracle.sfStep (query r₁) k.publicKey.seed p.position c) 0 s 15).read evalHash =
          (cs.mapM fun c => Oracle.sfSecret (query r₂) k p.position c >>= fun s =>
            WotsC.walk (Oracle.sfStep (query r₂) k.publicKey.seed p.position c) 0 s 15).read evalHash := by
        intro cs
        induction cs with
        | nil => exact ⟨rfl, rfl⟩
        | cons c cs ih =>
            simp only [List.mapM_cons, inputs_bind, Shared.read_bind]
            have hs := hsec c
            have hw := sfStep_phase_indep r₁ r₂ k.publicKey.seed p.position c 15 0
              ((Oracle.sfSecret (query r₂) k p.position c).read evalHash)
            rw [hs.1, hs.2, hw.1, hw.2, ih.1, ih.2]
            exact ⟨rfl, rfl⟩
      have hm := hmap (List.range 32)
      rw [hm.1, hm.2]
      exact ⟨rfl, rfl⟩
  | n + 1, p => by
      simp only [Oracle.fxValue]
      split
      · exact fxValue_phase_indep r₁ r₂ k 0 p
      · have ih0 := fxValue_phase_indep r₁ r₂ k n (Fxmss.child p 0)
        have ih1 := fxValue_phase_indep r₁ r₂ k n (Fxmss.child p 1)
        simp only [inputs_bind, Shared.read_bind, ih0.1, ih0.2, ih1.1, ih1.2]
        exact ⟨rfl, rfl⟩

private theorem sfLeaf_contains_endpoints [HashSemantics]
    (k : StatefulSecretKey) (loc : Location) (ds : List Nat)
    (hlen : ds.length = 32) (hle : ∀ d ∈ ds, d ≤ 15) :
    let vs := (Oracle.chains (Oracle.sfSecret (query .signing) k loc.position)
      (Oracle.sfStep (query .signing) k.publicKey.seed loc.position) 0 ds).read evalHash
    let tipsQ := WotsC.endpoints (Oracle.sfStep (query .verification) k.publicKey.seed loc.position) 0 ds vs
    inputs evalHash tipsQ ⊆ inputs evalHash (Oracle.sfLeaf (query .keygen) k loc) ∧
    (paddedSeed k.publicKey.seed ++ addressBytes loc.position .wotsPk ++
      (tipsQ.read evalHash).flatMap Subtype.val) ∈ inputs evalHash (Oracle.sfLeaf (query .keygen) k loc) ∧
    truncate16 (evalHash (paddedSeed k.publicKey.seed ++ addressBytes loc.position .wotsPk ++
      (tipsQ.read evalHash).flatMap Subtype.val)) =
      (Oracle.sfLeaf (query .keygen) k loc).read evalHash := by
  dsimp only
  have hgen : ∀ (c : Nat) (ds' : List Nat),
      (∀ d ∈ ds', d ≤ 15) →
      let vs' := (Oracle.chains (Oracle.sfSecret (query .signing) k loc.position)
        (Oracle.sfStep (query .signing) k.publicKey.seed loc.position) c ds').read evalHash
      let epsQ := WotsC.endpoints (Oracle.sfStep (query .verification) k.publicKey.seed loc.position) c ds' vs'
      let fullQ := (List.range' c ds'.length).mapM fun i =>
        Oracle.sfSecret (query .keygen) k loc.position i >>= fun s =>
          WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed loc.position i) 0 s 15
      inputs evalHash epsQ ⊆ inputs evalHash fullQ ∧
      epsQ.read evalHash = fullQ.read evalHash := by
    intro c ds'
    induction ds' generalizing c with
    | nil =>
        intro _
        simp [Oracle.chains, WotsC.endpoints, List.range', inputs, Query.audit, pure, Shared.read_pure]
    | cons d ds' ih =>
        intro hle'
        have hd : d ≤ 15 := hle' d List.mem_cons_self
        have hrem : d + WotsC.remaining d = 15 := by unfold WotsC.remaining; omega
        have hsec : (Oracle.sfSecret (query .signing) k loc.position c).read evalHash =
            (Oracle.sfSecret (query .keygen) k loc.position c).read evalHash := rfl
        have hrec := ih (c + 1) (fun x hx => hle' x (List.mem_cons_of_mem _ hx))
        dsimp only at hrec ⊢
        simp only [Oracle.chains, Shared.read_bind, Shared.read_pure, WotsC.endpoints,
          List.length_cons, List.range'_succ, List.mapM_cons, inputs_bind]
        have hsp := walk_split_inputs (Oracle.sfStep (query .keygen) k.publicKey.seed loc.position c)
          d (WotsC.remaining d) 0 ((Oracle.sfSecret (query .keygen) k loc.position c).read evalHash)
        rw [hrem, Nat.zero_add] at hsp
        have hph1 := sfStep_phase_indep .signing .keygen k.publicKey.seed loc.position c d 0
          ((Oracle.sfSecret (query .keygen) k loc.position c).read evalHash)
        have hph2 := sfStep_phase_indep .verification .keygen k.publicKey.seed loc.position c
          (WotsC.remaining d) d ((WotsC.walk (Oracle.sfStep (query .keygen) k.publicKey.seed loc.position c) 0
            ((Oracle.sfSecret (query .keygen) k loc.position c).read evalHash) d).read evalHash)
        rw [hsec, hph1.2]
        constructor
        · intro a ha
          rcases List.mem_append.mp ha with h1 | h2
          · rw [hph2.1] at h1
            exact List.mem_append_left _ (List.mem_append_right _ (by rw [hsp.1]; exact List.mem_append_right _ h1))
          · rcases List.mem_append.mp h2 with h3 | h4
            · exact List.mem_append_right _ (List.mem_append_left _ (hrec.1 h3))
            · simp [inputs, Query.audit, pure] at h4
        · rw [hph2.2, ← hsp.2, hrec.2]
  have h0 := hgen 0 ds hle
  rw [hlen] at h0
  have hr : List.range' 0 32 = List.range 32 := by decide
  rw [hr] at h0
  unfold Oracle.sfLeaf
  simp only [inputs_bind, inputs_map, Shared.read_bind, Shared.read_map, Shared.read_query]
  refine ⟨fun a ha => List.mem_append_left _ (h0.1 ha), ?_, ?_⟩
  · rw [h0.2]
    exact List.mem_append_right _ (by simp [inputs, Query.audit, query])
  · rw [h0.2]

private theorem fxOpening_rootFromPath_subset_fxValue [HashSemantics]
    (k : StatefulSecretKey) (target : Location) (ht : target.depth ≤ 63) :
    ∀ (n : Nat) (p : Location) (auth : List Node),
      (Oracle.fxOpening (query .signing) k target p n).read evalHash = some auth →
      p.depth ≤ target.depth →
      p.index < 2 ^ p.depth →
      inputs evalHash (Oracle.sfLeaf (query .keygen) k target) ⊆
        inputs evalHash (Oracle.fxValue (query .keygen) k p n) ∧
      inputs evalHash (rootFromPath (query .verification) k.publicKey.seed target.position
        ((Oracle.sfLeaf (query .keygen) k target).read evalHash) auth) ⊆
        inputs evalHash (Oracle.fxValue (query .keygen) k p n) ∧
      (rootFromPath (query .verification) k.publicKey.seed target.position
        ((Oracle.sfLeaf (query .keygen) k target).read evalHash) auth).read evalHash =
        (Oracle.fxValue (query .keygen) k p n).read evalHash ∧
      (auth.length = target.depth - p.depth) ∧
      (p.index = target.index / 2 ^ (target.depth - p.depth))
  | 0, p, auth, hop, _, _ => by
      simp only [Oracle.fxOpening, Shared.read_pure] at hop
      split at hop
      · rename_i heq; subst heq
        cases Option.some.inj hop
        refine ⟨fun _ h => h, fun _ h => by simp [rootFromPath, inputs, Query.audit, pure] at h,
          by simp [rootFromPath, Oracle.fxValue, Shared.read_pure], by simp, by simp⟩
      · cases hop
  | n + 1, p, auth, hop, hle, hp => by
      simp only [Oracle.fxOpening] at hop
      split at hop
      · rename_i hux
        simp only [Shared.read_pure] at hop
        split at hop
        · rename_i heq; subst heq
          cases Option.some.inj hop
          simp only [Oracle.fxValue, hux, ↓reduceIte]
          refine ⟨fun _ h => h, fun _ h => by simp [rootFromPath, inputs, Query.audit, pure] at h,
            by simp [rootFromPath, Shared.read_pure], by simp, by simp⟩
        · cases hop
      · rename_i hnotUx
        simp only [Shared.read_bind] at hop
        let bit := target.index.testBit (target.depth - (p.depth + 1))
        cases htail : (Oracle.fxOpening (query .signing) k target (Fxmss.child p bit.toNat) n).read evalHash with
        | none => simp [bit, htail, Shared.read_pure] at hop
        | some tail =>
            simp only [bit, htail, Shared.read_bind, Shared.read_pure, Option.some.injEq] at hop
            subst auth
            have hlt : p.depth < target.depth := by
              have hmono : ∀ m q ts, (Oracle.fxOpening (query .signing) k target q m).read evalHash = some ts → q.depth ≤ target.depth := by
                intro m
                induction m with
                | zero =>
                    intro q ts h
                    simp only [Oracle.fxOpening, Shared.read_pure] at h
                    split at h
                    · rename_i heq; subst heq; exact Nat.le_refl _
                    · cases h
                | succ m ihm =>
                    intro q ts h
                    simp only [Oracle.fxOpening] at h
                    split at h
                    · simp only [Shared.read_pure] at h
                      split at h
                      · rename_i heq; subst heq; exact Nat.le_refl _
                      · cases h
                    · simp only [Shared.read_bind] at h
                      cases hsub : (Oracle.fxOpening (query .signing) k target
                          (Fxmss.child q (target.index.testBit (target.depth - (q.depth + 1))).toNat) m).read evalHash with
                      | none => simp [hsub, Shared.read_pure] at h
                      | some _ =>
                          have h1 := ihm _ _ hsub
                          simp [Fxmss.child] at h1; omega
              have h1 := hmono n _ tail htail
              simp [Fxmss.child] at h1; omega
            have hchildLt : (Fxmss.child p bit.toNat).index < 2 ^ (Fxmss.child p bit.toNat).depth := by
              simp only [Fxmss.child, Nat.pow_succ]
              have : bit.toNat < 2 := by cases bit <;> simp
              omega
            have hih := fxOpening_rootFromPath_subset_fxValue k target ht n (Fxmss.child p bit.toNat) tail htail
              (by simp [Fxmss.child]; omega) hchildLt
            obtain ⟨hleafSub, hpathSub, hpathRd, hlenTail, hidxChild⟩ := hih
            have hfxVal : (Oracle.fxValue (query .signing) k (Fxmss.child p (!bit).toNat) n).read evalHash =
                (Oracle.fxValue (query .keygen) k (Fxmss.child p (!bit).toNat) n).read evalHash :=
              (fxValue_phase_indep .signing .keygen k n (Fxmss.child p (!bit).toNat)).2
            have hrepeatStep : ∀ {α : Type} (f : α → α) (m : Nat) (x : α),
                Nat.repeat f (m + 1) x = Nat.repeat f m (f x) := by
              intro α f m
              induction m with
              | zero => intro x; rfl
              | succ m ihm => intro x; rw [Nat.repeat, ihm]; rfl
            have hrootAppend : ∀ (pos : Position) (v : Node) (xs : List Node) (sib : Node),
                inputs evalHash (rootFromPath (query .verification) k.publicKey.seed pos v (xs ++ [sib])) =
                  inputs evalHash (rootFromPath (query .verification) k.publicKey.seed pos v xs) ++
                    inputs evalHash (rootFromPath (query .verification) k.publicKey.seed
                      (Nat.repeat (fun pos : Position => ⟨pos.height + 1, pos.index >>> 1⟩) xs.length pos)
                      ((rootFromPath (query .verification) k.publicKey.seed pos v xs).read evalHash) [sib]) ∧
                (rootFromPath (query .verification) k.publicKey.seed pos v (xs ++ [sib])).read evalHash =
                  (rootFromPath (query .verification) k.publicKey.seed
                    (Nat.repeat (fun pos : Position => ⟨pos.height + 1, pos.index >>> 1⟩) xs.length pos)
                    ((rootFromPath (query .verification) k.publicKey.seed pos v xs).read evalHash) [sib]).read evalHash := by
              intro pos v xs sib
              induction xs generalizing pos v with
              | nil => exact ⟨rfl, rfl⟩
              | cons x xs ihx =>
                  have hstep : ∀ (u : List Node),
                      rootFromPath (query .verification) k.publicKey.seed pos v (x :: u) =
                        (let parent : Position := ⟨pos.height + 1, pos.index >>> 1⟩
                         if (pos.index &&& 1 == 0) = true then
                           parentHash (query .verification) k.publicKey.seed parent v x >>= fun value =>
                             rootFromPath (query .verification) k.publicKey.seed parent value u
                         else
                           parentHash (query .verification) k.publicKey.seed parent x v >>= fun value =>
                             rootFromPath (query .verification) k.publicKey.seed parent value u) :=
                    fun _ => rfl
                  rw [List.cons_append, hstep (xs ++ [sib]), hstep xs]
                  simp only [List.length_cons, hrepeatStep]
                  by_cases hside : (pos.index &&& 1 == 0) = true
                  · simp only [hside, ↓reduceIte, inputs_bind, Shared.read_bind]
                    have h1 := ihx ⟨pos.height + 1, pos.index >>> 1⟩ ((parentHash (query .verification) k.publicKey.seed ⟨pos.height + 1, pos.index >>> 1⟩ v x).read evalHash)
                    exact ⟨by simp only [h1.1, List.append_assoc], h1.2⟩
                  · simp only [hside, Bool.false_eq_true, ↓reduceIte, inputs_bind, Shared.read_bind]
                    have h1 := ihx ⟨pos.height + 1, pos.index >>> 1⟩ ((parentHash (query .verification) k.publicKey.seed ⟨pos.height + 1, pos.index >>> 1⟩ x v).read evalHash)
                    exact ⟨by simp only [h1.1, List.append_assoc], h1.2⟩
            have ⟨hraIn, hraRd⟩ := hrootAppend target.position ((Oracle.sfLeaf (query .keygen) k target).read evalHash) tail
              ((Oracle.fxValue (query .signing) k (Fxmss.child p (!bit).toNat) n).read evalHash)
            have htargetLt : target.index < 2 ^ 64 := by
              have hdiv : target.index / 2 ^ (target.depth - (p.depth + 1)) < 2 ^ (p.depth + 1) := by
                have hc : (Fxmss.child p bit.toNat).depth = p.depth + 1 := rfl
                rw [hc] at hidxChild hchildLt
                rw [← hidxChild]; exact hchildLt
              have hpow : 2 ^ (p.depth + 1) * 2 ^ (target.depth - (p.depth + 1)) = 2 ^ target.depth := by
                rw [← Nat.pow_add]; congr 1; omega
              have hle2 : 2 ^ target.depth ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) ht
              have hmul := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mp hdiv
              omega
            have hrepPos : ∀ (d : Nat) (h : UInt8) (idx : Nat), idx < 2 ^ 64 →
                Nat.repeat (fun pos : Position => ⟨pos.height + 1, pos.index >>> 1⟩) d ⟨h, idx.toUInt64⟩ =
                  ⟨h + d.toUInt8, (idx / 2 ^ d).toUInt64⟩ := by
              intro d
              induction d with
              | zero => intro h idx _; simp [Nat.repeat]
              | succ d ihd =>
                  intro h idx hidx
                  rw [hrepeatStep]
                  have hshift : idx.toUInt64 >>> 1 = (idx / 2).toUInt64 := by
                    refine UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ?_)
                    simp [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hidx, Nat.mod_eq_of_lt (by omega : idx / 2 < 2 ^ 64),
                      Nat.shiftRight_eq_div_pow]
                  rw [hshift, ihd (h + 1) (idx / 2) (by omega)]
                  congr 1
                  · refine UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ?_)
                    simp [UInt8.toNat_add, Nat.toUInt8]; omega
                  · rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
            have hposEq : Nat.repeat (fun pos : Position => ⟨pos.height + 1, pos.index >>> 1⟩) tail.length target.position =
                (Fxmss.child p bit.toNat).position := by
              change Nat.repeat (fun pos : Position => ⟨pos.height + 1, pos.index >>> 1⟩) tail.length
                ⟨(255 - target.depth).toUInt8, target.index.toUInt64⟩ = _
              rw [hrepPos tail.length (255 - target.depth).toUInt8 target.index htargetLt, hlenTail]
              simp only [Fxmss.child, Location.position]
              congr 1
              · refine UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ?_)
                have hd1 : (255 - target.depth) < 256 := by omega
                have hd2 : (target.depth - (p.depth + 1)) < 256 := by omega
                have hd3 : (255 - (p.depth + 1)) < 256 := by omega
                simp [UInt8.toNat_add, Nat.toUInt8, Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2, Nat.mod_eq_of_lt hd3]
                omega
              · simp only [Fxmss.child] at hidxChild
                rw [← hidxChild]
            have hparPos : (⟨(Fxmss.child p bit.toNat).position.height + 1,
                (Fxmss.child p bit.toNat).position.index >>> 1⟩ : Position) = p.position := by
              simp only [Fxmss.child, Location.position]
              congr 1
              · refine UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ?_)
                have hd1 : (255 - (p.depth + 1)) < 256 := by omega
                have hd2 : (255 - p.depth) < 256 := by omega
                simp [UInt8.toNat_add, Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2]
                omega
              · refine UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ?_)
                have hbitLt : bit.toNat < 2 := by cases bit <;> simp
                have h1 : p.index * 2 + bit.toNat < 2 ^ 64 := by
                  have : 2 ^ (p.depth + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
                  omega
                have h2 : p.index < 2 ^ 64 := by omega
                simp [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.shiftRight_eq_div_pow]
                omega
            have hlsb : ((Fxmss.child p bit.toNat).position.index &&& 1 == 0) = !bit := by
              simp only [Fxmss.child, Location.position]
              have hbitLt : bit.toNat < 2 := by cases bit <;> simp
              have h1 : p.index * 2 + bit.toNat < 2 ^ 64 := by
                have : 2 ^ (p.depth + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
                omega
              have htoNat : ((p.index * 2 + bit.toNat).toUInt64 &&& 1).toNat = bit.toNat := by
                simp [UInt64.toNat_and, Nat.mod_eq_of_lt h1]
                omega
              have heq1 : (p.index * 2 + bit.toNat).toUInt64 &&& 1 = bit.toNat.toUInt64 :=
                UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
                  change ((p.index * 2 + bit.toNat).toUInt64 &&& 1).toNat = bit.toNat.toUInt64.toNat
                  exact htoNat.trans (Nat.mod_eq_of_lt (by omega : bit.toNat < 2 ^ 64)).symm))
              rw [heq1]
              cases bit <;> decide
            have hfxUnfold : Oracle.fxValue (query .keygen) k p (n + 1) =
                (do
                  let l ← Oracle.fxValue (query .keygen) k (Fxmss.child p 0) n
                  let r ← Oracle.fxValue (query .keygen) k (Fxmss.child p 1) n
                  parentHash (query .keygen) k.publicKey.seed p.position l r) := by
              simp [Oracle.fxValue, hnotUx]
            have hfxIn : inputs evalHash (Oracle.fxValue (query .keygen) k p (n + 1)) =
                inputs evalHash (Oracle.fxValue (query .keygen) k (Fxmss.child p 0) n) ++
                  (inputs evalHash (Oracle.fxValue (query .keygen) k (Fxmss.child p 1) n) ++
                    inputs evalHash (parentHash (query .keygen) k.publicKey.seed p.position
                      ((Oracle.fxValue (query .keygen) k (Fxmss.child p 0) n).read evalHash)
                      ((Oracle.fxValue (query .keygen) k (Fxmss.child p 1) n).read evalHash))) := by
              rw [hfxUnfold]; simp only [inputs_bind]
            have hfxRd : (Oracle.fxValue (query .keygen) k p (n + 1)).read evalHash =
                (parentHash (query .keygen) k.publicKey.seed p.position
                  ((Oracle.fxValue (query .keygen) k (Fxmss.child p 0) n).read evalHash)
                  ((Oracle.fxValue (query .keygen) k (Fxmss.child p 1) n).read evalHash)).read evalHash := by
              rw [hfxUnfold]; simp only [Shared.read_bind]
            have hparEq : ∀ (l r : Node),
                inputs evalHash (parentHash (query .verification) k.publicKey.seed p.position l r) =
                  inputs evalHash (parentHash (query .keygen) k.publicKey.seed p.position l r) ∧
                (parentHash (query .verification) k.publicKey.seed p.position l r).read evalHash =
                  (parentHash (query .keygen) k.publicKey.seed p.position l r).read evalHash := by
              intro l r; unfold parentHash; exact ⟨rfl, rfl⟩
            rw [hposEq] at hraIn hraRd
            have hstep1 : inputs evalHash (rootFromPath (query .verification) k.publicKey.seed
                  (Fxmss.child p bit.toNat).position
                  ((rootFromPath (query .verification) k.publicKey.seed target.position
                    ((Oracle.sfLeaf (query .keygen) k target).read evalHash) tail).read evalHash)
                  [(Oracle.fxValue (query .signing) k (Fxmss.child p (!bit).toNat) n).read evalHash]) ⊆
                  inputs evalHash (Oracle.fxValue (query .keygen) k p (n + 1)) ∧
                (rootFromPath (query .verification) k.publicKey.seed
                  (Fxmss.child p bit.toNat).position
                  ((rootFromPath (query .verification) k.publicKey.seed target.position
                    ((Oracle.sfLeaf (query .keygen) k target).read evalHash) tail).read evalHash)
                  [(Oracle.fxValue (query .signing) k (Fxmss.child p (!bit).toNat) n).read evalHash]).read evalHash =
                  (Oracle.fxValue (query .keygen) k p (n + 1)).read evalHash := by
              simp only [rootFromPath, hparPos, hlsb, hpathRd, hfxVal]
              cases hbit : bit
              · simp only [Bool.not_false, ↓reduceIte, Bool.toNat_false, Bool.toNat_true,
                  Shared.read_bind, Shared.read_pure]
                have hp := hparEq
                  ((Oracle.fxValue (query .keygen) k (Fxmss.child p 0) n).read evalHash)
                  ((Oracle.fxValue (query .keygen) k (Fxmss.child p 1) n).read evalHash)
                refine ⟨fun a ha => ?_, ?_⟩
                · have ha' : a ∈ inputs evalHash (parentHash (query .verification) k.publicKey.seed p.position
                      ((Oracle.fxValue (query .keygen) k (Fxmss.child p 0) n).read evalHash)
                      ((Oracle.fxValue (query .keygen) k (Fxmss.child p 1) n).read evalHash)) := by
                    change a ∈ inputs evalHash (parentHash (query .verification) k.publicKey.seed p.position
                      ((Oracle.fxValue (query .keygen) k (Fxmss.child p 0) n).read evalHash)
                      ((Oracle.fxValue (query .keygen) k (Fxmss.child p 1) n).read evalHash) >>= Query.done) at ha
                    rw [inputs_bind] at ha
                    simpa [inputs, Query.audit] using ha
                  rw [hp.1] at ha'
                  rw [hfxIn]
                  exact List.mem_append_right _ (List.mem_append_right _ ha')
                · exact hp.2.trans hfxRd.symm
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.toNat_true, Bool.toNat_false,
                  Shared.read_bind, Shared.read_pure]
                have hp := hparEq
                  ((Oracle.fxValue (query .keygen) k (Fxmss.child p 0) n).read evalHash)
                  ((Oracle.fxValue (query .keygen) k (Fxmss.child p 1) n).read evalHash)
                refine ⟨fun a ha => ?_, ?_⟩
                · have ha' : a ∈ inputs evalHash (parentHash (query .verification) k.publicKey.seed p.position
                      ((Oracle.fxValue (query .keygen) k (Fxmss.child p 0) n).read evalHash)
                      ((Oracle.fxValue (query .keygen) k (Fxmss.child p 1) n).read evalHash)) := by
                    change a ∈ inputs evalHash (parentHash (query .verification) k.publicKey.seed p.position
                      ((Oracle.fxValue (query .keygen) k (Fxmss.child p 0) n).read evalHash)
                      ((Oracle.fxValue (query .keygen) k (Fxmss.child p 1) n).read evalHash) >>= Query.done) at ha
                    rw [inputs_bind] at ha
                    simpa [inputs, Query.audit] using ha
                  rw [hp.1] at ha'
                  rw [hfxIn]
                  exact List.mem_append_right _ (List.mem_append_right _ ha')
                · exact hp.2.trans hfxRd.symm
            refine ⟨fun a ha => ?_, fun a ha => ?_, ?_, ?_, ?_⟩
            · have ha0 := hleafSub ha
              rw [hfxIn]
              cases hbit : bit <;> rw [hbit] at ha0
              · exact List.mem_append_left _ ha0
              · exact List.mem_append_right _ (List.mem_append_left _ ha0)
            · rw [hraIn] at ha
              rcases List.mem_append.mp ha with h1 | h2
              · have ha0 := hpathSub h1
                rw [hfxIn]
                cases hbit : bit <;> rw [hbit] at ha0
                · exact List.mem_append_left _ ha0
                · exact List.mem_append_right _ (List.mem_append_left _ ha0)
              · exact hstep1.1 h2
            · rw [hraRd, hstep1.2]
            · simp only [Fxmss.child] at hlenTail
              simp [List.length_append, hlenTail]; omega
            · simp only [Fxmss.child] at hidxChild
              have hdiv2 : (target.index / 2 ^ (target.depth - (p.depth + 1))) / 2 =
                  target.index / 2 ^ (target.depth - p.depth) := by
                rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
                congr 2; omega
              rw [← hdiv2, ← hidxChild]
              have hbitLt : bit.toNat < 2 := by cases bit <;> simp
              omega

private theorem fxValue_indep_roots [HashSemantics]
    (r : Phase) (k₁ k₂ : StatefulSecretKey)
    (hsk : k₁.skSeed = k₂.skSeed) (hlay : k₁.layout = k₂.layout)
    (hseed : k₁.publicKey.seed = k₂.publicKey.seed) :
    ∀ (n : Nat) (p : Location),
      Oracle.fxValue (query r) k₁ p n = Oracle.fxValue (query r) k₂ p n
  | 0, p => by
      unfold Oracle.fxValue Oracle.sfLeaf Oracle.sfSecret
      rw [hsk, hlay, hseed]
  | n + 1, p => by
      simp only [Oracle.fxValue, hlay]
      split
      · exact fxValue_indep_roots r k₁ k₂ hsk hlay hseed 0 p
      · rw [fxValue_indep_roots r k₁ k₂ hsk hlay hseed n (Fxmss.child p 0),
            fxValue_indep_roots r k₁ k₂ hsk hlay hseed n (Fxmss.child p 1), hseed]

attribute [local irreducible] Oracle.tree Oracle.fxValue in
private theorem generateKey_contains_fxValue [HashSemantics]
    (l : Layout) (e : Fin (2 ^ 384)) :
    let k := keyFromTape l e
    inputs evalHash (Oracle.fxValue (query .keygen) k Fxmss.root l.depth) ⊆
      inputs evalHash (keyProgram l e) := by
  intro k a ha
  unfold keyProgram Oracle.generateKey
  rw [inputs_bind]
  refine List.mem_append_right _ ?_
  rw [inputs_bind]
  refine List.mem_append_left _ ?_
  let base : StatefulSecretKey :=
    ⟨(fun v => ⟨beBytes 16 v, by simp [beBytes]⟩) (e.val / 2 ^ 256),
     (fun v => ⟨beBytes 16 v, by simp [beBytes]⟩) (e.val / 2 ^ 128),
     l,
     ⟨(fun v => ⟨beBytes 16 v, by simp [beBytes]⟩) e.val,
      (Oracle.tree (Oracle.slLeaf (query .keygen) ((fun v => ⟨beBytes 16 v, by simp [beBytes]⟩) e.val)
        ((fun v => ⟨beBytes 16 v, by simp [beBytes]⟩) (e.val / 2 ^ 256)) ⟨4, 0⟩)
        (Oracle.slParent (query .keygen) ((fun v => ⟨beBytes 16 v, by simp [beBytes]⟩) e.val) ⟨4, 0⟩)
        Params.xmssHeight 0).read evalHash,
      (fun v => ⟨beBytes 16 v, by simp [beBytes]⟩) e.val⟩⟩
  have hbase : Oracle.fxValue (query .keygen) k Fxmss.root l.depth =
      Oracle.fxValue (query .keygen) base Fxmss.root l.depth :=
    fxValue_indep_roots .keygen k base (by dsimp [k, keyFromTape, Shrincs.generateKey]) rfl
      (by dsimp [k, keyFromTape, Shrincs.generateKey]) l.depth Fxmss.root
  rw [← hbase]
  exact ha

private theorem sfLeaf_read_eq_publicLeaf [HashSemantics]
    (r : Phase) (k : StatefulSecretKey) (loc : Location) :
    (Oracle.sfLeaf (query r) k loc).read evalHash = WotsC.publicLeaf k loc := by
  simp only [Oracle.sfLeaf, Shared.read_bind, Shared.read_map, Shared.read_query, WotsC.publicLeaf]
  have hwalk : ∀ i j v m,
      (WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed loc.position i) j v m).read evalHash =
        WotsC.walk (WotsC.step k loc.position i) j v m := by
    intro i j v m
    induction m generalizing j v with
    | zero => rfl
    | succ m ihm =>
        simp only [WotsC.walk, Shared.read_bind, Oracle.sfStep, WotsC.step, chainHash]
        exact ihm _ _
  have hmap : ∀ (cs : List Nat),
      (cs.mapM fun c => Oracle.sfSecret (query r) k loc.position c >>= fun s =>
        WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed loc.position c) 0 s 15).read evalHash =
        cs.map fun c => WotsC.walk (WotsC.step k loc.position c) 0
          (WotsC.secret k loc.position c) 15 := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih =>
        simp only [List.mapM_cons, List.map_cons, Shared.read_bind, Shared.read_pure]
        have hs : (Oracle.sfSecret (query r) k loc.position c).read evalHash =
            WotsC.secret k loc.position c := by
          simp [Oracle.sfSecret, WotsC.secret, Shared.read_map, Shared.read_query]
        rw [hs, hwalk, ih]
  rw [hmap]
  rfl

private theorem fxValue_read_eq_value [HashSemantics]
    (r : Phase) (k : StatefulSecretKey) :
    ∀ (n : Nat) (q : Location),
      (Oracle.fxValue (query r) k q n).read evalHash =
        Fxmss.value k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed q n
  | 0, q => sfLeaf_read_eq_publicLeaf r k q
  | n + 1, q => by
      simp only [Oracle.fxValue, Fxmss.value]
      split
      · exact sfLeaf_read_eq_publicLeaf r k q
      · simp only [Shared.read_bind, fxValue_read_eq_value r k n, parentHash, Shared.read_map,
          Shared.read_query]
        rfl

private theorem fxOpening_read_eq_opening [HashSemantics]
    (r : Phase) (k : StatefulSecretKey) (loc : Location) :
    ∀ (n : Nat) (q : Location),
      (Oracle.fxOpening (query r) k loc q n).read evalHash =
        Fxmss.opening k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed loc q n
  | 0, _ => rfl
  | n + 1, q => by
      simp only [Oracle.fxOpening, Fxmss.opening]
      split
      · rfl
      · simp only [Shared.read_bind, fxOpening_read_eq_opening r k loc n,
          fxValue_read_eq_value r k n]
        cases Fxmss.opening k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed loc
            (Fxmss.child q (loc.index.testBit (loc.depth - (q.depth + 1))).toNat) n with
        | none => rfl
        | some tail => simp [Shared.read_map, fxValue_read_eq_value r k n]

private theorem chains_read_eq_chains [HashSemantics]
    (r : Phase) (k : StatefulSecretKey) (p : Position) :
    ∀ (c : Nat) (ds : List Nat),
      (Oracle.chains (Oracle.sfSecret (query r) k p)
        (Oracle.sfStep (query r) k.publicKey.seed p) c ds).read evalHash =
        WotsC.chains k p c ds
  | _, [] => rfl
  | c, d :: ds => by
      have hwalk : ∀ i j v m,
          (WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p i) j v m).read evalHash =
            WotsC.walk (WotsC.step k p i) j v m := by
        intro i j v m
        induction m generalizing j v with
        | zero => rfl
        | succ m ihm =>
            simp only [WotsC.walk, Shared.read_bind, Oracle.sfStep, WotsC.step, chainHash]
            exact ihm _ _
      simp only [Oracle.chains, WotsC.chains, Shared.read_bind, Shared.read_pure]
      have hs : (Oracle.sfSecret (query r) k p c).read evalHash =
          WotsC.secret k p c := by
        simp [Oracle.sfSecret, WotsC.secret, Shared.read_map, Shared.read_query]
      rw [hs, hwalk, chains_read_eq_chains r k p (c + 1) ds]

theorem sfSign_contains_inspect [HashSemantics]
    (k : StatefulSecretKey) (hdepth : k.layout.depth ≤ 63)
    (z : Triple) (q : UInt64) (loc : Location) (framed : Bytes)
    (hsel : k.layout.select q.toNat = some loc)
    (hframe : boundMessage z.context k.publicKey.slRoot z.message = .ok framed)
    (hsigned : signStateful z.message z.context k q = .ok z.signature) :
    inputs evalHash (inspect k.publicKey z) ⊆
      inputs evalHash (Oracle.fxValue (query .keygen) k Fxmss.root k.layout.depth) ++
        inputs evalHash (Oracle.sfSign (query .signing) k loc framed) := by
  have hsignAt : signAt k loc framed = .ok z.signature := by
    unfold signStateful at hsigned
    rw [hframe, hsel] at hsigned
    simpa [bind, Except.bind] using hsigned
  obtain ⟨loc', s, hsel', hparse, hdec, hpos⟩ := signStateful_parsed_position k z.message z.context z.signature q hsigned
  rw [hsel] at hsel'; cases Option.some.inj hsel'
  unfold inspect
  rw [hdec]
  simp only [hframe]
  unfold signAt at hsignAt
  dsimp only at hsignAt
  let p := loc.position
  let pk := k.publicKey
  let r := k.randomizer p framed
  let m := Id.run (messageHash evalHash r pk.seed pk.sfRoot p framed)
  cases hg : WotsC.grind (WotsC.digitsAt pk.seed p m) 0 65536 with
  | none =>
      simp only [p, pk, r, m, Id.run] at hg
      rw [hg] at hsignAt
      simp [throw] at hsignAt
  | some g =>
      obtain ⟨c, ds⟩ := g
      have valid := WotsC.grind_sound hg
      have hdsLen : ds.length = 32 := (WotsC.digit_facts valid).1
      have hdsLe : ∀ d ∈ ds, d ≤ 15 := (WotsC.digit_facts valid).2.2
      obtain ⟨path, ho⟩ := Fxmss.selected_opening_exists k.layout (WotsC.publicLeaf k) pk.seed hsel
      have hsignEq : (StatefulSignature.mk p r c (WotsC.chains k p 0 ds) path).bytes = z.signature := by
        dsimp only [p, pk, r, m, Id.run] at hsignAt hg ⊢
        rw [hg, ho] at hsignAt
        simpa [pure, Except.pure, Except.ok.injEq] using hsignAt
      have hparseSt : parseStateful (StatefulSignature.mk p r c (WotsC.chains k p 0 ds) path).bytes =
          some (StatefulSignature.mk p r c (WotsC.chains k p 0 ds) path) := by
        have bounds := k.layout.select_bounds hsel
        have posRound := k.layout.selected_location hsel
        have indexRound := congrArg Location.index posRound
        have hopen := Fxmss.opening_correct _ _ _ _ _ _ _ ho
        apply parse_written
        · exact posRound ▸ bounds.1
        · change p.index.toNat < 2 ^ p.location.depth
          rw [posRound]; change p.index.toNat < 2 ^ loc.depth
          change p.index.toNat = loc.index at indexRound
          rw [indexRound]; exact bounds.2.2.1
        · have hcl : ∀ (c' : Nat) (ds' : List Nat), (WotsC.chains k p c' ds').length = ds'.length := by
            intro c' ds'; induction ds' generalizing c' <;> simp [WotsC.chains, *]
          change (WotsC.chains k p 0 ds).length = Params.chainCount
          rw [hcl, hdsLen]; rfl
        · change path.length = p.location.depth
          rw [posRound]
          have hdep : loc.depth = 0 + path.length := hopen.1
          omega
      rw [← hsignEq, hparseSt] at hparse
      cases Option.some.inj hparse
      have hrEq : (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
          (pk.seed.val ++ p.bytes ++ framed)).read evalHash = r := by
        simp [r, StatefulSecretKey.randomizer, Oracle.hmac, Shared.read_bind, Shared.read_map,
          Shared.read_query]; rfl
      have hmEq : (messageHash (query .signing) r pk.seed pk.sfRoot p framed).read evalHash = m := rfl
      have hgrindRead : (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) pk.seed p m j) 0 65536).read evalHash =
          some (c, ds) := by
        have : ∀ start fuel,
            (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) pk.seed p m j) start fuel).read evalHash =
              WotsC.grind (WotsC.digitsAt pk.seed p m) start fuel := by
          intro start fuel
          induction fuel generalizing start with
          | zero => rfl
          | succ fuel ih =>
              simp only [Oracle.grind, WotsC.grind, Shared.read_bind]
              have h1 : (wotsDigits <$> grindHash (query .signing) pk.seed p m start.toUInt16).read evalHash =
                  WotsC.digitsAt pk.seed p m start.toUInt16 := rfl
              rw [h1]
              cases WotsC.digitsAt pk.seed p m start.toUInt16 with
              | none => exact ih (start + 1)
              | some ds' => simp [Shared.read_pure]
        rw [this]; exact hg
      have hopRead : (Oracle.fxOpening (query .signing) k loc Fxmss.root k.layout.depth).read evalHash =
          some path := by
        rw [fxOpening_read_eq_opening]; exact ho
      have hchainsRead : (Oracle.chains (Oracle.sfSecret (query .signing) k p)
          (Oracle.sfStep (query .signing) pk.seed p) 0 ds).read evalHash =
          WotsC.chains k p 0 ds :=
        chains_read_eq_chains .signing k p 0 ds
      have hchainsLen : (WotsC.chains k p 0 ds).length = ds.length := by
        rw [← hchainsRead]
        exact oracle_chains_read_length _ _ 0 ds
      have hdigits : wotsDigits (truncate16 (evalHash (grindInput pk.seed p m c))) = some ds := by
        simpa [WotsC.digitsAt, grindHash, Functor.map, Id.run] using valid
      have hmInsp : evalHash (r.val ++ pk.seed.val ++
          (evalHash (r.val ++ pk.seed.val ++ pk.sfRoot.val ++ p.bytes ++ framed)).val ++ p.bytes) = m := rfl
      simp only [inputs_bind, Shared.read_bind, Shared.read_query]
      have hinnerMem : r.val ++ pk.seed.val ++ pk.sfRoot.val ++ p.bytes ++ framed ∈
          inputs evalHash (Oracle.sfSign (query .signing) k loc framed) := by
        unfold Oracle.sfSign
        rw [inputs_bind]
        refine List.mem_append_right _ ?_
        rw [hrEq, inputs_bind]
        refine List.mem_append_left _ ?_
        unfold messageHash
        rw [inputs_bind]
        refine List.mem_append_left _ ?_
        simp only [inputs, Query.audit, query, List.map_cons, List.map_nil, List.mem_singleton]
        simp only [List.append_assoc]; rfl
      have houterMem : r.val ++ (pk.seed.val ++
          ((evalHash (r.val ++ (pk.seed.val ++ (pk.sfRoot.val ++ (p.bytes ++ framed))))).val ++ p.bytes)) ∈
          inputs evalHash (Oracle.sfSign (query .signing) k loc framed) := by
        unfold Oracle.sfSign
        rw [inputs_bind]
        refine List.mem_append_right _ ?_
        rw [hrEq, inputs_bind]
        refine List.mem_append_left _ ?_
        unfold messageHash
        rw [inputs_bind]
        refine List.mem_append_right _ ?_
        simp only [inputs, Query.audit, query, Query.read, List.map_cons, List.map_nil, List.mem_singleton]
        simp only [List.append_assoc]; rfl
      have hgrindMem : grindInput pk.seed p m c ∈
          inputs evalHash (Oracle.sfSign (query .signing) k loc framed) := by
        unfold Oracle.sfSign
        rw [inputs_bind]
        refine List.mem_append_right _ ?_
        rw [hrEq, inputs_bind]
        refine List.mem_append_right _ ?_
        rw [hmEq, inputs_bind]
        refine List.mem_append_left _ ?_
        have hgIn := grind_inputs_contains_le .signing pk.seed p m 0 65536 c ds hgrindRead (by omega)
          c.toNat (Nat.zero_le _) (Nat.le_refl _)
        simpa using hgIn
      have hfxSub := fxOpening_rootFromPath_subset_fxValue k loc (by
        unfold Layout.select at hsel
        split at hsel
        · cases hs : k.layout.shape
          · rename_i hltCap
            have hqlt : q.toNat < k.layout.depth + 1 := by simpa [Layout.capacity, hs] using hltCap
            simp only [hs] at hsel
            split at hsel
            · cases Option.some.inj hsel; exact hdepth
            · cases Option.some.inj hsel; simp; omega
          · simp only [hs] at hsel
            cases Option.some.inj hsel; exact hdepth
        · simp at hsel) k.layout.depth Fxmss.root path hopRead (Nat.zero_le _) (by decide)
      have hleafEnd := sfLeaf_contains_endpoints k loc ds hdsLen hdsLe
      intro a ha
      rcases List.mem_append.mp ha with h1 | ha
      · simp [inputs, Query.audit, query, List.append_assoc] at h1
        subst h1
        exact List.mem_append_right _ (by simpa [List.append_assoc] using hinnerMem)
      rcases List.mem_append.mp ha with h2 | ha
      · simp [inputs, Query.audit, query, List.append_assoc] at h2
        subst h2
        exact List.mem_append_right _ (by simpa [List.append_assoc] using houterMem)
      rcases List.mem_append.mp ha with h3 | ha
      · simp [inputs, Query.audit, query] at h3
        subst h3
        have hmEq' : evalHash (r.val ++ (k.publicKey.seed.val ++
            ((evalHash (r.val ++ (k.publicKey.seed.val ++ (k.publicKey.sfRoot.val ++ (p.bytes ++ framed))))).val ++
              p.bytes))) = m := by
          simp only [List.append_assoc] at hmInsp; exact hmInsp
        exact List.mem_append_right _ (by simpa only [hmEq'] using hgrindMem)
      · rw [hmInsp, hdigits] at ha
        dsimp only at ha
        have hlenEq' : ((WotsC.chains k p 0 ds).length == ds.length) = true := by
          simp [hchainsLen]
        rw [hlenEq'] at ha
        have ha' : a ∈ inputs evalHash (do
            let _ ← tree pk.seed (sfPath p (chainTree (.sf p) (.input (truncate16 (evalHash (grindInput pk.seed p m c)))) (WotsC.chains k p 0 ds)) path)
            pure ()) := ha
        rw [inputs_bind] at ha'
        replace ha' : a ∈ inputs evalHash (tree pk.seed (sfPath p (chainTree (.sf p) (.input (truncate16 (evalHash (grindInput pk.seed p m c)))) (WotsC.chains k p 0 ds)) path)) := by
          rcases List.mem_append.mp ha' with h | h
          · exact h
          · simp [inputs, Query.audit, Query.done, pure] at h
        rw [sfPath_tree_eq_rootFromPath, sfChainTree_query, hdigits, Option.getD_some] at ha'
        simp only [inputs_bind, Shared.read_bind] at ha'
        rw [← hchainsRead] at ha'
        rcases List.mem_append.mp ha' with hLeft | hPath
        · rcases List.mem_append.mp hLeft with hEps | hLeaf
          · exact List.mem_append_left _ (hfxSub.1 (hleafEnd.1 hEps))
          · have hleafIn : a ∈ [paddedSeed pk.seed ++ addressBytes p .wotsPk ++
                ((WotsC.endpoints (Oracle.sfStep (query .verification) pk.seed p) 0 ds
                  ((Oracle.chains (Oracle.sfSecret (query .signing) k p)
                    (Oracle.sfStep (query .signing) pk.seed p) 0 ds).read evalHash)).read evalHash).flatMap Subtype.val] := hLeaf
            rw [List.mem_singleton] at hleafIn
            rw [hleafIn]
            exact List.mem_append_left _ (hfxSub.1 hleafEnd.2.1)
        · have hleafRd : (truncate16 <$> query .verification (paddedSeed pk.seed ++
              addressBytes p .wotsPk ++ ((WotsC.endpoints (Oracle.sfStep (query .verification) pk.seed p) 0 ds
                ((Oracle.chains (Oracle.sfSecret (query .signing) k p)
                  (Oracle.sfStep (query .signing) pk.seed p) 0 ds).read evalHash)).read evalHash).flatMap Subtype.val)).read evalHash =
              (Oracle.sfLeaf (query .keygen) k loc).read evalHash := by
            simp only [Shared.read_map, Shared.read_query]
            exact hleafEnd.2.2
          rw [hleafRd] at hPath
          exact List.mem_append_left _ (hfxSub.2.1 hPath)

attribute [local irreducible] Oracle.generateKey game keyFromTape

/-- Neither joint-stop mode can be caused by a query whose input was already
    released by an earlier issued signature (`ev.1 ≤ pubBefore.length`). -/
theorem joint_stop_not_released_earlier_inspect
    {l : Layout} (hdepth : l.depth = 8) {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    {stopPast : Trace} {role : Phase} {a : Bytes}
    (stopDisj :
      letI : HashSemantics := world last
      jointStopped (released pk (bitcoinSchedule l b A e r)) (game l b A e r) ⟨[], ds⟩ [] =
        .hiddenHit stopPast role a ∨
      jointStopped (released pk (bitcoinSchedule l b A e r)) (game l b A e r) ⟨[], ds⟩ [] =
        .prequeryReuse stopPast role a)
    {pubBefore : Trace} {pubEntry : Entry} {pubAfter : Trace}
    (hpubSplit : tr = pubBefore ++ [pubEntry] ++ pubAfter)
    (_hpubOrd : ordinary pubEntry.phase = true)
    (hpubInput : pubEntry.input = a)
    (hpubFresh : ∀ row ∈ pubBefore, ordinary row.phase = true → row.input ≠ a)
    (ev : Nat × Reply)
    (hevMem : letI : HashSemantics := world last; ev ∈ bitcoinSchedule l b A e r)
    (hevClk : ev.1 ≤ pubBefore.length) (z : Triple) (hsigned : signed ev = some z) :
    letI : HashSemantics := world last
    a ∉ inputs (world last).digest (inspect pk z) := by
  have hpkEq0 := sampled_game_public_key run
  letI : HashSemantics := world last
  have hpkEq : pk = (keyFromTape l e).publicKey := hpkEq0
  rcases stopDisj with hit | reuse
  · have hno := joint_hidden_no_prior_public (released pk (bitcoinSchedule l b A e r)) hit
    obtain ⟨before, row, after, split, pastEq, rRole, rIn⟩ :=
      joint_stop_sample_row (released pk (bitcoinSchedule l b A e r)) run (Or.inl hit)
    have hordRole : ordinary role = true := hno.1
    have hlenLe : pubBefore.length ≤ before.length := by
      exact Classical.byContradiction fun hlt => by
        have hlt' : before.length < pubBefore.length := Nat.lt_of_not_le hlt
        have hget : tr[before.length]'(by rw [split]; simp) = row := by simp [split]
        have hget2 : tr[before.length]'(by rw [hpubSplit]; simp; omega) = pubBefore[before.length]'hlt' := by
          simp [hpubSplit, List.getElem_append_left, hlt']
        have hmem : row ∈ pubBefore := by
          rw [← hget, hget2]; exact List.getElem_mem _
        exact hpubFresh row hmem (by rw [rRole]; exact hordRole) rIn
    have hlenEq : stopPast.length = before.length := by
      rw [pastEq]; simp
    intro haIn
    have hrel : released pk (bitcoinSchedule l b A e r) stopPast a = true :=
      (released_iff pk (bitcoinSchedule l b A e r) stopPast a).mpr
        ⟨ev, hevMem, by omega, z, hsigned, Or.inl haIn⟩
    rw [hrel] at hno
    exact Bool.false_ne_true hno.2.2.symm
  · obtain ⟨keyTrace, segment, restTrace, genAudit, source, hprefKg, hclk, htrEq⟩ :=
      sampled_scheduled_signed_segment_clock run hevMem hsigned
    intro haIn
    obtain ⟨counter, rand, hsignOk, hseg2⟩ := source
    have hsub : inputs evalHash (inspect pk z) ⊆
        inputs evalHash (keyProgram l e) ++
          inputs evalHash (Oracle.sign (query .signing) z.message z.context (keyFromTape l e) counter rand) := by
      rw [hpkEq]
      rcases signer_result_shape (keyFromTape l e) z counter rand hsignOk with
        ⟨q, hfilt, hsf⟩ | ⟨framed, hfilt, hframe, hsig⟩
      · cases counter with
        | none => simp [Option.filter] at hfilt
        | some q' =>
            simp only [Option.filter] at hfilt
            split at hfilt
            · rename_i hsome
              cases Option.some.inj hfilt
              obtain ⟨loc, hloc⟩ := Option.isSome_iff_exists.mp hsome
              obtain ⟨framed, hframe⟩ : ∃ framed, boundMessage z.context (keyFromTape l e).publicKey.slRoot z.message = .ok framed := by
                unfold signStateful at hsf
                cases hb : boundMessage z.context (keyFromTape l e).publicKey.slRoot z.message with
                | error err => simp [hb, bind, Except.bind] at hsf
                | ok f => exact ⟨f, rfl⟩
              have hctx : ¬ z.context.length > 255 := by
                unfold boundMessage at hframe
                split at hframe
                · simp at hframe
                · assumption
              have hlay : (keyFromTape l e).layout = l := by unfold keyFromTape; rfl
              have hsub0 := sfSign_contains_inspect (keyFromTape l e) (by
                rw [hlay]; omega) z q loc framed hloc hframe hsf
              intro u hu
              rcases List.mem_append.mp (hsub0 hu) with hk | hs
              · rw [hlay] at hk
                exact List.mem_append_left _ (generateKey_contains_fxValue l e hk)
              · refine List.mem_append_right _ ?_
                unfold Oracle.sign
                simp only [hctx, ↓reduceIte, Option.bind_some, hloc, hframe]
                exact hs
            · simp at hfilt
      · have hsub0 := slSign_contains_inspect (keyFromTape l e) z framed rand hframe hsig
        have hctx : ¬ z.context.length > 255 := by
          unfold boundMessage at hframe
          split at hframe <;> simp_all
        have hcb : counter.bind (fun q => (keyFromTape l e).layout.select q.toNat) = none := by
          cases counter with
          | none => rfl
          | some q' =>
              simp only [Option.filter, Option.bind_some] at hfilt ⊢
              cases hsel : (keyFromTape l e).layout.select q'.toNat with
              | none => rfl
              | some loc => simp [hsel] at hfilt
        intro u hu
        refine List.mem_append_right _ ?_
        unfold Oracle.sign
        simp only [hctx, ↓reduceIte, hcb, hframe, inputs_bind]
        exact List.mem_append_left _ (hsub0 hu)
    have haMem := hsub haIn
    have hinKey : inputs evalHash (keyProgram l e) = keyTrace.map Entry.input := by
      unfold inputs; rw [genAudit]
    have hinSign : inputs evalHash (Oracle.sign (query .signing) z.message z.context (keyFromTape l e) counter rand) =
        segment.2.map Entry.input := by
      unfold inputs; rw [hseg2]
    rw [hinKey, hinSign] at haMem
    have hsegSub : ∀ row ∈ keyTrace ++ segment.2, row ∈ pubBefore := by
      intro row hrow
      have htake : (segment.1 ++ segment.2) = tr.take (segment.1.length + segment.2.length) := by
        rw [htrEq]
        exact (List.take_left' (by simp)).symm
      have hmemTake : row ∈ tr.take (segment.1.length + segment.2.length) := by
        rw [← htake]
        rcases List.mem_append.mp hrow with hk | hs
        · exact List.mem_append_left _ (List.IsPrefix.subset hprefKg hk)
        · exact List.mem_append_right _ hs
      have htakePub : tr.take (segment.1.length + segment.2.length) =
          pubBefore.take (segment.1.length + segment.2.length) := by
        rw [hpubSplit, List.append_assoc, List.take_append_of_le_length (by omega)]
      rw [htakePub] at hmemTake
      exact List.mem_of_mem_take hmemTake
    have hrowNo : ∀ row ∈ pubBefore, row.input ≠ a := by
      intro row hrow
      by_cases hord : ordinary row.phase = true
      · exact hpubFresh row hrow hord
      · obtain ⟨_, ⟨e0, he0, he0OrdT, he0InEq⟩, honlyOrd⟩ :=
          joint_prequery_prior_public (released pk (bitcoinSchedule l b A e r)) reuse
        obtain ⟨before, _, _, split, pastEq, _, _⟩ :=
          joint_stop_sample_row (released pk (bitcoinSchedule l b A e r)) run (Or.inr reuse)
        have hblen : before.length = stopPast.length := by
          have := congrArg List.length pastEq
          simpa using this.symm
        have hleLen : pubBefore.length ≤ before.length := by
          exact Classical.byContradiction fun hlt => by
            have hlt' : before.length < pubBefore.length := Nat.lt_of_not_le hlt
            have he0Bef : e0 ∈ before := by
              rw [← List.reverse_reverse before]; exact List.mem_reverse.mpr (by simpa [pastEq] using he0)
            obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp he0Bef
            have hget1 : tr[i]'(by rw [split]; simp; omega) = e0 := by
              simp [split, List.getElem_append_left, hi, hei]
            have hget2 : tr[i]'(by rw [split]; simp; omega) = pubBefore[i]'(by omega) := by
              simp [hpubSplit, List.getElem_append_left, show i < pubBefore.length by omega]
            have he0Pub : e0 ∈ pubBefore := by rw [← hget1, hget2]; exact List.getElem_mem _
            exact hpubFresh e0 he0Pub he0OrdT he0InEq
        have hmemStop : row ∈ stopPast := by
          obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hrow
          have hget1 : tr[i]'(by rw [hpubSplit]; simp; omega) = row := by
            simp [hpubSplit, List.getElem_append_left, hi, hri]
          have hget2 : tr[i]'(by rw [hpubSplit]; simp; omega) = before[i]'(by omega) := by
            simp [split, List.getElem_append_left, show i < before.length by omega]
          have hmemBef : row ∈ before := by rw [← hget1, hget2]; exact List.getElem_mem _
          rw [pastEq]
          simp [hmemBef]
        intro hin
        exact hord (honlyOrd row hmemStop hin)
    rcases List.mem_append.mp haMem with hk | hs
    · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hk
      exact hrowNo row (hsegSub row (List.mem_append_left _ hrow)) rfl
    · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hs
      exact hrowNo row (hsegSub row (List.mem_append_right _ hrow)) rfl

theorem joint_stop_not_released_earlier
    {l : Layout} (hdepth : l.depth = 8) {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    {stopPast : Trace} {role : Phase} {a : Bytes}
    (stopDisj :
      letI : HashSemantics := world last
      jointStopped (released pk (bitcoinSchedule l b A e r)) (game l b A e r) ⟨[], ds⟩ [] =
        .hiddenHit stopPast role a ∨
      jointStopped (released pk (bitcoinSchedule l b A e r)) (game l b A e r) ⟨[], ds⟩ [] =
        .prequeryReuse stopPast role a)
    {pubBefore : Trace} {pubEntry : Entry} {pubAfter : Trace}
    (hpubSplit : tr = pubBefore ++ [pubEntry] ++ pubAfter)
    (hpubOrd : ordinary pubEntry.phase = true)
    (hpubInput : pubEntry.input = a)
    (hpubFresh : ∀ row ∈ pubBefore, ordinary row.phase = true → row.input ≠ a)
    (hnc : ¬ IsControlOrRootInput pk.seed a)
    (ev : Nat × Reply)
    (hevMem : letI : HashSemantics := world last; ev ∈ bitcoinSchedule l b A e r)
    (hevClk : ev.1 ≤ pubBefore.length) (z : Triple) (hsigned : signed ev = some z) :
    letI : HashSemantics := world last
    a ∉ inputs (world last).digest (inspect pk z) ∧ publicGrind pk z a = false := by
  letI : HashSemantics := world last
  have hpk : pk = (keyFromTape l e).publicKey := sampled_game_public_key run
  exact ⟨joint_stop_not_released_earlier_inspect hdepth run stopDisj hpubSplit hpubOrd hpubInput hpubFresh ev hevMem hevClk z hsigned,
   publicGrind_false_of_not_controlOrRoot (hpk ▸ hnc)⟩

/-! ### 3. Ruling out earlier signature publication of a prior-draw hit -/

/-- Structural invariant on every private query input executed during an audited
    `Query` under `evalHash`. -/
def AuditRowPred (evalHash : Bytes → Digest) (P : Phase → Bytes → Prop) :
    Query α → Prop
  | .done _ => True
  | .ask role a next =>
      (ordinary role = false → P role a) ∧
      AuditRowPred evalHash P (next (evalHash a))

theorem auditRowPred_bind {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {p : Query α} {f : α → Query β}
    (hp : AuditRowPred evalHash P p)
    (hf : AuditRowPred evalHash P (f (p.read evalHash))) :
    AuditRowPred evalHash P (p >>= f) := by
  induction p with
  | done v => exact hf
  | ask role a next ih =>
      simp only [Bind.bind, Query.bind, AuditRowPred]
      exact ⟨hp.1, ih (evalHash a) hp.2 (by simpa [Query.read] using hf)⟩

theorem auditRowPred_of_ordOnly {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {p : Query α} (ord : OrdOnly p) : AuditRowPred evalHash P p := by
  induction ord with
  | done _ => trivial
  | ask hord _ ih => exact ⟨fun hpriv => by simp [hord] at hpriv, ih (evalHash _)⟩

private theorem auditRowPred_mono {evalHash : Bytes → Digest} {P Q : Phase → Bytes → Prop}
    {p : Query α} (hp : AuditRowPred evalHash P p)
    (impl : ∀ role a, ordinary role = false → P role a → Q role a) :
    AuditRowPred evalHash Q p := by
  induction p with
  | done _ => trivial
  | ask role a next ih => exact ⟨fun hpriv => impl role a hpriv (hp.1 hpriv), ih (evalHash a) hp.2⟩

theorem auditRowPred_mem {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {p : Query α} (hp : AuditRowPred evalHash P p) :
    ∀ row ∈ (p.audit evalHash).2, ordinary row.phase = false → P row.phase row.input := by
  induction p with
  | done _ =>
      intro row hrow
      simp [Query.audit, pure] at hrow
  | ask role a next ih =>
      intro row hrow hpriv
      simp only [Query.audit, List.mem_cons] at hrow
      rcases hrow with rfl | hmem
      · exact hp.1 hpriv
      · exact ih (evalHash a) hp.2 row hmem hpriv

def forsLeafQ (role : Phase) (seed sk : Node) (s : Stateless.Site) (j : Nat) : Query Node :=
  Oracle.tweak (query role) seed s.position (.forsPrf s.keypair.toUInt32 j.toUInt32) sk.val >>= fun v =>
    Oracle.forsHash (query role) seed s 0 j v.val

def PrivateRowSpec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (a : Bytes) : Prop :=
  ¬ IsControlOrRootInput k.publicKey.seed a →
  (∀ (p : Position) (payload : Bytes), payload.length = 512 →
    a = paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk ++ payload →
    a ∈ keyTrace.map Entry.input) ∧
  (∀ (p : Position) (lr : Bytes), lr.length = 32 → 0 < p.height.toNat → p.height.toNat < k.layout.depth →
    a = paddedSeed k.publicKey.seed ++ addressBytes p .tree ++ lr →
    a ∈ keyTrace.map Entry.input) ∧
  (∀ (r : Node) (tail : Bytes),
    a = r.val ++ k.publicKey.seed.val ++ tail →
    (∃ (p : Position) (bound : Bytes) (outer : Node),
      18 ≤ bound.length ∧ tail = k.publicKey.sfRoot.val ++ p.bytes ++ bound ∧
      (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
        (k.publicKey.seed.val ++ p.bytes ++ bound)).read evalHash = outer ∧
      outer = r) ∨
    (∃ (inner : Digest) (p : Position) (bound : Bytes) (outer : Node),
      18 ≤ bound.length ∧ tail = inner.val ++ p.bytes ∧
      inner = evalHash (r.val ++ k.publicKey.seed.val ++ k.publicKey.sfRoot.val ++ p.bytes ++ bound) ∧
      (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
        (k.publicKey.seed.val ++ p.bytes ++ bound)).read evalHash = outer ∧
      outer = r) ∨
    (∃ (rand : Option Node) (framed : Bytes) (outer : Node),
      18 ≤ framed.length ∧ tail = k.publicKey.slRoot.val ++ framed ∧
      (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 0)
        ((rand.getD k.publicKey.seed).val ++ framed)).read evalHash = outer ∧
      outer = r)) ∧
  (∀ (p : Position) (kp : Nat) (payload : Bytes), kp < 2 ^ 32 → payload.length = 560 →
    a = paddedSeed k.publicKey.seed ++ statelessAddressBytes p (.wotsPk kp.toUInt32) ++ payload →
    payload = ((List.range 35).map (fun c =>
      (Oracle.slSecret (query .signing) k.publicKey.seed k.skSeed ⟨p, kp⟩ c >>= fun s =>
        WotsC.walk (Oracle.slStep (query .signing) k.publicKey.seed ⟨p, kp⟩ c) 0 s 15).read evalHash)).flatMap Subtype.val) ∧
  (∀ (s : Stateless.Site) (h i : Nat) (l r : Node), 0 < h → h < 2 ^ 32 →
    s.keypair < 2 ^ 32 → i < 2 ^ 32 →
    a = paddedSeed k.publicKey.seed ++
      statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32) ++ (l.val ++ r.val) →
    h ≤ Params.forsHeight ∧ 2 * i < 2 ^ 32 ∧
    r = (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed s)
      (Oracle.forsParent (query .signing) k.publicKey.seed s) (h - 1) (2 * i + 1)).read evalHash) ∧
  (∀ (p : Position) (h j : Nat) (l r : Node), 0 < h → h < Params.xmssHeight → j < 2 ^ 32 →
    a = paddedSeed k.publicKey.seed ++
      statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32) ++ (l.val ++ r.val) →
    r = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
      (Oracle.slParent (query .signing) k.publicKey.seed p) (h - 1) (2 * j + 1)).read evalHash)

private theorem paddedSeed_slice16 (seed : Node) (tail : Bytes) :
    ((paddedSeed seed ++ tail).drop 16).take 16 = List.replicate 16 0 := by
  unfold paddedSeed
  rw [List.append_assoc, List.drop_left' (by simp [seed.property]),
    List.take_append_of_le_length (by simp), List.take_replicate]
  rfl

private theorem rSeed_slice16 (r seed : Node) (tail : Bytes) :
    ((r.val ++ seed.val ++ tail).drop 16).take 16 = seed.val := by
  rw [List.append_assoc, List.drop_left' (by simp [r.property]),
    List.take_left' (by simp [seed.property])]

theorem ne_paddedSeed_of_rSeed {seed r : Node} {tail1 tail2 : Bytes}
    (hnz : seed.val ≠ List.replicate 16 0) :
    r.val ++ seed.val ++ tail1 ≠ paddedSeed seed ++ tail2 := by
  intro h
  have hs := congrArg (fun xs => (xs.drop 16).take 16) h
  rw [rSeed_slice16, paddedSeed_slice16] at hs
  exact hnz hs

theorem ne_hmacPad_of_paddedSeed {seed prf : Node} {padByte xorByte : UInt8}
    (hxor : padByte ^^^ xorByte ≠ 0) (tail1 tail2 : Bytes) :
    ((prf.val ++ List.replicate 48 padByte).map (· ^^^ xorByte)) ++ tail1 ≠
      paddedSeed seed ++ tail2 := by
  intro h
  have h16 := congrArg (fun xs => xs[16]?) h
  rw [List.getElem?_append_left (by simp [prf.property]),
    List.map_append, List.getElem?_append_right (by simp [prf.property]),
    List.getElem?_map, List.getElem?_replicate] at h16
  simp only [List.length_map, prf.property, Nat.sub_self, show (16 - 16 < 48) by omega, ↓reduceIte,
    Option.map_some] at h16
  unfold paddedSeed at h16
  rw [List.append_assoc, List.getElem?_append_right (by simp [seed.property]),
    List.getElem?_append_left (by simp [seed.property])] at h16
  simp only [seed.property, Nat.sub_self, List.getElem?_replicate,
    show (0 < 48) by omega, ↓reduceIte, Option.some.injEq] at h16
  exact hxor h16

private theorem privateRowSpec_empty_controlOrRoot (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (a : Bytes) :
    (∀ (p : Position) (payload : Bytes), payload.length = 512 →
      a ≠ paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk ++ payload) →
    (∀ (p : Position) (lr : Bytes), lr.length = 32 → 0 < p.height.toNat → p.height.toNat < k.layout.depth →
      a ≠ paddedSeed k.publicKey.seed ++ addressBytes p .tree ++ lr) →
    (∀ (r : Node) (tail : Bytes), a ≠ r.val ++ k.publicKey.seed.val ++ tail) →
    (∀ (p : Position) (kp : Nat) (payload : Bytes), payload.length = 560 →
      a ≠ paddedSeed k.publicKey.seed ++ statelessAddressBytes p (.wotsPk kp.toUInt32) ++ payload) →
    (∀ (s : Stateless.Site) (h i : Nat) (l r : Node), 0 < h → h < 2 ^ 32 →
      a ≠ paddedSeed k.publicKey.seed ++
        statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32) ++ (l.val ++ r.val)) →
    (∀ (p : Position) (h j : Nat) (l r : Node), 0 < h → h < Params.xmssHeight →
      a ≠ paddedSeed k.publicKey.seed ++
        statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32) ++ (l.val ++ r.val)) →
    PrivateRowSpec k keyTrace evalHash a := by
  intro h1 h2 h3 h4 h5 h6 _
  exact ⟨fun p payload hl eq => False.elim (h1 p payload hl eq),
    fun p lr hl hp hlt eq => False.elim (h2 p lr hl hp hlt eq),
    fun r tail eq => False.elim (h3 r tail eq),
    fun p kp payload _ hl eq => False.elim (h4 p kp payload hl eq),
    fun s h i l r hp hle _ _ eq => False.elim (h5 s h i l r hp hle eq),
    fun p h j l r hp hlt _ eq => False.elim (h6 p h j l r hp hlt eq)⟩

theorem addr_tag_ne_of_padded {seed : Node} {a1 a2 payload1 payload2 : Bytes}
    (ha1 : a1.length = 22) (ha2 : a2.length = 22)
    (hne : a1[9]? ≠ a2[9]?) :
    paddedSeed seed ++ a1 ++ payload1 ≠ paddedSeed seed ++ a2 ++ payload2 := by
  intro h
  rw [List.append_assoc, List.append_assoc] at h
  have hget := congrArg (fun xs => xs[64 + 9]?) h
  have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  simp only [List.getElem?_append_right (by rw [hp]; omega : (paddedSeed seed).length ≤ 64 + 9),
    hp, Nat.add_sub_cancel_left] at hget
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] at hget
  exact hne hget

private theorem addr_payload_len_ne {seed : Node} {a1 a2 payload1 payload2 : Bytes}
    (ha1 : a1.length = 22) (ha2 : a2.length = 22)
    (hne : payload1.length ≠ payload2.length) :
    paddedSeed seed ++ a1 ++ payload1 ≠ paddedSeed seed ++ a2 ++ payload2 := by
  intro h
  have hlen := congrArg List.length h
  have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  simp [hp, ha1, ha2] at hlen
  exact hne hlen

theorem addr_eq_extract {seed : Node} {a1 a2 payload1 payload2 : Bytes}
    (ha1 : a1.length = 22) (ha2 : a2.length = 22)
    (h : paddedSeed seed ++ a1 ++ payload1 = paddedSeed seed ++ a2 ++ payload2) :
    a1 = a2 ∧ payload1 = payload2 := by
  have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  rw [List.append_assoc, List.append_assoc] at h
  have htail := List.append_cancel_left h
  have ha := congrArg (List.take 22) htail
  have hpl := congrArg (List.drop 22) htail
  rw [List.take_left' ha1, List.take_left' ha2] at ha
  rw [List.drop_left' ha1, List.drop_left' ha2] at hpl
  exact ⟨ha, hpl⟩

theorem packAddress_tag (p : Position) (f : AddressFields) :
    (packAddress p f)[9]? = some f.tag := by
  have hpb : p.bytes.length = 9 := by simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes]
  unfold packAddress
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega)]
  simp [hpb]

private theorem packAddress_w2_low (p : Position) (f : AddressFields) :
    (packAddress p f)[17]? = some f.w2.toUInt8 := by
  have hpb : (p.bytes ++ [f.tag] ++ LeanSVM.Sha256.u32ToBeBytes f.w1).length = 14 := by
    simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes, LeanSVM.Sha256.u32ToBeBytes]
  unfold packAddress
  rw [List.append_assoc (p.bytes ++ [f.tag] ++ LeanSVM.Sha256.u32ToBeBytes f.w1)]
  rw [List.getElem?_append_right (by omega)]
  simp [LeanSVM.Sha256.u32ToBeBytes]

theorem rSeed_split_tail {r1 r2 seed : Node} {tail1 tail2 : Bytes}
    (h : r1.val ++ seed.val ++ tail1 = r2.val ++ seed.val ++ tail2) :
    r1 = r2 ∧ tail1 = tail2 := by
  have hr := congrArg (List.take 16) h
  rw [List.append_assoc, List.take_left' (by simp [r1.property]),
    List.append_assoc, List.take_left' (by simp [r2.property])] at hr
  have h1 : r1 = r2 := Subtype.ext hr
  subst h1
  have h' : r1.val ++ (seed.val ++ tail1) = r1.val ++ (seed.val ++ tail2) := by
    simpa [List.append_assoc] using h
  exact ⟨rfl, List.append_cancel_left (List.append_cancel_left h')⟩

private theorem privateRowSpec_of_controlOrRoot (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) {a : Bytes} (hctrl : IsControlOrRootInput k.publicKey.seed a) :
    PrivateRowSpec k keyTrace evalHash a :=
  fun hnc => False.elim (hnc hctrl)

private theorem privateRowSpec_of_addressed_other (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hseedNz : k.publicKey.seed.val ≠ List.replicate 16 0)
    (addr payload : Bytes) (haddr : addr.length = 22)
    (htag17 : addr[9]? ≠ some 17) (htag18 : addr[9]? ≠ some 18)
    (htag1 : addr[9]? ≠ some 1) (htag3 : addr[9]? ≠ some 3) (htag2 : addr[9]? ≠ some 2) :
    PrivateRowSpec k keyTrace evalHash (paddedSeed k.publicKey.seed ++ addr ++ payload) := by
  apply privateRowSpec_empty_controlOrRoot
  · intro p pl _; exact @addr_tag_ne_of_padded k.publicKey.seed addr (addressBytes p .wotsPk) payload pl
      haddr rfl (by simpa [addressBytes, packAddress_tag, StatefulRole.fields] using htag17)
  · intro p lr _ _ _; exact @addr_tag_ne_of_padded k.publicKey.seed addr (addressBytes p .tree) payload lr
      haddr rfl (by simpa [addressBytes, packAddress_tag, StatefulRole.fields] using htag18)
  · intro r tail; rw [List.append_assoc]
    exact (@ne_paddedSeed_of_rSeed k.publicKey.seed r tail (addr ++ payload) hseedNz).symm
  · intro p kp pl _; exact @addr_tag_ne_of_padded k.publicKey.seed addr (statelessAddressBytes p (.wotsPk kp.toUInt32)) payload pl
      haddr rfl (by simpa [statelessAddressBytes, packAddress_tag, StatelessRole.fields] using htag1)
  · intro s h i l r _ _; exact @addr_tag_ne_of_padded k.publicKey.seed addr
      (statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32)) payload (l.val ++ r.val)
      haddr rfl (by simpa [statelessAddressBytes, packAddress_tag, StatelessRole.fields] using htag3)
  · intro p h j l r _ _; exact @addr_tag_ne_of_padded k.publicKey.seed addr
      (statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32)) payload (l.val ++ r.val)
      haddr rfl (by simpa [statelessAddressBytes, packAddress_tag, StatelessRole.fields] using htag2)

def goodSeedConst (seed : Node) : Prop :=
  seed.val ≠ List.replicate 16 0 ∧
  seed.val ≠ List.replicate 16 0x36 ∧
  seed.val ≠ List.replicate 16 0x5c ∧
  seed.val ≠ List.replicate 16 0xc9 ∧
  seed.val ≠ List.replicate 16 0xa3

theorem ne_hmac_of_rSeed {prf r seed : Node} {padByte xorByte : UInt8}
    (hpad : padByte = 0 ∨ padByte = 255) (hxor : xorByte = 0x36 ∨ xorByte = 0x5c)
    (hgood : goodSeedConst seed) (tail1 tail2 : Bytes) :
    ((prf.val ++ List.replicate 48 padByte).map (· ^^^ xorByte)) ++ tail1 ≠
      r.val ++ seed.val ++ tail2 := by
  intro h
  have h16 := congrArg (fun xs => (xs.drop 16).take 16) h
  have hR : ((r.val ++ seed.val ++ tail2).drop 16).take 16 = seed.val := by
    have hrlen : r.val.length = 16 := r.property
    have hslen : seed.val.length = 16 := seed.property
    rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
      hrlen, Nat.sub_self, List.drop_zero, List.take_left' hslen]
  have hL : ((((prf.val ++ List.replicate 48 padByte).map (· ^^^ xorByte)) ++ tail1).drop 16).take 16 =
      List.replicate 16 (padByte ^^^ xorByte) := by
    have hplen : prf.val.length = 16 := prf.property
    rw [List.drop_append, List.map_append, List.drop_append_of_le_length (by simp [hplen]),
      List.drop_of_length_le (by simp [hplen]), List.nil_append, List.map_replicate,
      List.take_append_of_le_length (by simp [hplen]), List.take_replicate,
      Nat.min_eq_left (by omega)]
  rw [hL, hR] at h16
  rcases hpad with rfl | rfl <;> rcases hxor with rfl | rfl
  · exact hgood.2.1 h16.symm
  · exact hgood.2.2.1 h16.symm
  · exact hgood.2.2.2.1 h16.symm
  · exact hgood.2.2.2.2 h16.symm

private theorem hmac_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (role : Phase) (prf : Node) (padByte : UInt8) (hpad : padByte = 0 ∨ padByte = 255)
    (payload : Bytes) :
    AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (Oracle.hmac (query role) (prf.val ++ List.replicate 48 padByte) payload) := by
  unfold Oracle.hmac
  change AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
    ((query role (((prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x36)) ++ payload) >>= fun inner =>
      query role (((prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x5c)) ++ inner.val)) >>=
      fun outer => pure (truncate16 outer))
  apply auditRowPred_bind
  · apply auditRowPred_bind
    · refine ⟨fun _ => ?_, trivial⟩
      apply privateRowSpec_empty_controlOrRoot
      · intro _ _ _; rw [List.append_assoc]; exact ne_hmacPad_of_paddedSeed (by rcases hpad with rfl | rfl <;> decide) _ _
      · intro _ _ _ _ _; rw [List.append_assoc]; exact ne_hmacPad_of_paddedSeed (by rcases hpad with rfl | rfl <;> decide) _ _
      · intro r _; exact ne_hmac_of_rSeed hpad (Or.inl rfl) hgood _ _
      · intro _ _ _ _; rw [List.append_assoc]; exact ne_hmacPad_of_paddedSeed (by rcases hpad with rfl | rfl <;> decide) _ _
      · intro _ _ _ _ _ _ _; rw [List.append_assoc]; exact ne_hmacPad_of_paddedSeed (by rcases hpad with rfl | rfl <;> decide) _ _
      · intro _ _ _ _ _ _ _; rw [List.append_assoc]; exact ne_hmacPad_of_paddedSeed (by rcases hpad with rfl | rfl <;> decide) _ _
    · refine ⟨fun _ => ?_, trivial⟩
      apply privateRowSpec_empty_controlOrRoot
      · intro _ _ _; rw [List.append_assoc]; exact ne_hmacPad_of_paddedSeed (by rcases hpad with rfl | rfl <;> decide) _ _
      · intro _ _ _ _ _; rw [List.append_assoc]; exact ne_hmacPad_of_paddedSeed (by rcases hpad with rfl | rfl <;> decide) _ _
      · intro r _; exact ne_hmac_of_rSeed hpad (Or.inr rfl) hgood _ _
      · intro _ _ _ _; rw [List.append_assoc]; exact ne_hmacPad_of_paddedSeed (by rcases hpad with rfl | rfl <;> decide) _ _
      · intro _ _ _ _ _ _ _; rw [List.append_assoc]; exact ne_hmacPad_of_paddedSeed (by rcases hpad with rfl | rfl <;> decide) _ _
      · intro _ _ _ _ _ _ _; rw [List.append_assoc]; exact ne_hmacPad_of_paddedSeed (by rcases hpad with rfl | rfl <;> decide) _ _
  · trivial

private theorem auditRowPred_walk {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {step : Nat → Node → Query Node}
    (hstep : ∀ j v, AuditRowPred evalHash P (step j v)) :
    ∀ (steps start : Nat) (v : Node), AuditRowPred evalHash P (WotsC.walk step start v steps)
  | 0, _, _ => trivial
  | n + 1, start, v =>
      auditRowPred_bind (hstep start v) (auditRowPred_walk hstep n (start + 1) _)

private theorem auditRowPred_mapM {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {f : α → Query Node}
    (hf : ∀ x, AuditRowPred evalHash P (f x)) :
    ∀ (xs : List α), AuditRowPred evalHash P (xs.mapM f)
  | [] => trivial
  | x :: xs => by
      simp only [List.mapM_cons]
      exact auditRowPred_bind (hf x) (auditRowPred_bind (auditRowPred_mapM hf xs) trivial)

private theorem auditRowPred_chains {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {secret : Nat → Query Node} {step : Nat → Nat → Node → Query Node}
    (hsec : ∀ c, AuditRowPred evalHash P (secret c))
    (hstep : ∀ c j v, AuditRowPred evalHash P (step c j v)) :
    ∀ (ds : List Nat) (c : Nat), AuditRowPred evalHash P (Oracle.chains secret step c ds)
  | [], _ => trivial
  | d :: ds, c =>
      auditRowPred_bind (hsec c)
        (auditRowPred_bind (auditRowPred_walk (hstep c) d 0 _)
          (auditRowPred_bind (auditRowPred_chains hsec hstep ds (c + 1)) trivial))

private theorem auditRowPred_endpoints {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {step : Nat → Nat → Node → Query Node}
    (hstep : ∀ c j v, AuditRowPred evalHash P (step c j v)) :
    ∀ (ds : List Nat) (vs : List Node) (c : Nat), AuditRowPred evalHash P (WotsC.endpoints step c ds vs)
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | d :: ds, v :: vs, c =>
      auditRowPred_bind (auditRowPred_walk (hstep c) (WotsC.remaining d) d v)
        (auditRowPred_bind (auditRowPred_endpoints hstep ds vs (c + 1)) trivial)

private theorem auditRowPred_tree {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {leaf : Nat → Query Node} {parent : Nat → Nat → Node → Node → Query Node}
    (hleaf : ∀ i, AuditRowPred evalHash P (leaf i))
    (hparent : ∀ h i l r, AuditRowPred evalHash P (parent h i l r)) :
    ∀ (h i : Nat), AuditRowPred evalHash P (Oracle.tree leaf parent h i)
  | 0, i => hleaf i
  | h + 1, i =>
      auditRowPred_bind (auditRowPred_tree hleaf hparent h (2 * i))
        (auditRowPred_bind (auditRowPred_tree hleaf hparent h (2 * i + 1))
          (hparent (h + 1) i _ _))

private theorem auditRowPred_path {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {leaf : Nat → Query Node} {parent : Nat → Nat → Node → Node → Query Node}
    (hleaf : ∀ i, AuditRowPred evalHash P (leaf i))
    (hparent : ∀ h i l r, AuditRowPred evalHash P (parent h i l r)) :
    ∀ (n level i : Nat), AuditRowPred evalHash P (Oracle.path leaf parent level i n)
  | 0, _, _ => trivial
  | n + 1, level, i =>
      auditRowPred_bind (auditRowPred_tree hleaf hparent level (if i % 2 = 0 then i + 1 else i - 1))
        (auditRowPred_bind (auditRowPred_path hleaf hparent n (level + 1) (i / 2)) trivial)

private theorem auditRowPred_climb {evalHash : Bytes → Digest} {P : Phase → Bytes → Prop}
    {parent : Nat → Nat → Node → Node → Query Node}
    (hparent : ∀ h i l r, AuditRowPred evalHash P (parent h i l r)) :
    ∀ (xs : List Node) (h i : Nat) (v : Node), AuditRowPred evalHash P (Oracle.climb parent h i v xs)
  | [], _, _, _ => trivial
  | x :: xs, h, i, v => by
      simp only [Oracle.climb]
      split
      · exact auditRowPred_bind (hparent (h + 1) (i / 2) v x) (auditRowPred_climb hparent xs (h + 1) (i / 2) _)
      · exact auditRowPred_bind (hparent (h + 1) (i / 2) x v) (auditRowPred_climb hparent xs (h + 1) (i / 2) _)

private theorem fxValue_subtree_inputs [HashSemantics] (k : StatefulSecretKey) :
    ∀ (n : Nat) (p : Location) (b : Nat), ¬ (k.layout.shape = .ux ∧ p.index = 1) → b < 2 →
      inputs evalHash (Oracle.fxValue (query .keygen) k (Fxmss.child p b) n) ⊆
        inputs evalHash (Oracle.fxValue (query .keygen) k p (n + 1))
  | n, p, b, hne, hb => by
      simp only [Oracle.fxValue, hne, ↓reduceIte, inputs_bind]
      have hb01 : b = 0 ∨ b = 1 := by omega
      intro a ha
      rcases hb01 with rfl | rfl
      · exact List.mem_append_left _ ha
      · exact List.mem_append_right _ (List.mem_append_left _ ha)

private theorem fxOpening_inputs_subset_fxValue [HashSemantics] (k : StatefulSecretKey)
    (target : Location) :
    ∀ (n : Nat) (p : Location),
      inputs evalHash (Oracle.fxOpening (query .signing) k target p n) ⊆
        inputs evalHash (Oracle.fxValue (query .keygen) k p n)
  | 0, _ => by simp [Oracle.fxOpening, inputs, Query.audit, pure]
  | n + 1, p => by
      simp only [Oracle.fxOpening]
      split
      · simp [inputs, Query.audit, pure]
      · next hne =>
          simp only [inputs_bind]
          intro a ha
          rcases List.mem_append.mp ha with h1 | h2
          · have hsub := fxOpening_inputs_subset_fxValue k target n
              (Fxmss.child p (target.index.testBit (target.depth - (p.depth + 1))).toNat) h1
            exact fxValue_subtree_inputs k n p _ hne
              (by cases target.index.testBit (target.depth - (p.depth + 1)) <;> simp) hsub
          · cases hres : (Oracle.fxOpening (query .signing) k target
                (Fxmss.child p (target.index.testBit (target.depth - (p.depth + 1))).toNat) n).read evalHash with
            | none =>
                rw [hres] at h2
                simp [inputs, Query.audit, pure] at h2
            | some tail =>
                rw [hres] at h2
                rw [inputs_bind] at h2
                rcases List.mem_append.mp h2 with h2' | h2'
                · rw [(fxValue_phase_indep .signing .keygen k n _).1] at h2'
                  exact fxValue_subtree_inputs k n p _ hne
                    (by cases !(target.index.testBit (target.depth - (p.depth + 1))) <;> simp) h2'
                · simp [inputs, Query.audit, pure] at h2'

private theorem privateRowSpec_of_sfAddressed (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (p : Position) (role : StatefulRole) (payload : Bytes)
    (hinKey : paddedSeed k.publicKey.seed ++ addressBytes p role ++ payload ∈ keyTrace.map Entry.input) :
    PrivateRowSpec k keyTrace evalHash (paddedSeed k.publicKey.seed ++ addressBytes p role ++ payload) := by
  have htag16 : role.fields.tag = 16 ∨ role.fields.tag = 17 ∨ role.fields.tag = 18 ∨
      role.fields.tag = 21 ∨ role.fields.tag = 22 := by
    cases role <;> simp [StatefulRole.fields]
  intro _
  exact ⟨fun _ _ _ _ => hinKey,
    fun _ _ _ _ _ _ => hinKey,
    fun _ _ eq => by rw [List.append_assoc] at eq; exact False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq.symm)),
    fun _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
      simp only [addressBytes, statelessAddressBytes, packAddress_tag, StatelessRole.fields]
      rcases htag16 with h | h | h | h | h <;> simp [h]) eq),
    fun _ _ _ _ _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
      simp only [addressBytes, statelessAddressBytes, packAddress_tag, StatelessRole.fields]
      rcases htag16 with h | h | h | h | h <;> simp [h]) eq),
    fun _ _ _ _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
      simp only [addressBytes, statelessAddressBytes, packAddress_tag, StatelessRole.fields]
      rcases htag16 with h | h | h | h | h <;> simp [h]) eq)⟩

private theorem sfLeaf_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (role : Phase) (loc : Location)
    (hgen : inputs evalHash (Oracle.sfLeaf (query role) k loc) ⊆ keyTrace.map Entry.input) :
    AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (Oracle.sfLeaf (query role) k loc) := by
  unfold Oracle.sfLeaf
  apply auditRowPred_bind
  · apply auditRowPred_mapM
    intro c
    apply auditRowPred_bind
    · unfold Oracle.sfSecret
      exact ⟨fun _ => privateRowSpec_of_addressed_other k keyTrace evalHash hgood.1 _ _ rfl
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields]), trivial⟩
    · apply auditRowPred_walk
      intro j v
      unfold Oracle.sfStep chainHash
      exact ⟨fun _ => privateRowSpec_of_addressed_other k keyTrace evalHash hgood.1 _ _ rfl
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields]), trivial⟩
  · change AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (truncate16 <$> query role (paddedSeed k.publicKey.seed ++ addressBytes loc.position .wotsPk ++ _))
    exact ⟨fun _ => privateRowSpec_of_sfAddressed k keyTrace evalHash hgood loc.position .wotsPk _
      (hgen (by unfold Oracle.sfLeaf; rw [inputs_bind, inputs_map]; apply List.mem_append_right; simp [inputs, Query.audit, query])), trivial⟩

private theorem fxValue_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (role : Phase) :
    ∀ (n : Nat) (p : Location),
      inputs evalHash (Oracle.fxValue (query role) k p n) ⊆ keyTrace.map Entry.input →
      AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
        (Oracle.fxValue (query role) k p n)
  | 0, p, hgen => sfLeaf_row_spec k keyTrace evalHash hgood role p hgen
  | n + 1, p, hgen => by
      simp only [Oracle.fxValue]
      split
      · next hcond =>
          have hgen' : inputs evalHash (Oracle.sfLeaf (query role) k p) ⊆ keyTrace.map Entry.input := by
            intro a ha; apply hgen; simp only [Oracle.fxValue, hcond, ↓reduceIte]; exact ha
          exact sfLeaf_row_spec k keyTrace evalHash hgood role p hgen'
      · next hcond =>
          have hgen' : inputs evalHash (Oracle.fxValue (query role) k (Fxmss.child p 0) n) ++
                inputs evalHash (Oracle.fxValue (query role) k (Fxmss.child p 1) n) ++
                inputs evalHash (parentHash (query role) k.publicKey.seed p.position
                  ((Oracle.fxValue (query role) k (Fxmss.child p 0) n).read evalHash)
                  ((Oracle.fxValue (query role) k (Fxmss.child p 1) n).read evalHash)) ⊆
                keyTrace.map Entry.input := by
              intro a ha; apply hgen
              simp only [Oracle.fxValue, hcond, Bool.false_eq_true, ↓reduceIte, inputs_bind, List.append_assoc]
              simpa [List.append_assoc] using ha
          apply auditRowPred_bind (fxValue_row_spec k keyTrace evalHash hgood role n (Fxmss.child p 0)
            (fun a ha => hgen' (List.mem_append_left _ (List.mem_append_left _ ha))))
          apply auditRowPred_bind (fxValue_row_spec k keyTrace evalHash hgood role n (Fxmss.child p 1)
            (fun a ha => hgen' (List.mem_append_left _ (List.mem_append_right _ ha))))
          change AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
            (truncate16 <$> query role _)
          have hp : paddedSeed k.publicKey.seed ++ addressBytes p.position .tree ++
              (((Oracle.fxValue (query role) k (Fxmss.child p 0) n).read evalHash).val ++
               ((Oracle.fxValue (query role) k (Fxmss.child p 1) n).read evalHash).val) ∈
              inputs evalHash (parentHash (query role) k.publicKey.seed p.position
                ((Oracle.fxValue (query role) k (Fxmss.child p 0) n).read evalHash)
                ((Oracle.fxValue (query role) k (Fxmss.child p 1) n).read evalHash)) := by
            change _ ∈ inputs evalHash (truncate16 <$> query role _)
            rw [inputs_map]
            simp [inputs, Query.audit, query]
          exact ⟨fun _ => privateRowSpec_of_sfAddressed k keyTrace evalHash hgood p.position .tree _
            (hgen' (List.mem_append_right _ hp)), trivial⟩

private theorem fxOpening_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (target : Location) :
    ∀ (n : Nat) (p : Location),
      inputs evalHash (Oracle.fxValue (query .keygen) k p n) ⊆ keyTrace.map Entry.input →
      AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
        (Oracle.fxOpening (query .signing) k target p n)
  | 0, _, _ => trivial
  | n + 1, p, hpSub => by
      letI : HashSemantics := ⟨evalHash⟩
      simp only [Oracle.fxOpening]
      split
      · trivial
      · next hne =>
          apply auditRowPred_bind
          · exact fxOpening_row_spec k keyTrace evalHash hgood target n
              (Fxmss.child p (target.index.testBit (target.depth - (p.depth + 1))).toNat)
              (fun a ha => hpSub (fxValue_subtree_inputs k n p _ hne
                (by cases target.index.testBit (target.depth - (p.depth + 1)) <;> simp) ha))
          · cases (Oracle.fxOpening (query .signing) k target
                (Fxmss.child p (target.index.testBit (target.depth - (p.depth + 1))).toNat) n).read evalHash with
            | none => trivial
            | some tail =>
                apply auditRowPred_bind
                · exact fxValue_row_spec k keyTrace evalHash hgood .signing n
                    (Fxmss.child p (!(target.index.testBit (target.depth - (p.depth + 1)))).toNat)
                    (fun a ha => by
                      change a ∈ inputs Shrincs.evalHash (Oracle.fxValue (query .signing) k _ n) at ha
                      rw [(fxValue_phase_indep .signing .keygen k n _).1] at ha
                      exact hpSub (fxValue_subtree_inputs k n p _ hne
                        (by cases !(target.index.testBit (target.depth - (p.depth + 1))) <;> simp) ha))
                · trivial

private theorem rSeed_root_tail {r1 r2 seed root1 root2 : Node} {tail1 tail2 : Bytes}
    (h : r1.val ++ seed.val ++ root1.val ++ tail1 = r2.val ++ seed.val ++ root2.val ++ tail2) :
    r1 = r2 ∧ root1 = root2 ∧ tail1 = tail2 := by
  obtain ⟨hr, hrest⟩ := rSeed_split_tail (by simpa [List.append_assoc] using h)
  have hrt := congrArg (List.take 16) hrest
  rw [List.take_left' (by simp [root1.property]),
    List.take_left' (by simp [root2.property])] at hrt
  have h2 : root1 = root2 := Subtype.ext hrt
  subst h2
  exact ⟨hr, rfl, List.append_cancel_left hrest⟩

private theorem position_bytes_split {p1 p2 : Position} {b1 b2 : Bytes}
    (h : p1.bytes ++ b1 = p2.bytes ++ b2) :
    p1 = p2 ∧ b1 = b2 := by
  have hp1 : p1.bytes.length = 9 := by simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes]
  have hp2 : p2.bytes.length = 9 := by simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes]
  have htake := congrArg (List.take 9) h
  rw [List.take_left' hp1, List.take_left' hp2] at htake
  have hdrop := congrArg (List.drop 9) h
  rw [List.drop_left' hp1, List.drop_left' hp2] at hdrop
  refine ⟨position_inj p1 p2 htake, hdrop⟩

private theorem sfSign_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (hgen : inputs evalHash (Oracle.fxValue (query .keygen) k Fxmss.root k.layout.depth) ⊆
      keyTrace.map Entry.input)
    (hle : k.layout.depth ≤ 255) (loc : Location) (f : Bytes) (hf : 18 ≤ f.length) :
    AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (Oracle.sfSign (query .signing) k loc f) := by
  unfold Oracle.sfSign
  apply auditRowPred_bind (hmac_row_spec k keyTrace evalHash hgood .signing k.skPrf 255 (Or.inr rfl) _)
  let r := (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
    (k.publicKey.seed.val ++ loc.position.bytes ++ f)).read evalHash
  apply auditRowPred_bind
  · unfold messageHash
    change AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (query .signing (r.val ++ k.publicKey.seed.val ++ k.publicKey.sfRoot.val ++ loc.position.bytes ++ f) >>=
        fun inner => query .signing (r.val ++ k.publicKey.seed.val ++ inner.val ++ loc.position.bytes))
    apply auditRowPred_bind
    · refine ⟨fun _ _ => ?_, trivial⟩
      refine ⟨fun _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq)),
        fun _ _ _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq)),
        fun r' tail' eq => ?_,
        fun _ _ _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq)),
        fun _ _ _ _ _ _ _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq)),
        fun _ _ _ _ _ _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq))⟩
      obtain ⟨hr', htail⟩ := rSeed_split_tail (by simpa [List.append_assoc] using eq)
      subst hr'
      exact Or.inl ⟨loc.position, f, r, hf, by simpa [List.append_assoc] using htail.symm, rfl, rfl⟩
    · refine ⟨fun _ _ => ?_, trivial⟩
      refine ⟨fun _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq)),
        fun _ _ _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq)),
        fun r' tail' eq => ?_,
        fun _ _ _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq)),
        fun _ _ _ _ _ _ _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq)),
        fun _ _ _ _ _ _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq))⟩
      obtain ⟨hr', htail⟩ := rSeed_split_tail (by simpa [List.append_assoc] using eq)
      subst hr'
      exact Or.inr (Or.inl ⟨_, loc.position, f, r, hf, by simpa [List.append_assoc, Shared.read_query] using htail.symm, rfl, rfl, rfl⟩)
  · have hgrind : ∀ (n start : Nat),
        AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
          (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) k.publicKey.seed loc.position
            ((messageHash (query .signing) r k.publicKey.seed k.publicKey.sfRoot loc.position f).read evalHash) j)
            start n) := by
      intro n
      induction n with
      | zero => intro _; trivial
      | succ m ih =>
          intro start
          simp only [Oracle.grind]
          apply auditRowPred_bind
          · unfold grindHash
            exact ⟨fun _ => privateRowSpec_of_controlOrRoot k keyTrace evalHash
              (Or.inl ⟨loc.position, _, start.toUInt16, rfl⟩), trivial⟩
          · cases (wotsDigits <$> grindHash (query .signing) k.publicKey.seed loc.position
                ((messageHash (query .signing) r k.publicKey.seed k.publicKey.sfRoot loc.position f).read evalHash)
                start.toUInt16).read evalHash with
            | some _ => trivial
            | none => exact ih (start + 1)
    apply auditRowPred_bind (hgrind 65536 0)
    cases (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) k.publicKey.seed loc.position
        ((messageHash (query .signing) r k.publicKey.seed k.publicKey.sfRoot loc.position f).read evalHash) j)
        0 65536).read evalHash with
    | none => trivial
    | some pair =>
        apply auditRowPred_bind (fxOpening_row_spec k keyTrace evalHash hgood loc k.layout.depth Fxmss.root hgen)
        cases (Oracle.fxOpening (query .signing) k loc Fxmss.root k.layout.depth).read evalHash with
        | none => trivial
        | some _ =>
            apply auditRowPred_bind
            · apply auditRowPred_chains
              · intro c
                unfold Oracle.sfSecret
                exact ⟨fun _ => privateRowSpec_of_addressed_other k keyTrace evalHash hgood.1 _ _ rfl
                  (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
                  (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
                  (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
                  (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
                  (by simp [addressBytes, packAddress_tag, StatefulRole.fields]), trivial⟩
              · intro c j v
                unfold Oracle.sfStep chainHash
                exact ⟨fun _ => privateRowSpec_of_addressed_other k keyTrace evalHash hgood.1 _ _ rfl
                  (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
                  (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
                  (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
                  (by simp [addressBytes, packAddress_tag, StatefulRole.fields])
                  (by simp [addressBytes, packAddress_tag, StatefulRole.fields]), trivial⟩
            · trivial

theorem statelessAddressBytes_injective {p1 p2 : Position} {r1 r2 : StatelessRole}
    (h : statelessAddressBytes p1 r1 = statelessAddressBytes p2 r2) :
    p1 = p2 ∧ r1.fields.tag = r2.fields.tag ∧ r1.fields.w1 = r2.fields.w1 ∧
      r1.fields.w2 = r2.fields.w2 ∧ r1.fields.w3 = r2.fields.w3 := by
  obtain ⟨hp, hr⟩ := statelessAddress_injective h
  have htag : r1.fields.tag = r2.fields.tag := by subst hr; rfl
  have hw1 : r1.fields.w1 = r2.fields.w1 := by subst hr; rfl
  have hw2 : r1.fields.w2 = r2.fields.w2 := by subst hr; rfl
  have hw3 : r1.fields.w3 = r2.fields.w3 := by subst hr; rfl
  exact ⟨hp, htag, hw1, hw2, hw3⟩

private theorem slLeaf_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (role : Phase) (p : Position) (i : Nat) (hi : i < 2 ^ 32) :
    AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (Oracle.slLeaf (query role) k.publicKey.seed k.skSeed p i) := by
  unfold Oracle.slLeaf
  apply auditRowPred_bind
  · apply auditRowPred_mapM
    intro c
    apply auditRowPred_bind
    · unfold Oracle.slSecret Oracle.tweak
      exact ⟨fun _ => privateRowSpec_of_addressed_other k keyTrace evalHash hgood.1 _ _ rfl
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩
    · apply auditRowPred_walk
      intro j v
      unfold Oracle.slStep Oracle.tweak
      exact ⟨fun _ => privateRowSpec_of_addressed_other k keyTrace evalHash hgood.1 _ _ rfl
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩
  · unfold Oracle.tweak
    refine ⟨fun _ _ => ?_, trivial⟩
    refine ⟨fun _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
        simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq),
      fun _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
        simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq),
      fun _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq.symm)),
      fun p' kp' pl' hkp' _ eq => ?_,
      fun _ _ _ _ _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
        simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq),
      fun _ _ _ _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
        simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)⟩
    · obtain ⟨ha, hpl⟩ := addr_eq_extract rfl rfl eq
      obtain ⟨rfl, _, hw1, _, _⟩ := statelessAddressBytes_injective ha
      simp only [StatelessRole.fields] at hw1
      have hkp : i = kp' := by
        have := congrArg UInt32.toNat hw1
        simp only [UInt32.toNat_ofNat'] at this
        rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hkp'] at this
        exact this
      rw [← hkp]
      have hmapRead : ∀ (r : Phase) (xs : List Nat),
          (xs.mapM (fun c => Oracle.slSecret (query r) k.publicKey.seed k.skSeed ⟨p, i⟩ c >>= fun s =>
            WotsC.walk (Oracle.slStep (query r) k.publicKey.seed ⟨p, i⟩ c) 0 s 15)).read evalHash =
          xs.map (fun c => (Oracle.slSecret (query r) k.publicKey.seed k.skSeed ⟨p, i⟩ c >>= fun s =>
            WotsC.walk (Oracle.slStep (query r) k.publicKey.seed ⟨p, i⟩ c) 0 s 15).read evalHash) := by
        intro r xs; induction xs with
        | nil => rfl
        | cons x xs ihx =>
            simp only [List.mapM_cons, List.map_cons, Shared.read_bind, Pure.pure, Query.read, ihx]
      have hmapIndep : ∀ (xs : List Nat),
          xs.map (fun c => (Oracle.slSecret (query role) k.publicKey.seed k.skSeed ⟨p, i⟩ c >>= fun s =>
            WotsC.walk (Oracle.slStep (query role) k.publicKey.seed ⟨p, i⟩ c) 0 s 15).read evalHash) =
          xs.map (fun c => (Oracle.slSecret (query .signing) k.publicKey.seed k.skSeed ⟨p, i⟩ c >>= fun s =>
            WotsC.walk (Oracle.slStep (query .signing) k.publicKey.seed ⟨p, i⟩ c) 0 s 15).read evalHash) := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ihx =>
            simp only [List.map_cons, ihx]
            congr 1
      rw [← hpl, hmapRead role, hmapIndep, ← hmapRead .signing]

private theorem slParent_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (role : Phase) (p : Position) (h j : Nat) (hle : h ≤ Params.xmssHeight)
    (hj : j < 2 ^ 32) (l r : Node)
    (hr : 0 < h → h < Params.xmssHeight →
      r = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
        (Oracle.slParent (query .signing) k.publicKey.seed p) (h - 1) (2 * j + 1)).read evalHash) :
    AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (Oracle.slParent (query role) k.publicKey.seed p h j l r) := by
  unfold Oracle.slParent Oracle.tweak
  refine ⟨fun _ _ => ?_, trivial⟩
  refine ⟨fun _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
      simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq),
    fun _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
      simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq),
    fun _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq.symm)),
    fun _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
      simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq),
    fun _ _ _ _ _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
      simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq),
    fun p' h' j' l' r' hp' hlt' hj' eq => ?_⟩
  obtain ⟨ha, hpl⟩ := addr_eq_extract rfl rfl eq
  obtain ⟨rfl, _, _, hw2, hw3⟩ := statelessAddressBytes_injective ha
  simp only [StatelessRole.fields] at hw2 hw3
  have h16 := congrArg (List.drop 16) hpl
  rw [List.drop_left' (by simp [l.property]), List.drop_left' (by simp [l'.property])] at h16
  have hrEq : r = r' := Subtype.ext h16
  have hh : h = h' := by
    have := congrArg UInt32.toNat hw2
    simp only [UInt32.toNat_ofNat', Params.xmssHeight] at this hle hlt'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  subst hh
  have hjEq : j = j' := by
    have := congrArg UInt32.toNat hw3
    simp only [UInt32.toNat_ofNat'] at this
    rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at this
    exact this
  subst hjEq
  rw [← hrEq]
  exact hr hp' hlt'

private theorem slTree_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (role : Phase) (p : Position) :
    ∀ (h i : Nat), h ≤ Params.xmssHeight → i < 2 ^ (Params.xmssHeight - h) →
      AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
        (Oracle.tree (Oracle.slLeaf (query role) k.publicKey.seed k.skSeed p)
          (Oracle.slParent (query role) k.publicKey.seed p) h i)
  | 0, i, _, hi =>
      slLeaf_row_spec k keyTrace evalHash hgood role p i (by simp [Params.xmssHeight] at hi; omega)
  | h + 1, i, hle, hi => by
      simp only [Oracle.tree]
      have hi20 : 2 * i < 2 ^ (Params.xmssHeight - h) := by
        have hpow : 2 ^ (Params.xmssHeight - h) = 2 * 2 ^ (Params.xmssHeight - (h + 1)) := by
          rw [← Nat.pow_succ']; congr 1; omega
        omega
      have hi21 : 2 * i + 1 < 2 ^ (Params.xmssHeight - h) := by
        have hpow : 2 ^ (Params.xmssHeight - h) = 2 * 2 ^ (Params.xmssHeight - (h + 1)) := by
          rw [← Nat.pow_succ']; congr 1; omega
        omega
      apply auditRowPred_bind (slTree_row_spec k keyTrace evalHash hgood role p h (2 * i) (by omega) hi20)
      apply auditRowPred_bind (slTree_row_spec k keyTrace evalHash hgood role p h (2 * i + 1) (by omega) hi21)
      apply slParent_row_spec k keyTrace evalHash hgood role p (h + 1) i hle
        (by have : 2 ^ (Params.xmssHeight - (h + 1)) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by simp [Params.xmssHeight]; omega); omega)
      intro _ _
      simp only [Nat.add_sub_cancel]
      have htreeIndep : ∀ (h' i' : Nat),
          (Oracle.tree (Oracle.slLeaf (query role) k.publicKey.seed k.skSeed p)
            (Oracle.slParent (query role) k.publicKey.seed p) h' i').read evalHash =
          (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
            (Oracle.slParent (query .signing) k.publicKey.seed p) h' i').read evalHash := by
        have hleafIndep : ∀ i',
            (Oracle.slLeaf (query role) k.publicKey.seed k.skSeed p i').read evalHash =
            (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p i').read evalHash := by
          intro i'
          unfold Oracle.slLeaf
          simp only [Shared.read_bind]
          have hmap : ∀ (xs : List Nat),
              (xs.mapM (fun c => Oracle.slSecret (query role) k.publicKey.seed k.skSeed ⟨p, i'⟩ c >>= fun s =>
                WotsC.walk (Oracle.slStep (query role) k.publicKey.seed ⟨p, i'⟩ c) 0 s 15)).read evalHash =
              (xs.mapM (fun c => Oracle.slSecret (query .signing) k.publicKey.seed k.skSeed ⟨p, i'⟩ c >>= fun s =>
                WotsC.walk (Oracle.slStep (query .signing) k.publicKey.seed ⟨p, i'⟩ c) 0 s 15)).read evalHash := by
            intro xs
            induction xs with
            | nil => rfl
            | cons x xs ihx =>
                simp only [List.mapM_cons, Shared.read_bind, ihx]
                have hsec : (Oracle.slSecret (query role) k.publicKey.seed k.skSeed ⟨p, i'⟩ x).read evalHash =
                    (Oracle.slSecret (query .signing) k.publicKey.seed k.skSeed ⟨p, i'⟩ x).read evalHash := rfl
                have hw : ∀ (n j : Nat) (v : Node),
                    (WotsC.walk (Oracle.slStep (query role) k.publicKey.seed ⟨p, i'⟩ x) j v n).read evalHash =
                    (WotsC.walk (Oracle.slStep (query .signing) k.publicKey.seed ⟨p, i'⟩ x) j v n).read evalHash := by
                  intro n
                  induction n with
                  | zero => intro _ _; rfl
                  | succ m ihm => intro j v; simp only [WotsC.walk, Shared.read_bind]; exact ihm (j + 1) _
                rw [hsec, hw 15 0 _]
          rw [hmap (List.range 35)]
          rfl
        intro h'
        induction h' with
        | zero => intro i'; exact hleafIndep i'
        | succ m ihm =>
            intro i'
            simp only [Oracle.tree, Shared.read_bind, ihm (2 * i'), ihm (2 * i' + 1)]
            rfl
      exact htreeIndep h (2 * i + 1)

private theorem forsLeafQ_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (role : Phase) (s : Stateless.Site) (j : Nat) :
    AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (forsLeafQ role k.publicKey.seed k.skSeed s j) := by
  unfold forsLeafQ Oracle.forsHash Oracle.tweak
  apply auditRowPred_bind
  · exact ⟨fun _ => privateRowSpec_of_addressed_other k keyTrace evalHash hgood.1 _ _ rfl
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩
  · refine ⟨fun _ _ => ?_, trivial⟩
    refine ⟨fun _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
        simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq),
      fun _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
        simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq),
      fun _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq.symm)),
      fun _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
        simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq),
      fun s' h' i' l' r' hp' _ _ _ eq => ?_,
      fun _ _ _ _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
        simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)⟩
    · have hlen16 : ∀ (x : Node), x.val.length = 16 := fun x => x.property
      exact False.elim (addr_payload_len_ne rfl rfl (by
        simp [hlen16, l'.property, r'.property]) eq)

private theorem forsParent_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (role : Phase) (s : Stateless.Site) (hs : s.keypair < 2 ^ 32)
    (h i : Nat) (hle : h ≤ Params.forsHeight) (hi2 : 2 * i < 2 ^ 32) (l r : Node)
    (hr : 0 < h → h ≤ Params.forsHeight →
      r = (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed s)
        (Oracle.forsParent (query .signing) k.publicKey.seed s) (h - 1) (2 * i + 1)).read evalHash) :
    AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (Oracle.forsParent (query role) k.publicKey.seed s h i l r) := by
  unfold Oracle.forsParent Oracle.forsHash Oracle.tweak
  refine ⟨fun _ _ => ?_, trivial⟩
  refine ⟨fun _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
      simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq),
    fun _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
      simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq),
    fun _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq.symm)),
    fun _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
      simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq),
    fun s' h' i' l' r' hp' hle' hkp' hi' eq => ?_,
    fun _ _ _ _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
      simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)⟩
  obtain ⟨ha, hpl⟩ := addr_eq_extract rfl rfl eq
  obtain ⟨hpos, _, hw1, hw2, hw3⟩ := statelessAddressBytes_injective ha
  simp only [StatelessRole.fields] at hw1 hw2 hw3
  have h16 := congrArg (List.drop 16) hpl
  rw [List.drop_left' (by simp [l.property]), List.drop_left' (by simp [l'.property])] at h16
  have hrEq : r = r' := Subtype.ext h16
  have hh : h = h' := by
    have := congrArg UInt32.toNat hw2
    simp only [UInt32.toNat_ofNat', Params.forsHeight] at this hle hle'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  subst hh
  have hi : i < 2 ^ 32 := by omega
  have hiEq : i = i' := by
    have := congrArg UInt32.toNat hw3
    simp only [UInt32.toNat_ofNat'] at this
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at this
    exact this
  subst hiEq
  have hkpEq : s.keypair = s'.keypair := by
    have := congrArg UInt32.toNat hw1
    simp only [UInt32.toNat_ofNat'] at this
    rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hkp'] at this
    exact this
  have hsEq : s = s' := by cases s; cases s'; simp_all
  subst hsEq
  rw [← hrEq]
  exact ⟨hle, hi2, hr hp' hle⟩

private theorem forsTree_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (s : Stateless.Site) (hs : s.keypair < 2 ^ 32) :
    ∀ (h i : Nat), h ≤ Params.forsHeight → i < 2 ^ (32 - h) →
      AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
        (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed s)
          (Oracle.forsParent (query .signing) k.publicKey.seed s) h i)
  | 0, i, _, _ => forsLeafQ_row_spec k keyTrace evalHash hgood .signing s i
  | h + 1, i, hle, hi => by
      simp only [Oracle.tree]
      have hpow : 2 ^ (32 - h) = 2 * 2 ^ (32 - (h + 1)) := by
        rw [← Nat.pow_succ']; congr 1; simp only [Params.forsHeight] at hle; omega
      have hi20 : 2 * i < 2 ^ (32 - h) := by omega
      have hi21 : 2 * i + 1 < 2 ^ (32 - h) := by omega
      apply auditRowPred_bind (forsTree_row_spec k keyTrace evalHash hgood s hs h (2 * i) (by omega) hi20)
      apply auditRowPred_bind (forsTree_row_spec k keyTrace evalHash hgood s hs h (2 * i + 1) (by omega) hi21)
      apply forsParent_row_spec k keyTrace evalHash hgood .signing s hs (h + 1) i hle
        (Nat.lt_of_lt_of_le hi20 (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
      intro _ _
      rfl

private theorem forsOpen_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (s : Stateless.Site) (hs : s.keypair < 2 ^ 32)
    (i : Nat) (hi : i < 2 ^ 17) :
    AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed s i) := by
  unfold Oracle.forsOpen
  apply auditRowPred_bind
  · unfold Oracle.tweak
    exact ⟨fun _ => privateRowSpec_of_addressed_other k keyTrace evalHash hgood.1 _ _ rfl
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩
  · have hpath : ∀ (n level j : Nat), level + n ≤ Params.forsHeight →
        j < 2 ^ 17 →
        AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
          (Oracle.path (forsLeafQ .signing k.publicKey.seed k.skSeed s)
            (Oracle.forsParent (query .signing) k.publicKey.seed s) level j n) := by
      intro n
      induction n with
      | zero => intro _ _ _ _; trivial
      | succ m ihm =>
          intro level j hle hj
          simp only [Oracle.path]
          have hjLt : (if j % 2 = 0 then j + 1 else j - 1) < 2 ^ (32 - level) := by
            have hle32 : 2 ^ 17 ≤ 2 ^ (32 - level) :=
              Nat.pow_le_pow_right (by omega) (by simp only [Params.forsHeight] at hle; omega)
            split <;> omega
          apply auditRowPred_bind (forsTree_row_spec k keyTrace evalHash hgood s hs level _ (by omega) hjLt)
          apply auditRowPred_bind (ihm (level + 1) (j / 2) (by omega) (by omega))
          trivial
    apply auditRowPred_bind (hpath Params.forsHeight 0 i (by omega) hi)
    trivial

private theorem recoverForest_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (sel : Selection) (hs : sel.bottom.keypair < 2 ^ 32) (sig : List Node)
    (hsig : ∀ idx ∈ sel.indices, idx < 2 ^ 17)
    (hmatch : ∀ (m : Nat) (hm : m < sel.indices.length),
      ∃ (hv0 : m * (Params.forsHeight + 1) < sig.length),
        sig[m * (Params.forsHeight + 1)]'hv0 =
          (Oracle.tweak (query .signing) k.publicKey.seed sel.bottom.position
            (.forsPrf sel.bottom.keypair.toUInt32 (sel.indices[m]'hm).toUInt32) k.skSeed.val).read evalHash ∧
        ∀ h (hh : h < Params.forsHeight),
          ∃ (hbh : m * (Params.forsHeight + 1) + 1 + h < sig.length),
            sig[m * (Params.forsHeight + 1) + 1 + h]'hbh =
              (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed sel.bottom)
                (Oracle.forsParent (query .signing) k.publicKey.seed sel.bottom) h
                (if (sel.indices[m]'hm / 2 ^ h) % 2 = 0 then sel.indices[m]'hm / 2 ^ h + 1 else sel.indices[m]'hm / 2 ^ h - 1)).read evalHash) :
    AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (Oracle.recoverForest (query .signing) k.publicKey.seed sel sig) := by
  have hclimb : ∀ (xs : List Node) (h i : Nat) (v : Node),
      h + xs.length ≤ Params.forsHeight →
      i < 2 ^ 17 →
      v = (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed sel.bottom)
        (Oracle.forsParent (query .signing) k.publicKey.seed sel.bottom) h i).read evalHash →
      (∀ d (hd : d < xs.length), xs[d]'hd =
        (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed sel.bottom)
          (Oracle.forsParent (query .signing) k.publicKey.seed sel.bottom) (h + d)
          (if (i / 2 ^ d) % 2 = 0 then i / 2 ^ d + 1 else i / 2 ^ d - 1)).read evalHash) →
      AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
        (Oracle.climb (Oracle.forsParent (query .signing) k.publicKey.seed sel.bottom) h i v xs) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ _ _ _; trivial
    | cons x xs ih =>
        intro h i v hlen hi hv hxs
        simp only [Oracle.climb]
        have hx0 : x = (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed sel.bottom)
            (Oracle.forsParent (query .signing) k.publicKey.seed sel.bottom) h
            (if i % 2 = 0 then i + 1 else i - 1)).read evalHash := by
          have h0 := hxs 0 (by simp)
          simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero] at h0
          exact h0
        have hrec : ∀ d (hd : d < xs.length), xs[d]'hd =
            (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed sel.bottom)
              (Oracle.forsParent (query .signing) k.publicKey.seed sel.bottom) ((h + 1) + d)
              (if ((i / 2) / 2 ^ d) % 2 = 0 then (i / 2) / 2 ^ d + 1 else (i / 2) / 2 ^ d - 1)).read evalHash := by
          intro d hd
          have h1 := hxs (d + 1) (by simp; omega)
          have hidx : (x :: xs)[d + 1]'(by simp; omega) = xs[d]'hd := rfl
          have hadd : h + (d + 1) = (h + 1) + d := by omega
          have hpow : i / 2 ^ (d + 1) = (i / 2) / 2 ^ d := by
            rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          rw [← hidx, h1, hadd, hpow]
        have hlen' : h + 1 + xs.length ≤ 13 := by
          simp only [Params.forsHeight, List.length_cons] at hlen; omega
        have hi2 : i / 2 < 2 ^ 17 := by omega
        have hi32 : 2 * (i / 2) < 2 ^ 32 := by omega
        split
        · next heven =>
            have h2i : 2 * (i / 2) = i := by omega
            have h2ip1 : 2 * (i / 2) + 1 = i + 1 := by omega
            have hx1 : x = (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed sel.bottom)
                (Oracle.forsParent (query .signing) k.publicKey.seed sel.bottom) h (2 * (i / 2) + 1)).read evalHash := by
              simp only [heven, ↓reduceIte] at hx0; rwa [h2ip1]
            have hx1' : x = (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed sel.bottom)
                (Oracle.forsParent (query .signing) k.publicKey.seed sel.bottom) h (i + 1)).read evalHash := by
              simpa [h2ip1] using hx1
            apply auditRowPred_bind
            · exact forsParent_row_spec k keyTrace evalHash hgood .signing sel.bottom hs (h + 1) (i / 2)
                (by simp only [Params.forsHeight]; omega) hi32 v x (fun _ _ => by simp [hx1])
            · apply ih (h + 1) (i / 2) _ (by simp only [Params.forsHeight]; omega) hi2 _ hrec
              simp only [Oracle.tree, Shared.read_bind, h2i, ← hv, ← hx1']
        · next hodd =>
            have h2i : 2 * (i / 2) = i - 1 := by omega
            have h2ip1 : 2 * (i / 2) + 1 = i := by omega
            have hv1 : v = (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed sel.bottom)
                (Oracle.forsParent (query .signing) k.publicKey.seed sel.bottom) h (2 * (i / 2) + 1)).read evalHash := by
              rwa [h2ip1]
            have hx1 : x = (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed sel.bottom)
                (Oracle.forsParent (query .signing) k.publicKey.seed sel.bottom) h (2 * (i / 2))).read evalHash := by
              simp only [hodd, ↓reduceIte] at hx0; rwa [h2i]
            apply auditRowPred_bind
            · exact forsParent_row_spec k keyTrace evalHash hgood .signing sel.bottom hs (h + 1) (i / 2)
                (by simp only [Params.forsHeight]; omega) hi32 x v (fun _ _ => by simp [hv1])
            · apply ih (h + 1) (i / 2) _ (by simp only [Params.forsHeight]; omega) hi2 _ hrec
              simp only [Oracle.tree, Shared.read_bind, ← hx1, ← hv1]
  have hforest : ∀ (is : List Nat) (vs : List Node),
      (∀ idx ∈ is, idx < 2 ^ 17) →
      (∀ (m : Nat) (hm : m < is.length),
        ∃ (hv0 : m * (Params.forsHeight + 1) < vs.length),
          vs[m * (Params.forsHeight + 1)]'hv0 =
            (Oracle.tweak (query .signing) k.publicKey.seed sel.bottom.position
              (.forsPrf sel.bottom.keypair.toUInt32 (is[m]'hm).toUInt32) k.skSeed.val).read evalHash ∧
          ∀ h (hh : h < Params.forsHeight),
            ∃ (hbh : m * (Params.forsHeight + 1) + 1 + h < vs.length),
              vs[m * (Params.forsHeight + 1) + 1 + h]'hbh =
                (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed sel.bottom)
                  (Oracle.forsParent (query .signing) k.publicKey.seed sel.bottom) h
                  (if (is[m]'hm / 2 ^ h) % 2 = 0 then is[m]'hm / 2 ^ h + 1 else is[m]'hm / 2 ^ h - 1)).read evalHash) →
      AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
        (Oracle.forest (query .signing) k.publicKey.seed sel.bottom is vs) := by
    intro is
    induction is with
    | nil => intro _ _ _; trivial
    | cons idx rest ih =>
        intro vs his hvs
        cases vs with
        | nil =>
            obtain ⟨hv0, _⟩ := hvs 0 (Nat.succ_pos _)
            simp at hv0
        | cons v0 vs' =>
            simp only [Oracle.forest]
            apply auditRowPred_bind
            · unfold Oracle.forsHash Oracle.tweak
              refine ⟨fun _ _ => ?_, trivial⟩
              refine ⟨fun _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
                  simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq),
                fun _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
                  simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq),
                fun _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq.symm)),
                fun _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
                  simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq),
                fun s' h' i' l' r' _ _ _ _ eq => False.elim (addr_payload_len_ne rfl rfl (by
                  simp [v0.property, l'.property, r'.property]) eq),
                fun _ _ _ _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
                  simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)⟩
            · obtain ⟨hv0, hv0Eq, hauth⟩ := hvs 0 (Nat.succ_pos _)
              have hv0' : v0 = (Oracle.tweak (query .signing) k.publicKey.seed sel.bottom.position
                  (.forsPrf sel.bottom.keypair.toUInt32 idx.toUInt32) k.skSeed.val).read evalHash := by
                simpa using hv0Eq
              apply auditRowPred_bind
              · apply hclimb (vs'.take Params.forsHeight) 0 idx _
                  (by have := List.length_take_le Params.forsHeight vs'; simp only [Params.forsHeight] at *; omega)
                  (his idx List.mem_cons_self)
                · simp only [Nat.pow_zero, Nat.div_one, Oracle.tree, forsLeafQ, Shared.read_bind, ← hv0']
                · intro d hd
                  have hd' : d < Params.forsHeight := by
                    have := List.length_take_le Params.forsHeight vs'; simp only [Params.forsHeight] at *; omega
                  obtain ⟨hbh, hbhEq⟩ := hauth d hd'
                  rw [List.getElem_take]
                  have hidx : (v0 :: vs')[0 * (Params.forsHeight + 1) + 1 + d]'hbh = vs'[d]'(by simp at hbh; omega) := by
                    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_comm 1 d, List.getElem_cons_succ]
                  rw [← hidx, hbhEq]
                  simp only [Nat.zero_add, List.getElem_cons_zero]
              · apply auditRowPred_bind (ih (vs'.drop Params.forsHeight) (fun x hx => his x (List.mem_cons_of_mem _ hx)) (fun m hm => by
                  obtain ⟨hv0m, hv0mEq, hauthm⟩ := hvs (m + 1) (by simp at hm ⊢; omega)
                  have hmul : (m + 1) * (Params.forsHeight + 1) = Params.forsHeight + 1 + m * (Params.forsHeight + 1) := by
                    rw [Nat.succ_mul, Nat.add_comm]
                  have hdropLen : (vs'.drop Params.forsHeight).length = vs'.length - Params.forsHeight := List.length_drop
                  have hv0m' : Params.forsHeight + 1 + m * (Params.forsHeight + 1) < (v0 :: vs').length := by
                    simpa [hmul] using hv0m
                  refine ⟨by simp only [Params.forsHeight, List.length_cons] at hv0m' hdropLen ⊢; omega, ?_, ?_⟩
                  · rw [List.getElem_drop]
                    have hidx : (v0 :: vs')[(m + 1) * (Params.forsHeight + 1)]'hv0m =
                        vs'[Params.forsHeight + m * (Params.forsHeight + 1)]'(by simp only [Params.forsHeight, List.length_cons] at hv0m' ⊢; omega) := by
                      have hpos : (m + 1) * (Params.forsHeight + 1) = (Params.forsHeight + m * (Params.forsHeight + 1)) + 1 := by omega
                      simp [hpos]
                    rw [← hidx, hv0mEq]; rfl
                  · intro h hh
                    obtain ⟨hbhm, hbhmEq⟩ := hauthm h hh
                    have hbhm' : Params.forsHeight + 1 + m * (Params.forsHeight + 1) + 1 + h < (v0 :: vs').length := by
                      simpa [hmul] using hbhm
                    refine ⟨by simp only [Params.forsHeight, List.length_cons] at hbhm' hdropLen ⊢; omega, ?_⟩
                    rw [List.getElem_drop]
                    have hidx : (v0 :: vs')[(m + 1) * (Params.forsHeight + 1) + 1 + h]'hbhm =
                        vs'[Params.forsHeight + (m * (Params.forsHeight + 1) + 1 + h)]'(by simp only [Params.forsHeight, List.length_cons] at hbhm' ⊢; omega) := by
                      have hpos : (m + 1) * (Params.forsHeight + 1) + 1 + h = (Params.forsHeight + (m * (Params.forsHeight + 1) + 1 + h)) + 1 := by omega
                      simp [hpos]
                    rw [← hidx, hbhmEq]; rfl))
                trivial
  unfold Oracle.recoverForest
  apply auditRowPred_bind (hforest sel.indices sig hsig hmatch)
  unfold Oracle.tweak
  exact ⟨fun _ => privateRowSpec_of_addressed_other k keyTrace evalHash hgood.1 _ _ rfl
    (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
    (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
    (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
    (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
    (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩

private theorem xmss_endpoints_helper (evalHash : Bytes → Digest) (seed skSeed : Node) (s : Stateless.Site) :
    ∀ (c : Nat) (ds : List Nat) (vs : List Node),
      c + ds.length = 35 → (hvl : vs.length = ds.length) →
      (∀ d ∈ ds, d ≤ 15) →
      (∀ m (hm : m < ds.length), vs[m]'(by rw [hvl]; exact hm) =
        (Oracle.slSecret (query .signing) seed skSeed s (c + m) >>= fun v =>
          WotsC.walk (Oracle.slStep (query .signing) seed s (c + m)) 0 v (ds[m]'hm)).read evalHash) →
      (WotsC.endpoints (Oracle.slStep (query .signing) seed s) c ds vs).read evalHash =
        (List.range' c ds.length).map (fun i =>
          (Oracle.slSecret (query .signing) seed skSeed s i >>= fun v =>
            WotsC.walk (Oracle.slStep (query .signing) seed s i) 0 v 15).read evalHash) := by
  intro c ds
  induction ds generalizing c with
  | nil => intro vs _ hvl _ _; cases vs <;> simp_all [WotsC.endpoints, Shared.read_pure]
  | cons d ds' ih =>
      intro vs hsum hvl hdle hvs
      cases vs with
      | nil => simp at hvl
      | cons v vs' =>
          simp only [WotsC.endpoints, Shared.read_bind, Shared.read_pure, List.length_cons, List.range'_succ, List.map_cons]
          have hd15 : d ≤ 15 := hdle d List.mem_cons_self
          have hrem : d + WotsC.remaining d = 15 := by unfold WotsC.remaining; omega
          have hv0 := hvs 0 (Nat.succ_pos _)
          simp only [List.getElem_cons_zero, Nat.add_zero] at hv0
          have hwalk : (WotsC.walk (Oracle.slStep (query .signing) seed s c) d v (WotsC.remaining d)).read evalHash =
              (Oracle.slSecret (query .signing) seed skSeed s c >>= fun v0 =>
                WotsC.walk (Oracle.slStep (query .signing) seed s c) 0 v0 15).read evalHash := by
            rw [hv0]
            have hadd := WotsC.walk_add (Oracle.slStep (query .signing) seed s c) 0 d (WotsC.remaining d)
              ((Oracle.slSecret (query .signing) seed skSeed s c).read evalHash)
            rw [hrem] at hadd
            have hrd := congrArg (fun q => Query.read evalHash q) hadd
            simpa [Shared.read_bind] using hrd.symm
          rw [hwalk]
          congr 1
          apply ih (c + 1) vs' (by simp at hsum; omega) (by simp at hvl; omega)
            (fun x hx => hdle x (List.mem_cons_of_mem _ hx))
          intro m hm
          have hm' := hvs (m + 1) (by simp at hm ⊢; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 m] using hm'

private theorem slLeaf_mapM_read (evalHash : Bytes → Digest) (seed skSeed : Node) (s : Stateless.Site) :
    ∀ (xs : List Nat),
      (xs.mapM (fun c => Oracle.slSecret (query .signing) seed skSeed s c >>= fun v =>
        WotsC.walk (Oracle.slStep (query .signing) seed s c) 0 v 15)).read evalHash =
      xs.map (fun c => (Oracle.slSecret (query .signing) seed skSeed s c >>= fun v =>
        WotsC.walk (Oracle.slStep (query .signing) seed s c) 0 v 15).read evalHash)
  | [] => rfl
  | x :: xs => by
      simp [List.mapM_cons, List.map_cons, Shared.read_bind, Pure.pure, Query.read,
        slLeaf_mapM_read evalHash seed skSeed s xs]

private theorem xmss_tips_eq (evalHash : Bytes → Digest) (seed skSeed : Node) (s : Stateless.Site)
    (msg : Node) (sig : List Node) (hlen : sig.length = 35 + Params.xmssHeight)
    (hchains : ∀ c (hc : c < 35),
      sig[c]'(by omega) = (Oracle.slSecret (query .signing) seed skSeed s c >>= fun v =>
        WotsC.walk (Oracle.slStep (query .signing) seed s c) 0 v
          ((twDigits msg)[c]'(by have := twDigits_length msg; omega))).read evalHash) :
    (WotsC.endpoints (Oracle.slStep (query .signing) seed s) 0 (twDigits msg) (sig.take 35)).read evalHash =
      (List.range 35).map (fun c =>
        (Oracle.slSecret (query .signing) seed skSeed s c >>= fun v =>
          WotsC.walk (Oracle.slStep (query .signing) seed s c) 0 v 15).read evalHash) := by
  have htw : (twDigits msg).length = 35 := twDigits_length msg
  have htwLe : ∀ d ∈ twDigits msg, d ≤ 15 := by
    intro d hd; unfold twDigits Stateless.digits at hd
    simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_range] at hd
    rcases hd with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> omega
  have h35 : (sig.take 35).length = (twDigits msg).length := by
    rw [htw, List.length_take_of_le (by omega)]
  have hres := xmss_endpoints_helper evalHash seed skSeed s 0 (twDigits msg) (sig.take 35) (by omega) h35 htwLe (fun m hm => by
    rw [List.getElem_take]
    simp only [Nat.zero_add]
    exact hchains m (by rw [htw] at hm; exact hm))
  rw [← List.range_eq_range'] at hres
  exact hres

private theorem slLeaf_eq_tweak_map (evalHash : Bytes → Digest) (seed skSeed : Node) (s : Stateless.Site) :
    (Oracle.tweak (query .signing) seed s.position (.wotsPk s.keypair.toUInt32)
      (((List.range 35).map (fun c =>
        (Oracle.slSecret (query .signing) seed skSeed s c >>= fun v =>
          WotsC.walk (Oracle.slStep (query .signing) seed s c) 0 v 15).read evalHash)).flatMap Subtype.val)).read evalHash =
    (Oracle.slLeaf (query .signing) seed skSeed s.position s.keypair).read evalHash := by
  simp only [Oracle.tweak, Shared.read_map, Shared.read_query]
  unfold Oracle.slLeaf Oracle.tweak
  simp only [Shared.read_bind, Shared.read_map, Shared.read_query]
  rw [slLeaf_mapM_read evalHash seed skSeed ⟨s.position, s.keypair⟩ (List.range 35)]
  cases s
  simp only [Shared.read_bind]

attribute [local irreducible] Oracle.slLeaf Oracle.slParent Oracle.slSecret Oracle.slStep WotsC.walk in
private theorem xmss_climb_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed) (p : Position) :
    ∀ (xs : List Node) (h i : Nat) (v : Node),
      h + xs.length ≤ Params.xmssHeight →
      i < 2 ^ (Params.xmssHeight - h) →
      v = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
        (Oracle.slParent (query .signing) k.publicKey.seed p) h i).read evalHash →
      (∀ d (hd : d < xs.length), xs[d]'hd =
        (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
          (Oracle.slParent (query .signing) k.publicKey.seed p) (h + d)
          (if (i / 2 ^ d) % 2 = 0 then i / 2 ^ d + 1 else i / 2 ^ d - 1)).read evalHash) →
      AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
        (Oracle.climb (Oracle.slParent (query .signing) k.publicKey.seed p) h i v xs)
  | [], _, _, _, _, _, _, _ => trivial
  | x :: xs, h, i, v, hlen, hi, hv, hxs => by
      simp only [Oracle.climb]
      have hx0 : x = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
          (Oracle.slParent (query .signing) k.publicKey.seed p) h
          (if i % 2 = 0 then i + 1 else i - 1)).read evalHash := by
        have h0 := hxs 0 (by simp)
        simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero] at h0
        exact h0
      have hrec : ∀ d (hd : d < xs.length), xs[d]'hd =
          (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
            (Oracle.slParent (query .signing) k.publicKey.seed p) ((h + 1) + d)
            (if ((i / 2) / 2 ^ d) % 2 = 0 then (i / 2) / 2 ^ d + 1 else (i / 2) / 2 ^ d - 1)).read evalHash := by
        intro d hd
        have h1 := hxs (d + 1) (by simp; omega)
        have hidx : (x :: xs)[d + 1]'(by simp; omega) = xs[d]'hd := rfl
        have hadd : h + (d + 1) = (h + 1) + d := by omega
        have hpow : i / 2 ^ (d + 1) = (i / 2) / 2 ^ d := by
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [← hidx, h1, hadd, hpow]
      have hlen' : h + 1 + xs.length ≤ 9 := by
        simp only [Params.xmssHeight, List.length_cons] at hlen; omega
      have hi2 : i / 2 < 2 ^ (Params.xmssHeight - (h + 1)) := by
        have hpow : 2 ^ (Params.xmssHeight - h) = 2 * 2 ^ (Params.xmssHeight - (h + 1)) := by
          rw [← Nat.pow_succ']; congr 1; simp only [Params.xmssHeight]; omega
        omega
      have hi32 : i / 2 < 2 ^ 32 := by
        have : 2 ^ (Params.xmssHeight - (h + 1)) ≤ 2 ^ 32 :=
          Nat.pow_le_pow_right (by omega) (by simp [Params.xmssHeight]; omega)
        omega
      simp only [Params.xmssHeight] at hlen ⊢
      split
      · next heven =>
          have h2i : 2 * (i / 2) = i := by omega
          have h2ip1 : 2 * (i / 2) + 1 = i + 1 := by omega
          have hx1 : x = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
              (Oracle.slParent (query .signing) k.publicKey.seed p) h (2 * (i / 2) + 1)).read evalHash := by
            simp only [heven, ↓reduceIte] at hx0; rwa [h2ip1]
          have hx1' : x = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
              (Oracle.slParent (query .signing) k.publicKey.seed p) h (i + 1)).read evalHash := by
            simpa [h2ip1] using hx1
          apply auditRowPred_bind
          · exact slParent_row_spec k keyTrace evalHash hgood .signing p (h + 1) (i / 2)
              (by simp only [Params.xmssHeight]; omega) hi32 v x (fun _ _ => by simp [hx1])
          · apply xmss_climb_row_spec k keyTrace evalHash hgood p xs (h + 1) (i / 2) _
              (by simp only [Params.xmssHeight]; omega) hi2 _ hrec
            simp only [Oracle.tree, Shared.read_bind, h2i, ← hv, ← hx1']
      · next hodd =>
          have h2i : 2 * (i / 2) = i - 1 := by omega
          have h2ip1 : 2 * (i / 2) + 1 = i := by omega
          have hv1 : v = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
              (Oracle.slParent (query .signing) k.publicKey.seed p) h (2 * (i / 2) + 1)).read evalHash := by
            rwa [h2ip1]
          have hx1 : x = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
              (Oracle.slParent (query .signing) k.publicKey.seed p) h (2 * (i / 2))).read evalHash := by
            simp only [hodd, ↓reduceIte] at hx0; rwa [h2i]
          apply auditRowPred_bind
          · exact slParent_row_spec k keyTrace evalHash hgood .signing p (h + 1) (i / 2)
              (by simp only [Params.xmssHeight]; omega) hi32 x v (fun _ _ => by simp [hv1])
          · apply xmss_climb_row_spec k keyTrace evalHash hgood p xs (h + 1) (i / 2) _
              (by simp only [Params.xmssHeight]; omega) hi2 _ hrec
            simp only [Oracle.tree, Shared.read_bind, ← hx1, ← hv1]

private theorem xmss_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (s : Stateless.Site) (hs : s.keypair < 2 ^ Params.xmssHeight) (msg : Node) (sig : List Node)
    (hlen : sig.length = 35 + Params.xmssHeight)
    (hchains : ∀ c (hc : c < 35),
      sig[c]'(by omega) = (Oracle.slSecret (query .signing) k.publicKey.seed k.skSeed s c >>= fun v =>
        WotsC.walk (Oracle.slStep (query .signing) k.publicKey.seed s c) 0 v
          ((twDigits msg)[c]'(by have := twDigits_length msg; omega))).read evalHash)
    (hauth : ∀ h (hh : h < Params.xmssHeight),
      sig[35 + h]'(by omega) = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed s.position)
        (Oracle.slParent (query .signing) k.publicKey.seed s.position) h
        (if (s.keypair / 2 ^ h) % 2 = 0 then s.keypair / 2 ^ h + 1 else s.keypair / 2 ^ h - 1)).read evalHash) :
    AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (Oracle.xmss (query .signing) k.publicKey.seed s msg sig) := by
  unfold Oracle.xmss
  apply auditRowPred_bind
  · apply auditRowPred_endpoints
    intro c j v
    unfold Oracle.slStep Oracle.tweak
    exact ⟨fun _ => privateRowSpec_of_addressed_other k keyTrace evalHash hgood.1 _ _ rfl
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩
  · have htipsEq := xmss_tips_eq evalHash k.publicKey.seed k.skSeed s msg sig hlen hchains
    apply auditRowPred_bind
    · unfold Oracle.tweak
      refine ⟨fun _ _ => ?_, trivial⟩
      refine ⟨fun _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
          simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq),
        fun _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
          simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq),
        fun _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq.symm)),
        fun p' kp' pl' hkp' _ eq => ?_,
        fun _ _ _ _ _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
          simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq),
        fun _ _ _ _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
          simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)⟩
      obtain ⟨ha, hpl⟩ := addr_eq_extract rfl rfl eq
      obtain ⟨rfl, _, hw1, _, _⟩ := statelessAddressBytes_injective ha
      simp only [StatelessRole.fields] at hw1
      have hs32 : s.keypair < 2 ^ 32 := by
        have : 2 ^ Params.xmssHeight ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by simp [Params.xmssHeight])
        omega
      have hkp : s.keypair = kp' := by
        have := congrArg UInt32.toNat hw1
        simp only [UInt32.toNat_ofNat'] at this
        rw [Nat.mod_eq_of_lt hs32, Nat.mod_eq_of_lt hkp'] at this
        exact this
      rw [← hkp, ← hpl]
      cases s
      rw [htipsEq]
    · apply xmss_climb_row_spec k keyTrace evalHash hgood s.position (sig.drop 35) 0 s.keypair _
        (by simp [hlen]) (by simpa using hs)
      · rw [htipsEq]
        exact slLeaf_eq_tweak_map evalHash k.publicKey.seed k.skSeed s
      · intro d hd
        rw [List.getElem_drop]
        simpa using hauth d (by simp [hlen] at hd; exact hd)

attribute [local irreducible] Oracle.slLeaf Oracle.slParent Oracle.tree Oracle.xmss WotsC.walk Oracle.chains twDigits in
private theorem sl_path_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (p : Position) :
    ∀ (n level i : Nat), level + n ≤ Params.xmssHeight →
      i < 2 ^ (Params.xmssHeight - level) →
      AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
        (Oracle.path (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
          (Oracle.slParent (query .signing) k.publicKey.seed p) level i n)
  | 0, _, _, _, _ => by simp only [Oracle.path]; trivial
  | m + 1, level, i, hle, hi => by
      simp only [Oracle.path]
      have hsib : (if i % 2 = 0 then i + 1 else i - 1) < 2 ^ (Params.xmssHeight - level) := by
        have hpow : 2 ^ (Params.xmssHeight - level) = 2 * 2 ^ (Params.xmssHeight - (level + 1)) := by
          rw [← Nat.pow_succ']; congr 1; simp only [Params.xmssHeight] at hle ⊢; omega
        split <;> omega
      apply auditRowPred_bind (slTree_row_spec k keyTrace evalHash hgood .signing p level _ (by omega) hsib)
      apply auditRowPred_bind (sl_path_row_spec k keyTrace evalHash hgood p m (level + 1) (i / 2) (by omega) (by
        have hpow : 2 ^ (Params.xmssHeight - level) = 2 * 2 ^ (Params.xmssHeight - (level + 1)) := by
          rw [← Nat.pow_succ']; congr 1; simp only [Params.xmssHeight] at hle ⊢; omega
        omega))
      trivial

attribute [local irreducible] Oracle.slLeaf Oracle.slParent Oracle.tree Oracle.xmss WotsC.walk Oracle.path twDigits in
theorem sl_readChains (evalHash : Bytes → Digest) (seed skSeed : Node) (s : Stateless.Site) :
    ∀ (ds : List Nat) (c m : Nat) (hm : m < ds.length),
      ((Oracle.chains (Oracle.slSecret (query .signing) seed skSeed s)
        (Oracle.slStep (query .signing) seed s) c ds).read evalHash)[m]'(by
        letI : HashSemantics := ⟨evalHash⟩
        change m < ((Oracle.chains (Oracle.slSecret (query .signing) seed skSeed s)
          (Oracle.slStep (query .signing) seed s) c ds).read Shrincs.evalHash).length
        rw [oracle_chains_read_length]; exact hm) =
      (Oracle.slSecret (query .signing) seed skSeed s (c + m) >>= fun v =>
        WotsC.walk (Oracle.slStep (query .signing) seed s (c + m)) 0 v (ds[m]'hm)).read evalHash
  | [], _, _, hm => by simp at hm
  | d :: ds, c, 0, _ => by
      simp [Oracle.chains, Shared.read_bind, Pure.pure, Query.read, Nat.add_zero]
  | d :: ds, c, m' + 1, hm => by
      simp only [Oracle.chains, Shared.read_bind, Pure.pure, Query.read, List.getElem_cons_succ]
      have h1 := sl_readChains evalHash seed skSeed s ds (c + 1) m' (by simp at hm; exact hm)
      simp only [Shared.read_bind] at h1
      simpa [Nat.add_assoc, Nat.add_comm 1 m'] using h1

attribute [local irreducible] Oracle.slLeaf Oracle.slParent Oracle.tree Oracle.xmss WotsC.walk Oracle.chains twDigits in
theorem sl_readPath (evalHash : Bytes → Digest) (seed skSeed : Node) (p : Position) :
    ∀ (n level i h : Nat) (hh : h < n),
      ((Oracle.path (Oracle.slLeaf (query .signing) seed skSeed p)
        (Oracle.slParent (query .signing) seed p) level i n).read evalHash)[h]'(by
        letI : HashSemantics := ⟨evalHash⟩
        change h < ((Oracle.path (Oracle.slLeaf (query .signing) seed skSeed p)
          (Oracle.slParent (query .signing) seed p) level i n).read Shrincs.evalHash).length
        rw [oracle_path_read_length]; exact hh) =
      (Oracle.tree (Oracle.slLeaf (query .signing) seed skSeed p)
        (Oracle.slParent (query .signing) seed p) (level + h)
        (if (i / 2 ^ h) % 2 = 0 then i / 2 ^ h + 1 else i / 2 ^ h - 1)).read evalHash
  | 0, _, _, _, hh => by simp at hh
  | m + 1, level, i, 0, _ => by
      simp [Oracle.path, Shared.read_bind, Pure.pure, Query.read, Nat.pow_zero, Nat.div_one, Nat.add_zero]
  | m + 1, level, i, h' + 1, hh => by
      simp only [Oracle.path, Shared.read_bind, Pure.pure, Query.read, List.getElem_cons_succ]
      have h1 := sl_readPath evalHash seed skSeed p m (level + 1) (i / 2) h' (by omega)
      have hadd : level + (h' + 1) = (level + 1) + h' := by omega
      have hpow : i / 2 ^ (h' + 1) = (i / 2) / 2 ^ h' := by
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      simpa [hadd, hpow] using h1

attribute [local irreducible] Oracle.slLeaf Oracle.slParent Oracle.tree Oracle.xmss WotsC.walk Oracle.chains Oracle.path Oracle.slSecret Oracle.slStep twDigits in
private theorem signLayers_step_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (s : Stateless.Site) (hs : s.keypair < 2 ^ Params.xmssHeight) (msg : Node)
    (vs auth : List Node)
    (hvLen : vs.length = 35) (haLen : auth.length = Params.xmssHeight)
    (hvs : ∀ c (hc : c < 35),
      vs[c]'(by omega) = (Oracle.slSecret (query .signing) k.publicKey.seed k.skSeed s c >>= fun v =>
        WotsC.walk (Oracle.slStep (query .signing) k.publicKey.seed s c) 0 v
          ((twDigits msg)[c]'(by have := twDigits_length msg; omega))).read evalHash)
    (hauth : ∀ h (hh : h < Params.xmssHeight),
      auth[h]'(by omega) = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed s.position)
        (Oracle.slParent (query .signing) k.publicKey.seed s.position) h
        (if (s.keypair / 2 ^ h) % 2 = 0 then s.keypair / 2 ^ h + 1 else s.keypair / 2 ^ h - 1)).read evalHash) :
    AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (Oracle.xmss (query .signing) k.publicKey.seed s msg (vs ++ auth)) := by
  apply xmss_row_spec k keyTrace evalHash hgood s hs msg (vs ++ auth) (by rw [List.length_append, hvLen, haLen])
  · intro c hc
    rw [List.getElem_append_left (by rw [hvLen]; exact hc)]
    exact hvs c hc
  · intro h hh
    rw [List.getElem_append_right (by rw [hvLen]; omega)]
    have hidx : 35 + h - vs.length = h := by rw [hvLen]; omega
    have hget : ∀ (xs : List Node) (a b : Nat) (ha : a < xs.length) (hb : b < xs.length),
        a = b → xs[a]'ha = xs[b]'hb := by intro xs a b ha hb hab; subst hab; rfl
    rw [hget _ _ _ _ (by rw [haLen]; exact hh) hidx]
    exact hauth h hh

attribute [local irreducible] Oracle.slLeaf Oracle.slParent Oracle.tree Oracle.xmss WotsC.walk Oracle.chains Oracle.path Oracle.slSecret Oracle.slStep twDigits in
private theorem signLayers_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed) :
    ∀ (sites : List Stateless.Site) (msg : Node),
      (∀ s ∈ sites, s.keypair < 2 ^ Params.xmssHeight) →
      AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
        (Oracle.signLayers (query .signing) k.publicKey.seed k.skSeed msg sites)
  | [], _, _ => trivial
  | s :: ss, msg, hsites => by
      letI : HashSemantics := ⟨evalHash⟩
      simp only [Oracle.signLayers]
      have hs : s.keypair < 2 ^ Params.xmssHeight := hsites s List.mem_cons_self
      apply auditRowPred_bind
      · apply auditRowPred_chains
        · intro c
          unfold Oracle.slSecret Oracle.tweak
          exact ⟨fun _ => privateRowSpec_of_addressed_other k keyTrace evalHash hgood.1 _ _ rfl
            (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
            (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
            (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
            (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
            (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩
        · intro c j v
          unfold Oracle.slStep Oracle.tweak
          exact ⟨fun _ => privateRowSpec_of_addressed_other k keyTrace evalHash hgood.1 _ _ rfl
            (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
            (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
            (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
            (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields])
            (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩
      · apply auditRowPred_bind (sl_path_row_spec k keyTrace evalHash hgood s.position Params.xmssHeight 0 s.keypair (by omega) hs)
        let vs := (Oracle.chains (Oracle.slSecret (query .signing) k.publicKey.seed k.skSeed s)
          (Oracle.slStep (query .signing) k.publicKey.seed s) 0 (twDigits msg)).read evalHash
        let auth := (Oracle.path (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed s.position)
          (Oracle.slParent (query .signing) k.publicKey.seed s.position) 0 s.keypair Params.xmssHeight).read evalHash
        have hvLen : vs.length = 35 := by
          dsimp only [vs]
          rw [← twDigits_length msg]
          exact @oracle_chains_read_length ⟨evalHash⟩ _ _ 0 (twDigits msg)
        have haLen : auth.length = Params.xmssHeight := by
          dsimp only [auth]
          exact @oracle_path_read_length ⟨evalHash⟩ _ _ 0 s.keypair Params.xmssHeight
        apply auditRowPred_bind
        · apply signLayers_step_row_spec k keyTrace evalHash hgood s hs msg vs auth hvLen haLen
          · intro c hc
            have hrc := sl_readChains evalHash k.publicKey.seed k.skSeed s (twDigits msg) 0 c (by rw [twDigits_length]; exact hc)
            simp only [Nat.zero_add] at hrc
            exact hrc
          · intro h hh
            have hrp := sl_readPath evalHash k.publicKey.seed k.skSeed s.position Params.xmssHeight 0 s.keypair h hh
            simp only [Nat.zero_add] at hrp
            exact hrp
        · apply auditRowPred_bind (signLayers_row_spec k keyTrace evalHash hgood ss _ (fun x hx => hsites x (List.mem_cons_of_mem _ hx)))
          trivial

private theorem fors_path_length (evalHash : Bytes → Digest) (seed skSeed : Node) (bot : Stateless.Site) :
    ∀ (n level idx : Nat),
      ((Oracle.path (forsLeafQ .signing seed skSeed bot)
        (Oracle.forsParent (query .signing) seed bot) level idx n).read evalHash).length = n
  | 0, _, _ => rfl
  | m + 1, level, idx => by
      simp [Oracle.path, Shared.read_bind, Pure.pure, Query.read,
        fors_path_length evalHash seed skSeed bot m (level + 1) (idx / 2)]

attribute [local irreducible] Oracle.tree Oracle.forsParent forsLeafQ Oracle.tweak in
private theorem fors_readPath (evalHash : Bytes → Digest) (seed skSeed : Node) (bot : Stateless.Site) :
    ∀ (n level i h : Nat) (hh : h < n),
      ((Oracle.path (forsLeafQ .signing seed skSeed bot)
        (Oracle.forsParent (query .signing) seed bot) level i n).read evalHash)[h]'(by
        rw [fors_path_length]; exact hh) =
      (Oracle.tree (forsLeafQ .signing seed skSeed bot)
        (Oracle.forsParent (query .signing) seed bot) (level + h)
        (if (i / 2 ^ h) % 2 = 0 then i / 2 ^ h + 1 else i / 2 ^ h - 1)).read evalHash
  | 0, _, _, _, hh => by simp at hh
  | m + 1, level, i, 0, _ => by
      simp [Oracle.path, Shared.read_bind, Pure.pure, Query.read, Nat.pow_zero, Nat.div_one, Nat.add_zero]
  | m + 1, level, i, h' + 1, hh => by
      simp only [Oracle.path, Shared.read_bind, Pure.pure, Query.read, List.getElem_cons_succ]
      have h1 := fors_readPath evalHash seed skSeed bot m (level + 1) (i / 2) h' (by omega)
      have hadd : level + (h' + 1) = (level + 1) + h' := by omega
      have hpow : i / 2 ^ (h' + 1) = (i / 2) / 2 ^ h' := by
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      simpa [hadd, hpow] using h1

private theorem forsOpen_read_eq (evalHash : Bytes → Digest) (seed skSeed : Node)
    (bot : Stateless.Site) (idx : Nat) :
    (Oracle.forsOpen (query .signing) seed skSeed bot idx).read evalHash =
      (Oracle.tweak (query .signing) seed bot.position
        (.forsPrf bot.keypair.toUInt32 idx.toUInt32) skSeed.val).read evalHash ::
      (Oracle.path (forsLeafQ .signing seed skSeed bot)
        (Oracle.forsParent (query .signing) seed bot) 0 idx Params.forsHeight).read evalHash := by
  have hgen : ∀ (n : Nat),
      (Oracle.tweak (query .signing) seed bot.position
        (.forsPrf bot.keypair.toUInt32 idx.toUInt32) skSeed.val >>= fun pref =>
        Oracle.path (fun j => Oracle.tweak (query .signing) seed bot.position
            (.forsPrf bot.keypair.toUInt32 j.toUInt32) skSeed.val >>= fun v =>
            Oracle.forsHash (query .signing) seed bot 0 j v.val)
          (Oracle.forsParent (query .signing) seed bot) 0 idx n >>= fun auth =>
        pure (pref :: auth)).read evalHash =
      (Oracle.tweak (query .signing) seed bot.position
        (.forsPrf bot.keypair.toUInt32 idx.toUInt32) skSeed.val).read evalHash ::
      (Oracle.path (forsLeafQ .signing seed skSeed bot)
        (Oracle.forsParent (query .signing) seed bot) 0 idx n).read evalHash := by
    intro n
    simp only [Shared.read_bind, Pure.pure, Query.read]
    rfl
  exact hgen Params.forsHeight

attribute [local irreducible] Oracle.tree Oracle.forsParent Oracle.tweak Oracle.path forsLeafQ in
private theorem forsOpen_read_spec (evalHash : Bytes → Digest) (seed skSeed : Node)
    (bot : Stateless.Site) (idx : Nat) :
    ((Oracle.forsOpen (query .signing) seed skSeed bot idx).read evalHash).length =
      Params.forsHeight + 1 ∧
    ((Oracle.forsOpen (query .signing) seed skSeed bot idx).read evalHash)[0]'(by
      rw [forsOpen_read_eq, List.length_cons]; omega) =
      (Oracle.tweak (query .signing) seed bot.position
        (.forsPrf bot.keypair.toUInt32 idx.toUInt32) skSeed.val).read evalHash ∧
    ∀ h (hh : h < Params.forsHeight),
      ((Oracle.forsOpen (query .signing) seed skSeed bot idx).read evalHash)[1 + h]'(by
        rw [forsOpen_read_eq, List.length_cons, fors_path_length]; omega) =
        (Oracle.tree (forsLeafQ .signing seed skSeed bot)
          (Oracle.forsParent (query .signing) seed bot) h
          (if (idx / 2 ^ h) % 2 = 0 then idx / 2 ^ h + 1 else idx / 2 ^ h - 1)).read evalHash := by
  refine ⟨by rw [forsOpen_read_eq, List.length_cons, fors_path_length],
    by simp [forsOpen_read_eq], fun h hh => ?_⟩
  have hget : ∀ (a : Node) (as : List Node) (h1 : 1 + h < (a :: as).length) (h2 : h < as.length),
      (a :: as)[1 + h]'h1 = as[h]'h2 := by
    intro a as h1 h2
    simp only [Nat.add_comm 1 h, List.getElem_cons_succ]
  have hsub : ((Oracle.forsOpen (query .signing) seed skSeed bot idx).read evalHash)[1 + h]'(by
      rw [forsOpen_read_eq, List.length_cons, fors_path_length]; omega) =
      ((Oracle.path (forsLeafQ .signing seed skSeed bot)
        (Oracle.forsParent (query .signing) seed bot) 0 idx Params.forsHeight).read evalHash)[h]'(by
        rw [fors_path_length]; exact hh) := by
    simp only [forsOpen_read_eq]
    exact hget _ _ _ _
  rw [hsub]
  have hp := fors_readPath evalHash seed skSeed bot Params.forsHeight 0 idx h hh
  simp only [Nat.zero_add] at hp
  exact hp

attribute [local irreducible] Oracle.tree Oracle.slLeaf Oracle.forsParent Oracle.slParent Oracle.xmss Oracle.climb Oracle.forest Oracle.forsOpen Oracle.recoverForest Oracle.signLayers Oracle.hmac Oracle.slSecret Oracle.slStep Oracle.chains Oracle.path Oracle.tweak WotsC.walk WotsC.endpoints in
private theorem slSign_tail_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (r : Node) (sel : Stateless.Selection)
    (hs0 : sel.bottom.keypair < 2 ^ 32)
    (hidxLt : ∀ idx ∈ sel.indices, idx < 2 ^ 17)
    (hsitesLt : ∀ s ∈ sel.sites, s.keypair < 2 ^ Params.xmssHeight) :
    AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (do
        let fs ← sel.indices.mapM (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed sel.bottom)
        let root ← Oracle.recoverForest (query .signing) k.publicKey.seed sel fs.flatten
        let ht ← Oracle.signLayers (query .signing) k.publicKey.seed k.skSeed root sel.sites
        return (255 :: (r.val ++ ((fs.flatten.flatMap Subtype.val) ++ ht.flatMap Subtype.val)) : Bytes)) := by
  letI : HashSemantics := ⟨evalHash⟩
  have hmap : ∀ (is : List Nat), (∀ idx ∈ is, idx < 2 ^ 17) →
      AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
        (is.mapM (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed sel.bottom)) := by
    intro is his
    induction is with
    | nil => trivial
    | cons idx rest ih =>
        simp only [List.mapM_cons]
        apply auditRowPred_bind
          (forsOpen_row_spec k keyTrace evalHash hgood sel.bottom hs0 idx (his idx List.mem_cons_self))
        apply auditRowPred_bind (ih (fun x hx => his x (List.mem_cons_of_mem _ hx)))
        trivial
  apply auditRowPred_bind (hmap sel.indices hidxLt)
  have hreadOpen := forsOpen_read_spec evalHash k.publicKey.seed k.skSeed sel.bottom
  have hmapMatchGen : ∀ (openFn : Nat → Query (List Node))
      (hLen : ∀ idx, ((openFn idx).read evalHash).length = Params.forsHeight + 1)
      (h0 : ∀ idx, ((openFn idx).read evalHash)[0]'(by rw [hLen]; omega) =
        (Oracle.tweak (query .signing) k.publicKey.seed sel.bottom.position
          (.forsPrf sel.bottom.keypair.toUInt32 idx.toUInt32) k.skSeed.val).read evalHash)
      (hAt : ∀ idx h (hh : h < Params.forsHeight), ((openFn idx).read evalHash)[1 + h]'(by rw [hLen]; omega) =
        (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed sel.bottom)
          (Oracle.forsParent (query .signing) k.publicKey.seed sel.bottom) h
          (if (idx / 2 ^ h) % 2 = 0 then idx / 2 ^ h + 1 else idx / 2 ^ h - 1)).read evalHash)
      (is : List Nat) (m : Nat) (hm : m < is.length),
      let flat := (is.mapM openFn).read evalHash |>.flatten
      ∃ (hv0 : m * (Params.forsHeight + 1) < flat.length),
        flat[m * (Params.forsHeight + 1)]'hv0 =
          (Oracle.tweak (query .signing) k.publicKey.seed sel.bottom.position
            (.forsPrf sel.bottom.keypair.toUInt32 (is[m]'hm).toUInt32) k.skSeed.val).read evalHash ∧
        ∀ h (hh : h < Params.forsHeight),
          ∃ (hbh : m * (Params.forsHeight + 1) + 1 + h < flat.length),
            flat[m * (Params.forsHeight + 1) + 1 + h]'hbh =
              (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed sel.bottom)
                (Oracle.forsParent (query .signing) k.publicKey.seed sel.bottom) h
                (if (is[m]'hm / 2 ^ h) % 2 = 0 then is[m]'hm / 2 ^ h + 1 else is[m]'hm / 2 ^ h - 1)).read evalHash := by
    intro openFn hLen h0 hAt is
    have hlenFlat : ∀ (xs : List Nat),
        (((xs.mapM openFn).read evalHash).flatten).length = xs.length * (Params.forsHeight + 1) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs' ih =>
          simp only [List.mapM_cons, Shared.read_bind, Pure.pure, Query.read, List.flatten_cons,
            List.length_append, List.length_cons, hLen x, ih, Nat.succ_mul, Nat.add_comm]
    have hgetEq : ∀ (xs : List Node) (a b : Nat) (ha : a < xs.length) (hb : b < xs.length),
        a = b → xs[a]'ha = xs[b]'hb := by
      intro xs a b ha hb hab; subst hab; rfl
    induction is with
    | nil => intro _ hm; simp at hm
    | cons idx rest ih =>
        intro m hm
        dsimp only
        simp only [List.mapM_cons, Shared.read_bind, Pure.pure, Query.read, List.flatten_cons]
        have h1len := hLen idx
        have hrestLen := hlenFlat rest
        cases m with
        | zero =>
            refine ⟨by simp only [List.length_append, h1len]; omega, ?_, ?_⟩
            · rw [List.getElem_append_left (by omega)]
              exact h0 idx
            · intro h hh
              refine ⟨by simp only [List.length_append, h1len]; omega, ?_⟩
              rw [List.getElem_append_left (by omega)]
              exact hAt idx h hh
        | succ m' =>
            obtain ⟨hv0, hv0Eq, hauth⟩ := ih m' (by simp at hm; exact hm)
            have hmul : (m' + 1) * (Params.forsHeight + 1) =
                Params.forsHeight + 1 + m' * (Params.forsHeight + 1) := by
              rw [Nat.succ_mul, Nat.add_comm]
            refine ⟨by simp only [List.length_append, h1len, hrestLen, hmul]; omega, ?_, ?_⟩
            · rw [List.getElem_append_right (by omega)]
              have hidxEq : (m' + 1) * (Params.forsHeight + 1) - ((openFn idx).read evalHash).length =
                  m' * (Params.forsHeight + 1) := by rw [h1len, hmul]; omega
              rw [hgetEq _ _ _ _ hv0 hidxEq]
              exact hv0Eq
            · intro h hh
              obtain ⟨hbh, hbhEq⟩ := hauth h hh
              refine ⟨by simp only [List.length_append, h1len, hrestLen, hmul]; omega, ?_⟩
              rw [List.getElem_append_right (by omega)]
              have hidxEq : (m' + 1) * (Params.forsHeight + 1) + 1 + h - ((openFn idx).read evalHash).length =
                  m' * (Params.forsHeight + 1) + 1 + h := by rw [h1len, hmul]; omega
              rw [hgetEq _ _ _ _ hbh hidxEq]
              exact hbhEq
  have hmapMatch := hmapMatchGen (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed sel.bottom)
    (fun idx => (hreadOpen idx).1) (fun idx => (hreadOpen idx).2.1) (fun idx => (hreadOpen idx).2.2)
  let flatSig := ((sel.indices.mapM (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed sel.bottom)).read evalHash).flatten
  apply auditRowPred_bind
    (recoverForest_row_spec k keyTrace evalHash hgood sel hs0 flatSig hidxLt (hmapMatch sel.indices))
  apply auditRowPred_bind (signLayers_row_spec k keyTrace evalHash hgood sel.sites _ hsitesLt)
  trivial

attribute [local irreducible] Oracle.tree Oracle.slLeaf Oracle.forsParent Oracle.slParent Oracle.xmss Oracle.climb Oracle.forest Oracle.forsOpen Oracle.recoverForest Oracle.signLayers Oracle.hmac Oracle.slSecret Oracle.slStep Oracle.chains Oracle.path Oracle.tweak WotsC.walk WotsC.endpoints in
private theorem slSign_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (f : Bytes) (hf : 18 ≤ f.length) (rand : Option Node) :
    AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
      (Oracle.slSign (query .signing) k f rand) := by
  letI : HashSemantics := ⟨evalHash⟩
  unfold Oracle.slSign
  apply auditRowPred_bind (hmac_row_spec k keyTrace evalHash hgood .signing k.skPrf 0 (Or.inl rfl) _)
  let r := (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 0)
    ((rand.getD k.publicKey.seed).val ++ f)).read evalHash
  apply auditRowPred_bind
  · unfold Oracle.selection
    apply auditRowPred_bind
    · refine ⟨fun _ _ => ?_, trivial⟩
      refine ⟨fun _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq)),
        fun _ _ _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq)),
        fun r' tail' eq => ?_,
        fun _ _ _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq)),
        fun _ _ _ _ _ _ _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq)),
        fun _ _ _ _ _ _ _ _ eq => False.elim ((ne_paddedSeed_of_rSeed hgood.1) (by simpa [List.append_assoc] using eq))⟩
      obtain ⟨hr', htail⟩ := rSeed_split_tail (by simpa [List.append_assoc] using eq)
      subst hr'
      exact Or.inr (Or.inr ⟨rand, f, r, hf, by simpa [List.append_assoc] using htail.symm, rfl, rfl⟩)
    · let inner := (query .signing (r.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ f)).read evalHash
      refine ⟨fun _ => ?_, trivial⟩
      exact privateRowSpec_of_controlOrRoot k keyTrace evalHash
        (Or.inr (Or.inl ⟨r.val, inner.val, r.property, inner.property, by simp only [r, inner, List.append_assoc]⟩))
  · let sel := (Oracle.selection (query .signing) k.publicKey r f).read evalHash
    have hidxLt : ∀ idx ∈ sel.indices, idx < 2 ^ 17 := by
      intro idx hidx
      have hmem : idx ∈ (Stateless.selectDigest
          (evalHash (r.val ++ k.publicKey.seed.val ++ (evalHash (r.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ f)).val ++ [0, 0, 0, 0]))).indices := by
        simpa [sel, Oracle.selection, Shared.read_bind, Shared.read_map, Shared.read_query] using hidx
      have hdigits : ∀ (k m : Nat) (x : Nat), x ∈ Stateless.digits m 13 k → x < 2 ^ 13 := by
        intro k m x hx
        simp only [Stateless.digits, List.mem_reverse, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨i, _, rfl⟩
        exact Nat.mod_lt _ (by decide)
      have hdigitsLen : ∀ (k m : Nat), (Stateless.digits m 13 k).length = k := by
        intro k m; simp [Stateless.digits]
      have hmapIdx : ∀ (xs : List Nat) (off : Nat),
          (∀ x ∈ xs, x < 8192) → off + xs.length ≤ 10 →
          ∀ y ∈ xs.mapIdx (fun j i => (off + j) * 8192 + i), y < 2 ^ 17 := by
        intro xs
        induction xs with
        | nil => intro _ _ _ y hy; simp at hy
        | cons x xs ih =>
            intro off hxs hoff y hy
            simp only [List.mapIdx_cons, List.mem_cons] at hy
            rcases hy with rfl | hy
            · have hx := hxs x List.mem_cons_self
              simp only [List.length_cons] at hoff; omega
            · have hxs' : ∀ z ∈ xs, z < 8192 := fun z hz => hxs z (List.mem_cons_of_mem _ hz)
              have hoff' : (off + 1) + xs.length ≤ 10 := by simp at hoff; omega
              have hrec := ih (off + 1) hxs' hoff' y
              apply hrec
              simpa [Nat.add_assoc, Nat.add_comm 1] using hy
      unfold Stateless.selectDigest at hmem
      dsimp only at hmem
      have hlen10 : 0 + (Stateless.digits (fromBytes ((evalHash (r.val ++ k.publicKey.seed.val ++
          (evalHash (r.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ f)).val ++ [0, 0, 0, 0])).val.take 17) >>> 6) 13 10).length ≤ 10 := by
        rw [hdigitsLen]; decide
      exact hmapIdx _ 0 (fun x hx => lt_of_lt_of_eq (hdigits 10 _ x hx) (by decide)) hlen10 idx (by simpa using hmem)
    have hsitesLt : ∀ s ∈ sel.sites, s.keypair < 2 ^ Params.xmssHeight := by
      intro s hs
      have hmem : s ∈ (Stateless.selectDigest (evalHash (r.val ++ k.publicKey.seed.val ++
          (evalHash (r.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ f)).val ++ [0, 0, 0, 0]))).sites := by
        simpa [sel, Oracle.selection, Shared.read_bind, Shared.read_map, Shared.read_query] using hs
      unfold Stateless.Selection.sites Stateless.layerSite at hmem
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨d, _, rfl⟩
      exact Nat.mod_lt _ (by decide)
    have hs0 : sel.bottom.keypair < 2 ^ 32 := by
      have : sel.bottom.keypair = (Stateless.selectDigest (evalHash (r.val ++ k.publicKey.seed.val ++
          (evalHash (r.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ f)).val ++ [0, 0, 0, 0]))).leaf := by
        simp [sel, Oracle.selection, Shared.read_bind, Shared.read_map, Shared.read_query, Stateless.Selection.bottom]
      rw [this]
      unfold Stateless.selectDigest
      exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    exact slSign_tail_row_spec k keyTrace evalHash hgood r sel hs0 hidxLt hsitesLt

attribute [local irreducible] Oracle.tree Oracle.fxValue Oracle.slLeaf Oracle.slParent Oracle.forsOpen Oracle.slSign Oracle.sfSign in
private theorem generateKey_row_spec [HashSemantics] (l : Layout) (e : Fin (2 ^ 384))
    (hgood : goodSeedConst (keyFromTape l e).publicKey.seed) :
    let k := keyFromTape l e
    let keyTrace := ((keyProgram l e).audit evalHash).2
    AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash) (keyProgram l e) := by
  intro k keyTrace
  have hseed : k.publicKey.seed = ⟨beBytes 16 e.val, beBytes_length 16 e.val⟩ := by
    dsimp only [k]; unfold keyFromTape Shrincs.generateKey; rfl
  have hsk : k.skSeed = ⟨beBytes 16 (e.val / 2 ^ 256), beBytes_length 16 _⟩ := by
    dsimp only [k]; unfold keyFromTape Shrincs.generateKey; rfl
  have hlay : k.layout = l := by
    dsimp only [k]; unfold keyFromTape Shrincs.generateKey; rfl
  have hgenSub : inputs evalHash (keyProgram l e) ⊆ keyTrace.map Entry.input := by
    intro a ha; exact ha
  unfold keyProgram Oracle.generateKey
  apply auditRowPred_bind
  · have hsl := slTree_row_spec k keyTrace evalHash hgood .keygen ⟨4, 0⟩ Params.xmssHeight 0 (Nat.le_refl _) (by decide)
    rwa [hseed, hsk] at hsl
  · apply auditRowPred_bind
    · have hfxEq : Oracle.fxValue (query .keygen)
          { skSeed := (fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) (e.val / 2 ^ 256),
            skPrf := (fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) (e.val / 2 ^ 128),
            layout := l,
            publicKey := {
              seed := (fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) e.val,
              slRoot := (Oracle.tree (Oracle.slLeaf (query .keygen) ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) e.val)
                ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) (e.val / 2 ^ 256)) ⟨4, 0⟩)
                (Oracle.slParent (query .keygen) ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) e.val) ⟨4, 0⟩) Params.xmssHeight 0).read evalHash,
              sfRoot := (fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) e.val } } Fxmss.root l.depth =
          Oracle.fxValue (query .keygen) k Fxmss.root l.depth :=
        fxValue_indep_roots .keygen _ k hsk.symm hlay.symm hseed.symm l.depth Fxmss.root
      rw [hfxEq]
      exact fxValue_row_spec k keyTrace evalHash hgood .keygen l.depth Fxmss.root
        (fun a ha => hgenSub (generateKey_contains_fxValue l e ha))
    · trivial

attribute [local irreducible] Oracle.tree Oracle.fxValue Oracle.slLeaf Oracle.slParent Oracle.forsParent Oracle.xmss Oracle.recoverForest Oracle.signLayers Oracle.forsOpen Oracle.slSign Oracle.sfSign Oracle.selection Oracle.hmac Oracle.tweak Oracle.chains Oracle.path Oracle.climb Oracle.forest WotsC.walk WotsC.endpoints in
private theorem interact_row_spec (k : StatefulSecretKey) (keyTrace : Trace)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed)
    (hgen : inputs evalHash (Oracle.fxValue (query .keygen) k Fxmss.root k.layout.depth) ⊆
      keyTrace.map Entry.input)
    (hle : k.layout.depth ≤ 255) (b : Budget) :
    ∀ (fuel : Nat) (t : Transcript) (prog : Program),
      AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash) (interact k b fuel t prog)
  | 0, _, _ => trivial
  | n + 1, t, .finish x => by
      simp only [interact]
      exact auditRowPred_bind
        (auditRowPred_of_ordOnly (ordOnly_verify x.message x.signature x.context k.publicKey.bytes))
        trivial
  | n + 1, t, .hash bs next => by
      simp only [interact]
      split
      · trivial
      · exact ⟨fun h => by simp [ordinary] at h, interact_row_spec k keyTrace evalHash hgood hgen hle b n _ _⟩
  | n + 1, t, .sign req next => by
      simp only [interact]
      rcases req.reserve with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
      · trivial
      · have hbmLen : ∀ {ctx : Bytes} {root : Node} {msg f : Bytes},
            boundMessage ctx root msg = .ok f → 18 ≤ f.length := by
          intro ctx root msg f hbm
          unfold boundMessage at hbm
          split at hbm
          · cases hbm
          · split at hbm
            · cases hbm
            · cases hbm; simp [root.property]; omega
        have hsign : ∀ (qopt : Option UInt64), AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
            (Oracle.sign (query .signing) req.message req.context k qopt req.randomness) := by
          intro qopt
          unfold Oracle.sign
          split
          · exact trivial
          · cases qopt.bind (fun q => k.layout.select q.toNat) with
            | some loc =>
                cases hbm : boundMessage req.context k.publicKey.slRoot req.message with
                | error _ => trivial
                | ok f => exact sfSign_row_spec k keyTrace evalHash hgood hgen hle loc f (hbmLen hbm)
            | none =>
                cases hbm : boundMessage req.context k.publicKey.sfRoot req.message with
                | error _ => trivial
                | ok f =>
                    apply auditRowPred_bind (slSign_row_spec k keyTrace evalHash hgood f (hbmLen hbm) req.randomness)
                    trivial
        exact auditRowPred_bind (hsign _) (interact_row_spec k keyTrace evalHash hgood hgen hle b n _ _)
      · trivial
      · have hbmLen : ∀ {ctx : Bytes} {root : Node} {msg f : Bytes},
            boundMessage ctx root msg = .ok f → 18 ≤ f.length := by
          intro ctx root msg f hbm
          unfold boundMessage at hbm
          split at hbm
          · cases hbm
          · split at hbm
            · cases hbm
            · cases hbm; simp [root.property]; omega
        have hsign : ∀ (qopt : Option UInt64), AuditRowPred evalHash (fun _ => PrivateRowSpec k keyTrace evalHash)
            (Oracle.sign (query .signing) req.message req.context k qopt req.randomness) := by
          intro qopt
          unfold Oracle.sign
          split
          · exact trivial
          · cases qopt.bind (fun q => k.layout.select q.toNat) with
            | some loc =>
                cases hbm : boundMessage req.context k.publicKey.slRoot req.message with
                | error _ => trivial
                | ok f => exact sfSign_row_spec k keyTrace evalHash hgood hgen hle loc f (hbmLen hbm)
            | none =>
                cases hbm : boundMessage req.context k.publicKey.sfRoot req.message with
                | error _ => trivial
                | ok f =>
                    apply auditRowPred_bind (slSign_row_spec k keyTrace evalHash hgood f (hbmLen hbm) req.randomness)
                    trivial
        exact auditRowPred_bind (hsign _) (interact_row_spec k keyTrace evalHash hgood hgen hle b n _ _)

attribute [local irreducible] Oracle.tree Oracle.fxValue Oracle.slLeaf Oracle.slParent Oracle.forsParent Oracle.xmss Oracle.recoverForest Oracle.signLayers Oracle.forsOpen Oracle.slSign Oracle.sfSign Oracle.selection Oracle.hmac Oracle.tweak Oracle.chains Oracle.path Oracle.climb Oracle.forest WotsC.walk WotsC.endpoints in
theorem game_row_spec {l : Layout} (hdepth : l.depth = 8) {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    (hgood : goodSeedConst pk.seed) :
    letI : HashSemantics := world last
    let k := keyFromTape l e
    let keyTrace := ((keyProgram l e).audit evalHash).2
    ∀ row ∈ tr, ordinary row.phase = false → PrivateRowSpec k keyTrace evalHash row.input := by
  have hpk0 := sampled_game_public_key run
  letI : HashSemantics := world last
  have hpk : pk = (keyFromTape l e).publicKey := hpk0
  have hgoodK : goodSeedConst (keyFromTape l e).publicKey.seed := hpk ▸ hgood
  have haudit := audit_of_sample run evalHash (fun row hrow => by
    change (last.answers.lookup row.input).getD _ = row.output
    rw [(sample_lookup run).1 row hrow]; rfl)
  have hgame : AuditRowPred evalHash (fun _ => PrivateRowSpec (keyFromTape l e) ((keyProgram l e).audit evalHash).2 evalHash)
      (game l b A e r) := by
    unfold game
    apply auditRowPred_bind (generateKey_row_spec l e hgoodK)
    have hkeyEq : (keyProgram l e).read evalHash = keyFromTape l e := by
      unfold keyProgram keyFromTape
      rw [read_generateKey, Oracle.generateKey_sha256]
    rw [hkeyEq]
    have hlay : (keyFromTape l e).layout = l := by
      unfold keyFromTape Shrincs.generateKey; rfl
    have hgenK : inputs evalHash (Oracle.fxValue (query .keygen) (keyFromTape l e) Fxmss.root (keyFromTape l e).layout.depth) ⊆
        ((keyProgram l e).audit evalHash).2.map Entry.input := by
      rw [hlay]; exact generateKey_contains_fxValue l e
    apply auditRowPred_bind
    · exact interact_row_spec (keyFromTape l e) ((keyProgram l e).audit evalHash).2 evalHash hgoodK
        hgenK (by rw [hlay]; omega) b
        (b.stateful + b.stateless + b.hash + 1) {} (A r (keyFromTape l e).publicKey.bytes)
    · exact auditRowPred_of_ordOnly (ordOnly_finish _ _)
  dsimp only
  intro row hrow hpriv
  have haudit2 : tr = ((game l b A e r).audit evalHash).2 := congrArg Prod.snd haudit.symm
  rw [haudit2] at hrow
  exact auditRowPred_mem hgame row hrow hpriv

/-- Normalize the parent alternative of honestEdge_of_slAddr at a known
    FORS path or sibling. The private row bounds exclude height 14 and
    the second preimage of doubling modulo 2^32. -/
theorem PrivateRowSpec.fors_parent_step
    {k : StatefulSecretKey} {keyTrace : Trace} {H : Bytes → Digest} {a : Bytes}
    (spec : PrivateRowSpec k keyTrace H a)
    {s : Stateless.Site} (hkp : s.keypair < 2^32)
    {h q j : Nat} (hh : h ≤ Params.forsHeight) (hj : j < 2^32)
    (path : j = q ∨ j = (if q % 2 = 0 then q + 1 else q - 1))
    {kp height i : Nat} {v r : Node} (pos : 0 < height)
    (role : StatelessRole.forsTree s.keypair.toUInt32 h.toUInt32 j.toUInt32 =
      .forsTree kp.toUInt32 (height - 1).toUInt32 (2 * i).toUInt32)
    (child : a = paddedSeed k.publicKey.seed ++ statelessAddressBytes s.position
      (.forsTree kp.toUInt32 height.toUInt32 i.toUInt32) ++ (v.val ++ r.val)) :
    h < Params.forsHeight ∧ j = 2 * (q / 2) ∧
      (j = q ↔ q % 2 = 0) ∧
      a = paddedSeed k.publicKey.seed ++ statelessAddressBytes s.position
        (.forsTree s.keypair.toUInt32 (h + 1).toUInt32 (q / 2).toUInt32) ++
        (v.val ++ r.val) ∧
      r = (Oracle.tree (forsLeafQ .signing k.publicKey.seed k.skSeed s)
        (Oracle.forsParent (query .signing) k.publicKey.seed s) h
          (2 * (q / 2) + 1)).read H := by
  have nc : ¬ IsControlOrRootInput k.publicKey.seed a := by
    intro hctrl
    have alen : a.length = 118 := by
      have hp : (paddedSeed k.publicKey.seed).length = 64 := by
        simp [paddedSeed, k.publicKey.seed.property]
      have ha : (statelessAddressBytes s.position
          (.forsTree kp.toUInt32 height.toUInt32 i.toUInt32)).length = 22 := rfl
      rw [child]
      simp [hp,ha,v.property,r.property]
    rcases hctrl with ⟨p,m,c,eq⟩ | ⟨x,y,hx,hy,eq⟩ | ⟨_,_,_,eq⟩ |
        ⟨_,_,_,_,eq⟩ | ⟨_,_,eq⟩
    · have hp : (paddedSeed k.publicKey.seed).length = 64 := by
        simp [paddedSeed, k.publicKey.seed.property]
      have ha : (addressBytes p .grind).length = 22 := rfl
      simp [eq,grindInput,hp,ha,m.property] at alen
    · simp [eq,hx,hy,k.publicKey.seed.property] at alen
    all_goals
      exact addr_tag_ne_of_padded rfl rfl (by
        simp [statelessAddressBytes,addressBytes,packAddress_tag,
          StatelessRole.fields,StatefulRole.fields]) (child.symm.trans eq)
  obtain ⟨hk,ht,hi⟩ := StatelessRole.forsTree.inj role
  have ht' : height.toUInt32 = (h + 1).toUInt32 := by
    apply UInt32.toNat_inj.mp
    have eq := congrArg UInt32.toNat ht
    simp only [UInt32.toNat_ofNat'] at eq ⊢
    calc
      _ = ((height - 1) % 2^32 + 1) % 2^32 := by
        rw [Nat.mod_add_mod, Nat.sub_add_cancel pos]
      _ = _ := by rw [← eq, Nat.mod_add_mod]
  let p := i % 2^32
  have hp : p < 2^32 := Nat.mod_lt _ (by decide)
  have hp' : p.toUInt32 = i.toUInt32 := by
    apply UInt32.toNat_inj.mp
    simp [p, UInt32.toNat_ofNat']
  rw [← hk,ht',← hp'] at child
  obtain ⟨top,small,right⟩ := (spec nc).2.2.2.2.1 s (h+1) p v r (Nat.succ_pos _)
    (by simp only [Params.forsHeight] at hh; omega) hkp hp child
  have dbl : j = 2 * p := by
    have eq := congrArg UInt32.toNat hi
    simp only [UInt32.toNat_ofNat',Nat.mod_eq_of_lt hj] at eq
    rw [Nat.mul_mod, Nat.mod_eq_of_lt (by decide : 2 < 2^32)] at eq
    exact eq.trans (Nat.mod_eq_of_lt small)
  have hpq : p = q / 2 ∧ (j = q ↔ q % 2 = 0) := by
    split at path <;> omega
  rw [hpq.1] at child right dbl
  exact ⟨top,dbl,hpq.2,child,right⟩

/-! ### 3b. `honestEdge_published_imp_released` and `prior_hit_not_released_earlier` -/

def goodPriorTape (e : Fin (2 ^ 384)) (ds : List Digest) : Prop :=
  goodSeedConst (seedNode (splitSeed e).2.2) ∧
  tapeTruncDistinct ds = true ∧
  (⟨List.replicate 16 0, by decide⟩ : Node) ∉ ds.map truncate16

private theorem lookup_mem_snd {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {a : α} {b : β}, xs.lookup a = some b → (a, b) ∈ xs
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: xs, a, b, h => by
      simp only [List.lookup] at h
      split at h
      · next heq =>
          cases Option.some.inj h
          have : a = k := beq_iff_eq.mp heq
          subst this; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (lookup_mem_snd h)

private theorem table_answer_mem_ds {s next : Table} {a : Bytes} {d : Digest} {ds : List Digest}
    (hans : s.answer a = some (d, next))
    (hA : ∀ x ∈ s.answers, x.2 ∈ ds)
    (hF : ∀ y ∈ s.fresh, y ∈ ds) :
    (∀ x ∈ next.answers, x.2 ∈ ds) ∧ (∀ y ∈ next.fresh, y ∈ ds) ∧ d ∈ ds := by
  unfold Table.answer at hans
  cases hl : s.answers.lookup a with
  | some d' =>
      simp only [hl, Option.some.injEq, Prod.mk.injEq] at hans
      rcases hans with ⟨rfl, rfl⟩
      exact ⟨hA, hF, hA (a, d') (lookup_mem_snd hl)⟩
  | none =>
      cases hf : s.fresh with
      | nil => simp [hl, hf] at hans
      | cons d' rest' =>
          simp only [hl, hf, Option.some.injEq, Prod.mk.injEq] at hans
          rcases hans with ⟨rfl, rfl⟩
          have hd' : d' ∈ ds := hF d' (by rw [hf]; exact List.mem_cons_self)
          refine ⟨fun x hx => ?_, fun y hy => hF y (by rw [hf]; exact List.mem_cons_of_mem _ hy), hd'⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hd'
          · exact hA x hx'

private theorem sample_outputs_mem_ds_aux {p : Query α} {s last : Table} {v : α} {tr : Trace}
    {ds : List Digest}
    (hA : ∀ x ∈ s.answers, x.2 ∈ ds)
    (hF : ∀ y ∈ s.fresh, y ∈ ds)
    (run : p.sample s = some (v, tr, last)) :
    ∀ row ∈ tr, row.output ∈ ds := by
  induction p generalizing s last v tr with
  | done _ =>
      cases run
      intro row hrow
      cases hrow
  | ask role a next ih =>
      simp only [Query.sample, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
      obtain ⟨⟨d, mid⟩, hans, ⟨v', es, fin⟩, hsub, heq⟩ := run
      cases heq
      obtain ⟨hA', hF', hd⟩ := table_answer_mem_ds hans hA hF
      intro row hrow
      rcases List.mem_cons.mp hrow with rfl | hmem
      · exact hd
      · exact ih d hA' hF' hsub row hmem

theorem sample_outputs_mem_ds {p : Query α} {ds : List Digest} {v : α} {tr : Trace} {last : Table}
    (run : p.sample ⟨[], ds⟩ = some (v, tr, last)) :
    ∀ row ∈ tr, row.output ∈ ds :=
  sample_outputs_mem_ds_aux (fun _ hx => by cases hx) (fun _ hy => hy) run

theorem trunc_world_eq_imp_input_eq
    {p : Query α} {ds : List Digest} {v : α} {tr : Trace} {last : Table}
    (htd : tapeTruncDistinct ds = true)
    (hnz : (⟨List.replicate 16 0, by decide⟩ : Node) ∉ ds.map truncate16)
    (run : p.sample ⟨[], ds⟩ = some (v, tr, last))
    {row : Entry} (hrow : row ∈ tr) (hrowDs : row.output ∈ ds)
    {a : Bytes} (heq : truncate16 ((world last).digest a) = truncate16 row.output) :
    a = row.input := by
  have inv0 : TruncUniqueTable ⟨[], ds⟩ :=
    ⟨htd, fun _ _ _ _ h₁ => by simp [List.lookup] at h₁, fun _ _ h => by simp [List.lookup] at h⟩
  obtain ⟨invLast, hlook, _⟩ := sample_truncUnique inv0 run
  have hrowL := hlook row hrow
  cases haL : last.answers.lookup a with
  | none =>
      exfalso
      have hdef : (world last).digest a = ⟨List.replicate 32 0, by simp⟩ := by
        change (last.answers.lookup a).getD ⟨List.replicate 32 0, by simp⟩ = ⟨List.replicate 32 0, by simp⟩
        rw [haL]; rfl
      rw [hdef] at heq
      have htrDef : truncate16 ⟨List.replicate 32 0, by simp⟩ = ⟨List.replicate 16 0, by decide⟩ := by
        apply Subtype.ext; decide
      rw [htrDef] at heq
      exact hnz (heq ▸ List.mem_map.mpr ⟨row.output, hrowDs, rfl⟩)
  | some d' =>
      have hd' : (world last).digest a = d' := by
        change (last.answers.lookup a).getD ⟨List.replicate 32 0, by simp⟩ = d'
        rw [haL]; rfl
      rw [hd'] at heq
      exact invLast.cacheInj a row.input d' row.output haL hrowL heq

theorem private_mem_of_stopDisj
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    {stopPast : Trace} {role : Phase} {a : Bytes}
    (stopDisj :
      letI : HashSemantics := world last
      jointStopped (released pk (bitcoinSchedule l b A e r)) (game l b A e r) ⟨[], ds⟩ [] =
        .hiddenHit stopPast role a ∨
      jointStopped (released pk (bitcoinSchedule l b A e r)) (game l b A e r) ⟨[], ds⟩ [] =
        .prequeryReuse stopPast role a) :
    ∃ row ∈ tr, ordinary row.phase = false ∧ row.input = a := by
  letI : HashSemantics := world last
  rcases stopDisj with hit | reuse
  · have hct : CacheTraceExact ⟨[], ds⟩ [] :=
      ⟨fun _ h => by simp [List.lookup] at h, fun _ h => by cases h⟩
    obtain ⟨earlier, heMem, heIn, hePriv⟩ :=
      joint_hidden_prior_row (released pk (bitcoinSchedule l b A e r)) hct hit
    obtain ⟨before, _, _, split, pastEq, _, _⟩ :=
      joint_stop_sample_row (released pk (bitcoinSchedule l b A e r)) run (Or.inl hit)
    have hmemTr : earlier ∈ tr := by
      rw [split]
      have hbef : earlier ∈ before := by
        rw [← List.reverse_reverse before]; exact List.mem_reverse.mpr (by simpa [pastEq] using heMem)
      exact List.mem_append_left _ hbef
    exact ⟨earlier, hmemTr, hePriv, heIn⟩
  · obtain ⟨_, row, _, split, _, rRole, rIn⟩ :=
      joint_stop_sample_row (released pk (bitcoinSchedule l b A e r)) run (Or.inr reuse)
    obtain ⟨hpriv, _⟩ := joint_prequery_prior_public (released pk (bitcoinSchedule l b A e r)) reuse
    exact ⟨row, by rw [split]; simp, by rw [rRole]; exact hpriv, rIn⟩

def RootOrSelSpec (k : StatefulSecretKey) (evalHash : Bytes → Digest) (a : Bytes) : Prop :=
  (∀ (r : Node) (inner : Digest),
    a = r.val ++ k.publicKey.seed.val ++ inner.val ++ [0, 0, 0, 0] →
    ∃ (rand : Option Node) (framed : Bytes),
      18 ≤ framed.length ∧
      (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 0)
        ((rand.getD k.publicKey.seed).val ++ framed)).read evalHash = r ∧
      (a = r.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ framed ∨
       inner = evalHash (r.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ framed))) ∧
  (∀ (pos : Position) (j : Nat) (l r : Node), j < 2 ^ 32 →
    a = paddedSeed k.publicKey.seed ++ statelessAddressBytes pos (.xmss Params.xmssHeight.toUInt32 j.toUInt32) ++ (l.val ++ r.val) →
    r = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed pos)
      (Oracle.slParent (query .signing) k.publicKey.seed pos) (Params.xmssHeight - 1) (2 * j + 1)).read evalHash) ∧
  (∀ (l r : Node), 0 < k.layout.depth →
    a = paddedSeed k.publicKey.seed ++ addressBytes Fxmss.root.position .tree ++ (l.val ++ r.val) →
    r = (Oracle.fxValue (query .keygen) k (Fxmss.child Fxmss.root 1) (k.layout.depth - 1)).read evalHash)

private theorem rootOrSel_empty (k : StatefulSecretKey) (evalHash : Bytes → Digest) {a : Bytes}
    (h1 : ∀ (r : Node) (inner : Digest), a ≠ r.val ++ k.publicKey.seed.val ++ inner.val ++ [0, 0, 0, 0])
    (h2 : ∀ (pos : Position) (j : Nat) (l r : Node), j < 2 ^ 32 →
      a ≠ paddedSeed k.publicKey.seed ++ statelessAddressBytes pos (.xmss Params.xmssHeight.toUInt32 j.toUInt32) ++ (l.val ++ r.val))
    (h3 : ∀ (l r : Node), 0 < k.layout.depth →
      a ≠ paddedSeed k.publicKey.seed ++ addressBytes Fxmss.root.position .tree ++ (l.val ++ r.val)) :
    RootOrSelSpec k evalHash a :=
  ⟨fun r inner eq => False.elim (h1 r inner eq),
   fun pos j l r hj eq => False.elim (h2 pos j l r hj eq),
   fun l r hpos eq => False.elim (h3 l r hpos eq)⟩

private theorem rootOrSel_of_padded_other (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) {a addr payload : Bytes}
    (ha : a = paddedSeed k.publicKey.seed ++ addr ++ payload)
    (hnotXmss : ∀ (pos : Position) (j : Nat) (l r : Node), j < 2 ^ 32 →
      paddedSeed k.publicKey.seed ++ addr ++ payload ≠
        paddedSeed k.publicKey.seed ++ statelessAddressBytes pos (.xmss Params.xmssHeight.toUInt32 j.toUInt32) ++ (l.val ++ r.val))
    (hnotRoot : ∀ (l r : Node), 0 < k.layout.depth →
      paddedSeed k.publicKey.seed ++ addr ++ payload ≠
        paddedSeed k.publicKey.seed ++ addressBytes Fxmss.root.position .tree ++ (l.val ++ r.val)) :
    RootOrSelSpec k evalHash a := by
  refine rootOrSel_empty k evalHash ?_ ?_ ?_
  · intro r inner eq
    exact ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using (ha.symm.trans eq).symm)
  · intro pos j l r hj eq
    exact hnotXmss pos j l r hj (ha.symm.trans eq)
  · intro l r hpos eq
    exact hnotRoot l r hpos (ha.symm.trans eq)

private theorem rootOrSel_of_rSeed (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) {r : Node} {tail a : Bytes}
    (hnotSel : ∀ (r' : Node) (inner : Digest), a ≠ r'.val ++ k.publicKey.seed.val ++ inner.val ++ [0, 0, 0, 0])
    (ha : a = r.val ++ k.publicKey.seed.val ++ tail) :
    RootOrSelSpec k evalHash a := by
  refine rootOrSel_empty k evalHash hnotSel ?_ ?_
  · intro pos j l r' _ eq
    exact ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using ha.symm.trans eq)
  · intro l r' _ eq
    exact ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using ha.symm.trans eq)

private theorem hmac_rootOrSel_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (role : Phase) (key : Node) (padByte : UInt8)
    (hpad : padByte = 0 ∨ padByte = 255) (msg : Bytes) :
    AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
      (Oracle.hmac (query role) (key.val ++ List.replicate 48 padByte) msg) := by
  have hcheck : ∀ (xorByte : UInt8) (tail : Bytes), xorByte = 0x36 ∨ xorByte = 0x5c →
      RootOrSelSpec k evalHash (((key.val ++ List.replicate 48 padByte).map (· ^^^ xorByte)) ++ tail) := by
    intro xorByte tail hxor
    refine rootOrSel_empty k evalHash ?_ ?_ ?_
    · intro r inner eq
      exact ne_hmac_of_rSeed hpad hxor hgood tail (inner.val ++ [0, 0, 0, 0]) (by simpa [List.append_assoc] using eq)
    · intro pos j l r _ eq
      have hne0 : padByte ^^^ xorByte ≠ 0 := by rcases hpad with rfl | rfl <;> rcases hxor with rfl | rfl <;> decide
      exact ne_hmacPad_of_paddedSeed (seed := k.publicKey.seed) (prf := key) hne0 tail _ (by simpa [List.append_assoc] using eq)
    · intro l r _ eq
      have hne0 : padByte ^^^ xorByte ≠ 0 := by rcases hpad with rfl | rfl <;> rcases hxor with rfl | rfl <;> decide
      exact ne_hmacPad_of_paddedSeed (seed := k.publicKey.seed) (prf := key) hne0 tail _ (by simpa [List.append_assoc] using eq)
  unfold Oracle.hmac
  apply auditRowPred_bind
  · exact ⟨fun _ => hcheck 0x36 _ (Or.inl rfl), trivial⟩
  · exact ⟨fun _ => hcheck 0x5c _ (Or.inr rfl), trivial⟩

private theorem sfLeaf_rootOrSel_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (role : Phase) (loc : Location) :
    AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
      (Oracle.sfLeaf (query role) k loc) := by
  unfold Oracle.sfLeaf
  apply auditRowPred_bind
  · apply auditRowPred_mapM
    intro c
    apply auditRowPred_bind
    · unfold Oracle.sfSecret
      exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
        (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]) eq)
        (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields]) eq), trivial⟩
    · apply auditRowPred_walk
      intro j v; unfold Oracle.sfStep
      exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
        (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]) eq)
        (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields]) eq), trivial⟩
  · exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
      (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]) eq)
      (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields]) eq), trivial⟩

private theorem fxValue_rootOrSel_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (hle255 : k.layout.depth ≤ 255) (role : Phase) :
    ∀ (n : Nat) (loc : Location), loc.depth + n = k.layout.depth → loc.index < 2 ^ loc.depth →
      AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
        (Oracle.fxValue (query role) k loc n)
  | 0, loc, _, _ => sfLeaf_rootOrSel_spec k evalHash hgood role loc
  | m + 1, loc, hsum, hidx => by
      letI : HashSemantics := ⟨evalHash⟩
      simp only [Oracle.fxValue]; split
      · exact sfLeaf_rootOrSel_spec k evalHash hgood role loc
      · have h0lt : (Fxmss.child loc 0).index < 2 ^ (Fxmss.child loc 0).depth := by
          simp only [Fxmss.child, Nat.pow_succ]; omega
        have h1lt : (Fxmss.child loc 1).index < 2 ^ (Fxmss.child loc 1).depth := by
          simp only [Fxmss.child, Nat.pow_succ]; omega
        apply auditRowPred_bind (fxValue_rootOrSel_spec k evalHash hgood hle255 role m (Fxmss.child loc 0) (by simp [Fxmss.child]; omega) h0lt)
        apply auditRowPred_bind (fxValue_rootOrSel_spec k evalHash hgood hle255 role m (Fxmss.child loc 1) (by simp [Fxmss.child]; omega) h1lt)
        unfold parentHash
        refine ⟨fun _ => ⟨fun _ _ eq => False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq.symm)),
          fun _ _ _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]) eq),
          fun l r hpos eq => ?_⟩, trivial⟩
        obtain ⟨ha, hpl⟩ := addr_eq_extract rfl rfl eq
        have h16r := congrArg (List.drop 16) hpl
        rw [List.drop_left' ((Oracle.fxValue (query role) k (Fxmss.child loc 0) m).read evalHash).property,
          List.drop_left' l.property] at h16r
        have hr : (Oracle.fxValue (query role) k (Fxmss.child loc 1) m).read evalHash = r := Subtype.ext h16r
        have h0 := congrArg (fun bs => bs[0]?) ha
        simp only [addressBytes, packAddress, Position.bytes, Location.position, Fxmss.root,
          List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h0
        have hlocD : loc.depth = 0 := by
          have := congrArg UInt8.toNat h0
          simp only [UInt8.toNat_ofNat'] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this
          omega
        have hlocI : loc.index = 0 := by rw [hlocD] at hidx; simp at hidx; omega
        have hlocEq : loc = Fxmss.root := by cases loc; simp [Fxmss.root] at hlocD hlocI ⊢; exact ⟨hlocD, hlocI⟩
        have hm : m = k.layout.depth - 1 := by omega
        subst hlocEq; subst hm
        rw [← hr]
        exact (@fxValue_read_eq_value ⟨evalHash⟩ role k (k.layout.depth - 1) (Fxmss.child Fxmss.root 1)).trans
          (@fxValue_read_eq_value ⟨evalHash⟩ .keygen k (k.layout.depth - 1) (Fxmss.child Fxmss.root 1)).symm

private theorem fxOpening_rootOrSel_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (hle255 : k.layout.depth ≤ 255) (loc : Location) :
    ∀ (n : Nat) (cur : Location), cur.depth + n = k.layout.depth → cur.index < 2 ^ cur.depth →
      AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
        (Oracle.fxOpening (query .signing) k loc cur n)
  | 0, _, _, _ => trivial
  | m + 1, cur, hsum, hidx => by
      simp only [Oracle.fxOpening]
      split
      · trivial
      · have h0lt : (Fxmss.child cur 0).index < 2 ^ (Fxmss.child cur 0).depth := by
          simp only [Fxmss.child, Nat.pow_succ]; omega
        have h1lt : (Fxmss.child cur 1).index < 2 ^ (Fxmss.child cur 1).depth := by
          simp only [Fxmss.child, Nat.pow_succ]; omega
        have hbit : (loc.index.testBit (loc.depth - (cur.depth + 1))).toNat = 0 ∨
            (loc.index.testBit (loc.depth - (cur.depth + 1))).toNat = 1 := by
          cases loc.index.testBit (loc.depth - (cur.depth + 1)) <;> simp
        have hneg : (!loc.index.testBit (loc.depth - (cur.depth + 1))).toNat = 0 ∨
            (!loc.index.testBit (loc.depth - (cur.depth + 1))).toNat = 1 := by
          cases loc.index.testBit (loc.depth - (cur.depth + 1)) <;> simp
        have hclt : ∀ b : Bool, (Fxmss.child cur b.toNat).index < 2 ^ (Fxmss.child cur b.toNat).depth := by
          intro b; cases b <;> simpa using (by first | exact h0lt | exact h1lt)
        apply auditRowPred_bind (fxOpening_rootOrSel_spec k evalHash hgood hle255 loc m
          (Fxmss.child cur (loc.index.testBit (loc.depth - (cur.depth + 1))).toNat)
          (by simp [Fxmss.child]; omega) (hclt _))
        cases (Oracle.fxOpening (query .signing) k loc
            (Fxmss.child cur (loc.index.testBit (loc.depth - (cur.depth + 1))).toNat) m).read evalHash with
        | none => trivial
        | some _ =>
            apply auditRowPred_bind (fxValue_rootOrSel_spec k evalHash hgood hle255 .signing m
              (Fxmss.child cur (!loc.index.testBit (loc.depth - (cur.depth + 1))).toNat)
              (by simp [Fxmss.child]; omega) (hclt _))
            trivial

private theorem sfSign_rootOrSel_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (hle255 : k.layout.depth ≤ 255) (loc : Location) (f : Bytes) (hf : 18 ≤ f.length) :
    AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
      (Oracle.sfSign (query .signing) k loc f) := by
  unfold Oracle.sfSign
  apply auditRowPred_bind (hmac_rootOrSel_spec k evalHash hgood .signing k.skPrf 255 (Or.inr rfl) _)
  let r := (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
    (k.publicKey.seed.val ++ loc.position.bytes ++ f)).read evalHash
  apply auditRowPred_bind
  · unfold messageHash
    apply auditRowPred_bind
    · refine ⟨fun _ => rootOrSel_of_rSeed k evalHash hgood (r := r) (tail := k.publicKey.sfRoot.val ++ loc.position.bytes ++ f) (fun r' inner eq => ?_) (by simp [r, List.append_assoc]), trivial⟩
      have := congrArg List.length eq
      have hplen : loc.position.bytes.length = 9 := by simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes]
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      have hrL : r.val.length = 16 := r.property
      have hsL : k.publicKey.seed.val.length = 16 := k.publicKey.seed.property
      have hsfL : k.publicKey.sfRoot.val.length = 16 := k.publicKey.sfRoot.property
      have hr'L : r'.val.length = 16 := r'.property
      have hiL : inner.val.length = 32 := inner.property
      change r.val.length + k.publicKey.seed.val.length + k.publicKey.sfRoot.val.length + loc.position.bytes.length + f.length =
        r'.val.length + k.publicKey.seed.val.length + inner.val.length + 4 at this
      rw [hrL, hsL, hsfL, hplen, hr'L, hiL] at this
      omega
    · refine ⟨fun _ => rootOrSel_of_rSeed k evalHash hgood (r := r) (tail := (evalHash (r.val ++ k.publicKey.seed.val ++ k.publicKey.sfRoot.val ++ loc.position.bytes ++ f)).val ++ loc.position.bytes) (fun r' inner eq => ?_) (by simp [r, List.append_assoc, Shared.read_query]), trivial⟩
      have := congrArg List.length eq
      have hplen : loc.position.bytes.length = 9 := by simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes]
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      have hrL : r.val.length = 16 := r.property
      have hsL : k.publicKey.seed.val.length = 16 := k.publicKey.seed.property
      have hmL : (evalHash (r.val ++ k.publicKey.seed.val ++ k.publicKey.sfRoot.val ++ loc.position.bytes ++ f)).val.length = 32 := (evalHash _).property
      have hr'L : r'.val.length = 16 := r'.property
      have hiL : inner.val.length = 32 := inner.property
      change r.val.length + k.publicKey.seed.val.length + (evalHash _).val.length + loc.position.bytes.length =
        r'.val.length + k.publicKey.seed.val.length + inner.val.length + 4 at this
      rw [hrL, hsL, hmL, hplen, hr'L, hiL] at this
      omega
  · apply auditRowPred_bind
    · have hgr : ∀ (dig : Digest) (n start : Nat), AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
          (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) k.publicKey.seed loc.position dig j) start n) := by
        intro dig n; induction n with
        | zero => intro _; trivial
        | succ m ih =>
            intro start; simp only [Oracle.grind]
            apply auditRowPred_bind
            · unfold grindHash; refine ⟨fun _ => rootOrSel_empty k evalHash ?_ ?_ ?_, trivial⟩
              · intro r' inner eq
                unfold grindInput at eq
                exact ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq.symm)
              · intro pos j l r' _ eq
                have := congrArg List.length eq
                have hp1 : (packAddress loc.position StatefulRole.grind.fields).length = 22 := rfl
                have hp2 : (packAddress pos (StatelessRole.xmss Params.xmssHeight.toUInt32 j.toUInt32).fields).length = 22 := rfl
                unfold grindInput at this
                simp [paddedSeed, addressBytes, statelessAddressBytes, k.publicKey.seed.property, l.property, r'.property, dig.property, hp1, hp2] at this
              · intro l r' _ eq
                have := congrArg List.length eq
                have hp1 : (packAddress loc.position StatefulRole.grind.fields).length = 22 := rfl
                have hp2 : (packAddress Fxmss.root.position StatefulRole.tree.fields).length = 22 := rfl
                unfold grindInput at this
                simp [paddedSeed, addressBytes, k.publicKey.seed.property, l.property, r'.property, dig.property, hp1, hp2] at this
            · cases (wotsDigits <$> grindHash (query .signing) k.publicKey.seed loc.position dig start.toUInt16).read evalHash with
              | some _ => trivial
              | none => exact ih (start + 1)
      exact hgr _ 65536 0
    · cases (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) k.publicKey.seed loc.position _ j) 0 65536).read evalHash with
      | none => trivial
      | some g =>
          apply auditRowPred_bind (fxOpening_rootOrSel_spec k evalHash hgood hle255 loc k.layout.depth Fxmss.root (by simp [Fxmss.root]) (by simp [Fxmss.root]))
          cases (Oracle.fxOpening (query .signing) k loc Fxmss.root k.layout.depth).read evalHash with
          | none => trivial
          | some _ =>
              apply auditRowPred_bind
              · apply auditRowPred_chains
                · intro c; unfold Oracle.sfSecret
                  exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
                    (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]) eq)
                    (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields]) eq), trivial⟩
                · intro c j v; unfold Oracle.sfStep
                  exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
                    (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]) eq)
                    (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields]) eq), trivial⟩
              · trivial

private theorem slLeaf_rootOrSel_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (role : Phase) (p : Position) (kp : Nat) :
    AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
      (Oracle.slLeaf (query role) k.publicKey.seed k.skSeed p kp) := by
  unfold Oracle.slLeaf
  apply auditRowPred_bind
  · apply auditRowPred_mapM
    intro c
    apply auditRowPred_bind
    · unfold Oracle.slSecret Oracle.tweak
      exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
        (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)
        (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq), trivial⟩
    · apply auditRowPred_walk
      intro j v; unfold Oracle.slStep Oracle.tweak
      exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
        (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)
        (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq), trivial⟩
  · unfold Oracle.tweak
    exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
      (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)
      (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq), trivial⟩

private theorem slParent_rootOrSel_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (role : Phase) (p : Position) (h j : Nat)
    (hle : h ≤ Params.xmssHeight) (hj : j < 2 ^ 32) (l r : Node)
    (hr : h = Params.xmssHeight →
      r = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
        (Oracle.slParent (query .signing) k.publicKey.seed p) (Params.xmssHeight - 1) (2 * j + 1)).read evalHash) :
    AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
      (Oracle.slParent (query role) k.publicKey.seed p h j l r) := by
  unfold Oracle.slParent Oracle.tweak
  refine ⟨fun _ => ⟨fun _ _ eq => False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq.symm)),
    fun p' j' l' r' hj' eq => ?_,
    fun _ _ _ eq => False.elim (addr_tag_ne_of_padded rfl rfl (by
      simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq)⟩, trivial⟩
  obtain ⟨ha, hpl⟩ := addr_eq_extract rfl rfl eq
  obtain ⟨rfl, _, _, hw2, hw3⟩ := statelessAddressBytes_injective ha
  simp only [StatelessRole.fields] at hw2 hw3
  have hh : h = Params.xmssHeight := by
    have := congrArg UInt32.toNat hw2
    simp only [UInt32.toNat_ofNat', Params.xmssHeight] at this hle ⊢
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have hjEq : j = j' := by
    have := congrArg UInt32.toNat hw3
    simp only [UInt32.toNat_ofNat'] at this
    rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at this
    exact this
  subst hjEq
  have h16r := congrArg (List.drop 16) hpl
  rw [List.drop_left' (by simp [l.property]), List.drop_left' (by simp [l'.property])] at h16r
  have hrEq : r = r' := Subtype.ext h16r
  rw [← hrEq]
  exact hr hh

private theorem slTree_read_phase_indep_local (evalHash : Bytes → Digest)
    (r1 r2 : Phase) (seed skSeed : Node) (p : Position) :
    ∀ (h j : Nat),
      (Oracle.tree (Oracle.slLeaf (query r1) seed skSeed p)
        (Oracle.slParent (query r1) seed p) h j).read evalHash =
      (Oracle.tree (Oracle.slLeaf (query r2) seed skSeed p)
        (Oracle.slParent (query r2) seed p) h j).read evalHash
  | 0, j => by
      have hmap : ∀ (xs : List Nat),
          (xs.mapM (fun c => Oracle.slSecret (query r1) seed skSeed ⟨p, j⟩ c >>= fun v =>
            WotsC.walk (Oracle.slStep (query r1) seed ⟨p, j⟩ c) 0 v 15)).read evalHash =
          (xs.mapM (fun c => Oracle.slSecret (query r2) seed skSeed ⟨p, j⟩ c >>= fun v =>
            WotsC.walk (Oracle.slStep (query r2) seed ⟨p, j⟩ c) 0 v 15)).read evalHash := by
        intro xs; induction xs with
        | nil => rfl
        | cons c cs ih =>
            have hw : ∀ (st : Nat) (v : Node) (n : Nat),
                (WotsC.walk (Oracle.slStep (query r1) seed ⟨p, j⟩ c) st v n).read evalHash =
                (WotsC.walk (Oracle.slStep (query r2) seed ⟨p, j⟩ c) st v n).read evalHash := by
              intro st v n; induction n generalizing st v with
              | zero => rfl
              | succ m ihm => simp [WotsC.walk, Oracle.slStep, Oracle.tweak, Shared.read_bind, Shared.read_query, ihm]
            have hhead : (Oracle.slSecret (query r1) seed skSeed ⟨p, j⟩ c >>= fun v =>
                  WotsC.walk (Oracle.slStep (query r1) seed ⟨p, j⟩ c) 0 v 15).read evalHash =
                (Oracle.slSecret (query r2) seed skSeed ⟨p, j⟩ c >>= fun v =>
                  WotsC.walk (Oracle.slStep (query r2) seed ⟨p, j⟩ c) 0 v 15).read evalHash := by
              simp [Oracle.slSecret, Oracle.tweak, Shared.read_bind, Shared.read_query, hw]
            simp only [List.mapM_cons, Shared.read_bind, Shared.read_pure, hhead, ih]
      simp [Oracle.tree, Oracle.slLeaf, Oracle.tweak, Shared.read_bind, Shared.read_map, Shared.read_query, hmap]
  | m + 1, j => by
      simp [Oracle.tree, Oracle.slParent, Oracle.tweak, Shared.read_bind, Shared.read_map, Shared.read_query,
        slTree_read_phase_indep_local evalHash r1 r2 seed skSeed p m]

private theorem slTree_rootOrSel_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (role : Phase) (p : Position) :
    ∀ (h j : Nat), h ≤ Params.xmssHeight → j < 2 ^ (Params.xmssHeight - h) →
      AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
        (Oracle.tree (Oracle.slLeaf (query role) k.publicKey.seed k.skSeed p)
          (Oracle.slParent (query role) k.publicKey.seed p) h j)
  | 0, j, _, _ => slLeaf_rootOrSel_spec k evalHash hgood role p j
  | m + 1, j, hle, hj => by
      simp only [Oracle.tree]
      have hpow : 2 ^ (Params.xmssHeight - m) = 2 * 2 ^ (Params.xmssHeight - (m + 1)) := by
        rw [← Nat.pow_succ']; congr 1; simp only [Params.xmssHeight] at hle ⊢; omega
      apply auditRowPred_bind (slTree_rootOrSel_spec k evalHash hgood role p m (2 * j) (by omega) (by omega))
      apply auditRowPred_bind (slTree_rootOrSel_spec k evalHash hgood role p m (2 * j + 1) (by omega) (by omega))
      have hj32 : j < 2 ^ 32 := by
        have : 2 ^ (Params.xmssHeight - (m + 1)) ≤ 2 ^ 32 :=
          Nat.pow_le_pow_right (by omega) (by simp [Params.xmssHeight]; omega)
        omega
      exact slParent_rootOrSel_spec k evalHash hgood role p (m + 1) j hle hj32 _ _
        (fun hm => by
          have : m = Params.xmssHeight - 1 := by omega
          subst this
          rw [slTree_read_phase_indep_local evalHash role .signing k.publicKey.seed k.skSeed p])

private theorem fors_rootOrSel_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (s : Stateless.Site) :
    (∀ idx, AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
      (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed s idx)) ∧
    (∀ sel flat, AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
      (Oracle.recoverForest (query .signing) k.publicKey.seed sel flat)) := by
  have hleaf : ∀ bot j, AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
      (forsLeafQ .signing k.publicKey.seed k.skSeed bot j) := by
    intro bot j; unfold forsLeafQ Oracle.forsHash Oracle.tweak
    apply auditRowPred_bind
    · exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
        (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)
        (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq), trivial⟩
    · exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
        (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)
        (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq), trivial⟩
  have hpar : ∀ bot h i l r, AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
      (Oracle.forsParent (query .signing) k.publicKey.seed bot h i l r) := by
    intro bot h i l r; unfold Oracle.forsParent Oracle.forsHash Oracle.tweak
    exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
      (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)
      (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq), trivial⟩
  refine ⟨fun idx => ?_, fun sel flat => ?_⟩
  · unfold Oracle.forsOpen
    apply auditRowPred_bind
    · unfold Oracle.tweak
      exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
        (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)
        (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq), trivial⟩
    · apply auditRowPred_bind (auditRowPred_path (hleaf s) (hpar s) Params.forsHeight 0 idx)
      trivial
  · unfold Oracle.recoverForest
    have hfor : ∀ is sig, AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
        (Oracle.forest (query .signing) k.publicKey.seed sel.bottom is sig) := by
      intro is; induction is with
      | nil => intro sig; cases sig <;> trivial
      | cons i is ih =>
          intro sig; cases sig with
          | nil => trivial
          | cons v vs =>
              simp only [Oracle.forest]
              apply auditRowPred_bind
              · unfold Oracle.forsHash Oracle.tweak
                exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
                  (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)
                  (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq), trivial⟩
              · apply auditRowPred_bind (auditRowPred_climb (hpar sel.bottom) _ 0 i _)
                apply auditRowPred_bind (ih _)
                trivial
    apply auditRowPred_bind (hfor sel.indices flat)
    unfold Oracle.tweak
    exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
      (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)
      (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq), trivial⟩

attribute [local irreducible] Oracle.slLeaf Oracle.slParent Oracle.slSecret Oracle.slStep WotsC.walk in
private theorem xmss_climb_rootOrSel_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (p : Position) :
    ∀ (xs : List Node) (h i : Nat) (v : Node),
      h + xs.length ≤ Params.xmssHeight →
      i < 2 ^ (Params.xmssHeight - h) →
      v = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
        (Oracle.slParent (query .signing) k.publicKey.seed p) h i).read evalHash →
      (∀ d (hd : d < xs.length), xs[d]'hd =
        (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
          (Oracle.slParent (query .signing) k.publicKey.seed p) (h + d)
          (if (i / 2 ^ d) % 2 = 0 then i / 2 ^ d + 1 else i / 2 ^ d - 1)).read evalHash) →
      AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
        (Oracle.climb (Oracle.slParent (query .signing) k.publicKey.seed p) h i v xs)
  | [], _, _, _, _, _, _, _ => trivial
  | x :: xs, h, i, v, hlen, hi, hv, hxs => by
      simp only [Oracle.climb]
      have hx0 : x = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
          (Oracle.slParent (query .signing) k.publicKey.seed p) h
          (if i % 2 = 0 then i + 1 else i - 1)).read evalHash := by
        have h0 := hxs 0 (by simp); simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero] at h0; exact h0
      have hrec : ∀ d (hd : d < xs.length), xs[d]'hd =
          (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
            (Oracle.slParent (query .signing) k.publicKey.seed p) ((h + 1) + d)
            (if ((i / 2) / 2 ^ d) % 2 = 0 then (i / 2) / 2 ^ d + 1 else (i / 2) / 2 ^ d - 1)).read evalHash := by
        intro d hd
        have h1 := hxs (d + 1) (by simp; omega)
        have hidx : (x :: xs)[d + 1]'(by simp; omega) = xs[d]'hd := rfl
        have hadd : h + (d + 1) = (h + 1) + d := by omega
        have hpow : i / 2 ^ (d + 1) = (i / 2) / 2 ^ d := by
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [← hidx, h1, hadd, hpow]
      have hi2 : i / 2 < 2 ^ (Params.xmssHeight - (h + 1)) := by
        have hpow : 2 ^ (Params.xmssHeight - h) = 2 * 2 ^ (Params.xmssHeight - (h + 1)) := by
          rw [← Nat.pow_succ']; congr 1; simp only [Params.xmssHeight, List.length_cons] at hlen ⊢; omega
        omega
      have hi32 : i / 2 < 2 ^ 32 := by
        have : 2 ^ (Params.xmssHeight - (h + 1)) ≤ 2 ^ 32 :=
          Nat.pow_le_pow_right (by omega) (by simp [Params.xmssHeight]; omega)
        omega
      simp only [Params.xmssHeight, List.length_cons] at hlen ⊢
      split
      · next heven =>
          have h2i : 2 * (i / 2) = i := by omega
          have h2ip1 : 2 * (i / 2) + 1 = i + 1 := by omega
          have hx1 : x = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
              (Oracle.slParent (query .signing) k.publicKey.seed p) h (2 * (i / 2) + 1)).read evalHash := by
            simp only [heven, ↓reduceIte] at hx0; rwa [h2ip1]
          have hx1' : x = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
              (Oracle.slParent (query .signing) k.publicKey.seed p) h (i + 1)).read evalHash := by
            simpa [h2ip1] using hx1
          apply auditRowPred_bind
          · exact slParent_rootOrSel_spec k evalHash hgood .signing p (h + 1) (i / 2)
              (by simp only [Params.xmssHeight]; omega) hi32 v x
              (fun hm => by
                have hh8 : h = Params.xmssHeight - 1 := by simp only [Params.xmssHeight] at hm ⊢; omega
                rw [← hh8]; exact hx1)
          · apply xmss_climb_rootOrSel_spec k evalHash hgood p xs (h + 1) (i / 2) _
              (by simp only [Params.xmssHeight]; omega) hi2 _ hrec
            simp only [Oracle.tree, Shared.read_bind, h2i, ← hv, ← hx1']
      · next hodd =>
          have h2i : 2 * (i / 2) = i - 1 := by omega
          have h2ip1 : 2 * (i / 2) + 1 = i := by omega
          have hv1 : v = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
              (Oracle.slParent (query .signing) k.publicKey.seed p) h (2 * (i / 2) + 1)).read evalHash := by
            rwa [h2ip1]
          have hx1 : x = (Oracle.tree (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
              (Oracle.slParent (query .signing) k.publicKey.seed p) h (2 * (i / 2))).read evalHash := by
            simp only [hodd, ↓reduceIte] at hx0; rwa [h2i]
          apply auditRowPred_bind
          · exact slParent_rootOrSel_spec k evalHash hgood .signing p (h + 1) (i / 2)
              (by simp only [Params.xmssHeight]; omega) hi32 x v
              (fun hm => by
                have hh8 : h = Params.xmssHeight - 1 := by simp only [Params.xmssHeight] at hm ⊢; omega
                rw [← hh8]; exact hv1)
          · apply xmss_climb_rootOrSel_spec k evalHash hgood p xs (h + 1) (i / 2) _
              (by simp only [Params.xmssHeight]; omega) hi2 _ hrec
            simp only [Oracle.tree, Shared.read_bind, ← hx1, ← hv1]

attribute [local irreducible] Oracle.slLeaf Oracle.slParent Oracle.tree Oracle.xmss WotsC.walk Oracle.chains Oracle.path Oracle.slSecret Oracle.slStep twDigits in
private theorem sl_path_rootOrSel_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (p : Position) :
    ∀ (n level i : Nat), level + n ≤ Params.xmssHeight →
      i < 2 ^ (Params.xmssHeight - level) →
      AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
        (Oracle.path (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed p)
          (Oracle.slParent (query .signing) k.publicKey.seed p) level i n)
  | 0, _, _, _, _ => by simp only [Oracle.path]; trivial
  | m + 1, level, i, hle, hi => by
      simp only [Oracle.path]
      have hpow : 2 ^ (Params.xmssHeight - level) = 2 * 2 ^ (Params.xmssHeight - (level + 1)) := by
        rw [← Nat.pow_succ']; congr 1; simp only [Params.xmssHeight] at hle ⊢; omega
      have hsib : (if i % 2 = 0 then i + 1 else i - 1) < 2 ^ (Params.xmssHeight - level) := by
        split <;> omega
      apply auditRowPred_bind (slTree_rootOrSel_spec k evalHash hgood .signing p level _ (by simp only [Params.xmssHeight] at hle ⊢; omega) hsib)
      apply auditRowPred_bind (sl_path_rootOrSel_spec k evalHash hgood p m (level + 1) (i / 2) (by omega) (by omega))
      trivial

attribute [local irreducible] Oracle.slLeaf Oracle.slParent Oracle.tree Oracle.xmss WotsC.walk Oracle.chains Oracle.path Oracle.slSecret Oracle.slStep twDigits in
private theorem signLayers_rootOrSel_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) :
    ∀ (sites : List Stateless.Site) (msg : Node),
      (∀ s ∈ sites, s.keypair < 2 ^ Params.xmssHeight) →
      AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
        (Oracle.signLayers (query .signing) k.publicKey.seed k.skSeed msg sites)
  | [], _, _ => trivial
  | s :: ss, msg, hsites => by
      letI : HashSemantics := ⟨evalHash⟩
      simp only [Oracle.signLayers]
      have hs : s.keypair < 2 ^ Params.xmssHeight := hsites s List.mem_cons_self
      apply auditRowPred_bind
      · apply auditRowPred_chains
        · intro c; unfold Oracle.slSecret Oracle.tweak
          exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
            (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)
            (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq), trivial⟩
        · intro c j v; unfold Oracle.slStep Oracle.tweak
          exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
            (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)
            (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq), trivial⟩
      · apply auditRowPred_bind (sl_path_rootOrSel_spec k evalHash hgood s.position Params.xmssHeight 0 s.keypair (by omega) hs)
        let vs := (Oracle.chains (Oracle.slSecret (query .signing) k.publicKey.seed k.skSeed s)
          (Oracle.slStep (query .signing) k.publicKey.seed s) 0 (twDigits msg)).read evalHash
        let auth := (Oracle.path (Oracle.slLeaf (query .signing) k.publicKey.seed k.skSeed s.position)
          (Oracle.slParent (query .signing) k.publicKey.seed s.position) 0 s.keypair Params.xmssHeight).read evalHash
        have hvLen : vs.length = 35 := by
          dsimp only [vs]; rw [← twDigits_length msg]; exact @oracle_chains_read_length ⟨evalHash⟩ _ _ 0 (twDigits msg)
        have haLen : auth.length = Params.xmssHeight := by
          dsimp only [auth]; exact @oracle_path_read_length ⟨evalHash⟩ _ _ 0 s.keypair Params.xmssHeight
        apply auditRowPred_bind
        · unfold Oracle.xmss
          apply auditRowPred_bind
          · apply auditRowPred_endpoints
            intro c j v; unfold Oracle.slStep Oracle.tweak
            exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
              (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)
              (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq), trivial⟩
          · apply auditRowPred_bind
            · unfold Oracle.tweak
              exact ⟨fun _ => rootOrSel_of_padded_other k evalHash hgood rfl
                (fun _ _ _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) eq)
                (fun _ _ _ eq => addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, addressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq), trivial⟩
            · have htipsEq : (WotsC.endpoints (Oracle.slStep (query .signing) k.publicKey.seed s) 0 (twDigits msg) ((vs ++ auth).take 35)).read evalHash =
                  (List.range 35).map (fun c =>
                    (Oracle.slSecret (query .signing) k.publicKey.seed k.skSeed s c >>= fun v =>
                      WotsC.walk (Oracle.slStep (query .signing) k.publicKey.seed s c) 0 v 15).read evalHash) :=
                xmss_tips_eq evalHash k.publicKey.seed k.skSeed s msg (vs ++ auth)
                  (by rw [List.length_append, hvLen, haLen]) (fun c hc => by
                    rw [List.getElem_append_left (by rw [hvLen]; exact hc)]
                    have hrc := sl_readChains evalHash k.publicKey.seed k.skSeed s (twDigits msg) 0 c (by rw [twDigits_length]; exact hc)
                    simp only [Nat.zero_add] at hrc; exact hrc)
              apply xmss_climb_rootOrSel_spec k evalHash hgood s.position ((vs ++ auth).drop 35) 0 s.keypair _
                (by simp [hvLen, haLen]) (by simpa using hs)
              · simp only [Oracle.tree]; rw [htipsEq]; exact slLeaf_eq_tweak_map evalHash k.publicKey.seed k.skSeed s
              · intro d hd
                rw [List.getElem_drop, List.getElem_append_right (by rw [hvLen]; omega)]
                have hidx : 35 + d - vs.length = d := by rw [hvLen]; omega
                have hget : ∀ (xs : List Node) (a b : Nat) (ha : a < xs.length) (hb : b < xs.length),
                    a = b → xs[a]'ha = xs[b]'hb := by intro xs a b ha hb hab; subst hab; rfl
                have hd' : d < Params.xmssHeight := by simp [hvLen, haLen] at hd; exact hd
                rw [hget _ _ _ _ (by rw [haLen]; exact hd') hidx]
                have hrp := sl_readPath evalHash k.publicKey.seed k.skSeed s.position Params.xmssHeight 0 s.keypair d hd'
                simpa only [Nat.zero_add] using hrp
        · apply auditRowPred_bind (signLayers_rootOrSel_spec k evalHash hgood ss _ (fun x hx => hsites x (List.mem_cons_of_mem _ hx)))
          trivial

attribute [local irreducible] Oracle.tree Oracle.slLeaf Oracle.forsParent Oracle.slParent Oracle.xmss Oracle.climb Oracle.forest Oracle.forsOpen Oracle.recoverForest Oracle.signLayers Oracle.hmac Oracle.slSecret Oracle.slStep Oracle.chains Oracle.path Oracle.tweak WotsC.walk WotsC.endpoints in
private theorem slSign_rootOrSel_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (f : Bytes) (hf : 18 ≤ f.length) (rand : Option Node) :
    AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
      (Oracle.slSign (query .signing) k f rand) := by
  letI : HashSemantics := ⟨evalHash⟩
  unfold Oracle.slSign
  apply auditRowPred_bind (hmac_rootOrSel_spec k evalHash hgood .signing k.skPrf 0 (Or.inl rfl) _)
  let r := (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 0)
    ((rand.getD k.publicKey.seed).val ++ f)).read evalHash
  apply auditRowPred_bind
  · unfold Oracle.selection
    apply auditRowPred_bind
    · refine ⟨fun _ => ⟨fun r' inner' eq => ?_,
        fun _ _ _ _ _ eq => False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq)),
        fun _ _ _ eq => False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq))⟩, trivial⟩
      obtain ⟨hr', _⟩ := rSeed_split_tail (by simpa [r, List.append_assoc] using eq)
      subst hr'
      exact ⟨rand, f, hf, rfl, Or.inl (by simpa [r, List.append_assoc] using eq)⟩
    · refine ⟨fun _ => ⟨fun r' inner' eq => ?_,
        fun _ _ _ _ _ eq => False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq)),
        fun _ _ _ eq => False.elim (ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using eq))⟩, trivial⟩
      obtain ⟨hr', htail⟩ := rSeed_split_tail (by simpa [List.append_assoc] using eq)
      subst hr'
      have h32 := congrArg (List.take 32) htail
      have hlenIn : (evalHash (r.val ++ (k.publicKey.seed.val ++ (k.publicKey.slRoot.val ++ f)))).val.length = 32 :=
        (evalHash _).property
      have hreadEq : (query .signing (r.val ++ (k.publicKey.seed.val ++ (k.publicKey.slRoot.val ++ f)))).read evalHash =
          evalHash (r.val ++ (k.publicKey.seed.val ++ (k.publicKey.slRoot.val ++ f))) := rfl
      change (((query .signing (r.val ++ (k.publicKey.seed.val ++ (k.publicKey.slRoot.val ++ f)))).read evalHash).val ++ [0, 0, 0, 0]).take 32 =
        (inner'.val ++ [0, 0, 0, 0]).take 32 at h32
      rw [hreadEq, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by simp [inner'.property]),
        List.take_of_length_le (by omega), List.take_of_length_le (by simp [inner'.property])] at h32
      have hinEq : evalHash (r.val ++ (k.publicKey.seed.val ++ (k.publicKey.slRoot.val ++ f))) = inner' :=
        Subtype.ext h32
      exact ⟨rand, f, hf, rfl, Or.inr (by rw [← hinEq]; congr 1; simp [r, List.append_assoc])⟩
  · let sel := (Oracle.selection (query .signing) k.publicKey r f).read evalHash
    have hsitesLt : ∀ s ∈ sel.sites, s.keypair < 2 ^ Params.xmssHeight := by
      intro s hs
      have hmem : s ∈ (Stateless.selectDigest (evalHash (r.val ++ k.publicKey.seed.val ++
          (evalHash (r.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ f)).val ++ [0, 0, 0, 0]))).sites := by
        simpa [sel, Oracle.selection, Shared.read_bind, Shared.read_map, Shared.read_query] using hs
      unfold Stateless.Selection.sites Stateless.layerSite at hmem
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨d, _, rfl⟩
      exact Nat.mod_lt _ (by decide)
    have hmapF : ∀ (is : List Nat), AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
        (is.mapM (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed sel.bottom)) := by
      intro is; induction is with
      | nil => trivial
      | cons idx rest ih =>
          simp only [List.mapM_cons]
          apply auditRowPred_bind ((fors_rootOrSel_spec k evalHash hgood sel.bottom).1 idx)
          apply auditRowPred_bind ih; trivial
    apply auditRowPred_bind (hmapF sel.indices)
    apply auditRowPred_bind ((fors_rootOrSel_spec k evalHash hgood sel.bottom).2 sel _)
    apply auditRowPred_bind (signLayers_rootOrSel_spec k evalHash hgood sel.sites _ hsitesLt)
    trivial

attribute [local irreducible] Oracle.tree Oracle.fxValue Oracle.slLeaf Oracle.slParent Oracle.forsParent Oracle.xmss Oracle.recoverForest Oracle.signLayers Oracle.forsOpen Oracle.slSign Oracle.sfSign Oracle.selection Oracle.hmac Oracle.tweak Oracle.chains Oracle.path Oracle.climb Oracle.forest WotsC.walk WotsC.endpoints in
private theorem interact_rootOrSel_spec (k : StatefulSecretKey)
    (evalHash : Bytes → Digest) (hgood : goodSeedConst k.publicKey.seed) (hle255 : k.layout.depth ≤ 255) (b : Budget) :
    ∀ (fuel : Nat) (t : Transcript) (prog : Program),
      AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash) (interact k b fuel t prog)
  | 0, _, _ => trivial
  | n + 1, t, .finish x => by
      simp only [interact]
      exact auditRowPred_bind
        (auditRowPred_of_ordOnly (ordOnly_verify x.message x.signature x.context k.publicKey.bytes))
        trivial
  | n + 1, t, .hash bs next => by
      simp only [interact]; split
      · trivial
      · exact ⟨fun h => by simp [ordinary] at h, interact_rootOrSel_spec k evalHash hgood hle255 b n _ _⟩
  | n + 1, t, .sign req next => by
      simp only [interact]
      have hbmLen : ∀ {ctx : Bytes} {root : Node} {msg f : Bytes},
          boundMessage ctx root msg = .ok f → 18 ≤ f.length := by
        intro ctx root msg f hbm; unfold boundMessage at hbm; split at hbm
        · cases hbm
        · split at hbm
          · cases hbm
          · cases hbm; simp [root.property]; omega
      have hsign : ∀ (qopt : Option UInt64), AuditRowPred evalHash (fun _ => RootOrSelSpec k evalHash)
          (Oracle.sign (query .signing) req.message req.context k qopt req.randomness) := by
        intro qopt; unfold Oracle.sign; split
        · exact trivial
        · cases qopt.bind (fun q => k.layout.select q.toNat) with
          | some loc =>
              cases hbm : boundMessage req.context k.publicKey.slRoot req.message with
              | error _ => trivial
              | ok f => exact sfSign_rootOrSel_spec k evalHash hgood hle255 loc f (hbmLen hbm)
          | none =>
              cases hbm : boundMessage req.context k.publicKey.sfRoot req.message with
              | error _ => trivial
              | ok f =>
                  apply auditRowPred_bind (slSign_rootOrSel_spec k evalHash hgood f (hbmLen hbm) req.randomness)
                  trivial
      rcases req.reserve with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
      · trivial
      · exact auditRowPred_bind (hsign _) (interact_rootOrSel_spec k evalHash hgood hle255 b n _ _)
      · trivial
      · exact auditRowPred_bind (hsign _) (interact_rootOrSel_spec k evalHash hgood hle255 b n _ _)

attribute [local irreducible] Oracle.tree Oracle.fxValue Oracle.slLeaf Oracle.slParent Oracle.forsParent Oracle.xmss Oracle.recoverForest Oracle.signLayers Oracle.forsOpen Oracle.slSign Oracle.sfSign Oracle.selection Oracle.hmac Oracle.tweak Oracle.chains Oracle.path Oracle.climb Oracle.forest WotsC.walk WotsC.endpoints in
theorem game_rootOrSel_spec {l : Layout} (hdepth : l.depth = 8) {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    (hgood : goodSeedConst pk.seed) :
    letI : HashSemantics := world last
    ∀ row ∈ tr, ordinary row.phase = false → RootOrSelSpec (keyFromTape l e) evalHash row.input := by
  have hpk0 := sampled_game_public_key run
  letI : HashSemantics := world last
  have hpk : pk = (keyFromTape l e).publicKey := hpk0
  have hgoodK : goodSeedConst (keyFromTape l e).publicKey.seed := hpk ▸ hgood
  have haudit := audit_of_sample run evalHash (fun row hrow => by
    change (last.answers.lookup row.input).getD _ = row.output
    rw [(sample_lookup run).1 row hrow]; rfl)
  have hgame : AuditRowPred evalHash (fun _ => RootOrSelSpec (keyFromTape l e) evalHash) (game l b A e r) := by
    unfold game
    have hlay : (keyFromTape l e).layout = l := by unfold keyFromTape Shrincs.generateKey; rfl
    apply auditRowPred_bind
    · have hseed : (keyFromTape l e).publicKey.seed = ⟨beBytes 16 e.val, beBytes_length 16 e.val⟩ := by
        unfold keyFromTape Shrincs.generateKey; rfl
      have hsk : (keyFromTape l e).skSeed = ⟨beBytes 16 (e.val / 2 ^ 256), beBytes_length 16 _⟩ := by
        unfold keyFromTape Shrincs.generateKey; rfl
      unfold Oracle.generateKey
      apply auditRowPred_bind
      · have hsl := slTree_rootOrSel_spec (keyFromTape l e) evalHash hgoodK .keygen ⟨4, 0⟩ Params.xmssHeight 0 (Nat.le_refl _) (by decide)
        rwa [hseed, hsk] at hsl
      · apply auditRowPred_bind
        · have hfxEq := fxValue_indep_roots .keygen
            { skSeed := (fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) (e.val / 2 ^ 256),
              skPrf := (fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) (e.val / 2 ^ 128),
              layout := l,
              publicKey := {
                seed := (fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) e.val,
                slRoot := (Oracle.tree (Oracle.slLeaf (query .keygen) ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) e.val)
                  ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) (e.val / 2 ^ 256)) ⟨4, 0⟩)
                  (Oracle.slParent (query .keygen) ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) e.val) ⟨4, 0⟩) Params.xmssHeight 0).read evalHash,
                sfRoot := (fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) e.val } }
            (keyFromTape l e) hsk.symm hlay.symm hseed.symm l.depth Fxmss.root
          rw [hfxEq]
          exact fxValue_rootOrSel_spec (keyFromTape l e) evalHash hgoodK (by rw [hlay]; omega) .keygen l.depth Fxmss.root
            (by rw [hlay]; simp [Fxmss.root]) (by simp [Fxmss.root])
        · trivial
    · have hkeyEq : (Oracle.generateKey (query .keygen)
          ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) (e.val / 2 ^ 256))
          ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) (e.val / 2 ^ 128))
          ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) e.val) l).read evalHash = keyFromTape l e := by
        unfold keyFromTape; rw [read_generateKey, Oracle.generateKey_sha256]
      rw [hkeyEq]
      apply auditRowPred_bind
      · exact interact_rootOrSel_spec (keyFromTape l e) evalHash hgoodK (by rw [hlay]; omega) b
          (b.stateful + b.stateless + b.hash + 1) {} (A r (keyFromTape l e).publicKey.bytes)
      · exact auditRowPred_of_ordOnly (ordOnly_finish _ _)
  intro row hrow hpriv
  have haudit2 : tr = ((game l b A e r).audit evalHash).2 := congrArg Prod.snd haudit.symm
  rw [haudit2] at hrow
  exact auditRowPred_mem hgame row hrow hpriv

end Shrincs.Security.ROM.FirstHidden
