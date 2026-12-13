import Proofs.DrawCouplingInv
import Proofs.Depth8PatchedPublic

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Work

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Number of fresh oracle draws consumed by depth-eight key generation. -/
def depth8KeygenDraws (l : Layout) : Nat :=
  if l.shape = .ux then uxKeygenDraws else bxKeygenDraws

/-- Keygen trace pairs for all coordinates other than the patched index `idx`. -/
def nonPatchedTracePairs (idx : Nat) (trL trR : Trace) : List (Bytes × Bytes) :=
  (List.range trL.length).filterMap fun j =>
    if j = idx then none
    else match trL[j]?, trR[j]? with
      | some eL, some eR => some (eL.input, eR.input)
      | _, _ => none

private theorem drop_set_eq_of_lt {α : Type} (xs : List α) (idx k : Nat) (v : α)
    (hlt : idx < k) : (xs.set idx v).drop k = xs.drop k := by
  induction xs generalizing idx k with
  | nil => simp
  | cons x rest ih =>
      cases k with
      | zero => omega
      | succ k' =>
          cases idx with
          | zero => simp
          | succ idx' =>
              simp only [List.set_cons_succ, List.drop_succ_cons]
              exact ih idx' k' (by omega)

private theorem keygen_unused_tape_eq
    (sk prf seed : Node) (layout : Layout) (depth : layout.depth = 8)
    {ds : List Digest} (length : bxKeygenDraws ≤ ds.length)
    {kL kR : StatefulSecretKey} {trL trR : Trace} {tL tR : Table}
    (runL : (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[], ds⟩ =
      some (kL, trL, tL))
    (idx : Nat) (hlt : idx < depth8KeygenDraws layout) (dR : Digest)
    (runR : (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[], ds.set idx dR⟩ =
      some (kR, trR, tR)) :
    trL.length = depth8KeygenDraws layout ∧
    trR.length = depth8KeygenDraws layout ∧
    tL.fresh = tR.fresh ∧
    trL.map Entry.output = ds.take (depth8KeygenDraws layout) ∧
    trR.map Entry.output = (ds.set idx dR).take (depth8KeygenDraws layout) := by
  have hlenR : bxKeygenDraws ≤ (ds.set idx dR).length := by simpa using length
  cases hsh : layout.shape with
  | ux =>
      have hdraws : depth8KeygenDraws layout = uxKeygenDraws := by simp [depth8KeygenDraws, hsh]
      have huxL : uxKeygenDraws ≤ ds.length := by dsimp [uxKeygenDraws, bxKeygenDraws] at *; omega
      have huxR : uxKeygenDraws ≤ (ds.set idx dR).length := by simpa using huxL
      obtain ⟨_, trL', _, tL', rL', lenL, _, outL⟩ := ux_keygen_tape sk prf seed layout hsh depth ds huxL
      obtain ⟨_, trR', _, tR', rR', lenR, _, outR⟩ := ux_keygen_tape sk prf seed layout hsh depth (ds.set idx dR) huxR
      obtain ⟨_, _, tL'', rL'', sufL⟩ := audit_fresh_tape_suffix
        (Oracle.generateKey (query .keygen) sk prf seed layout) uxKeygenDraws
        (fun H => ⟨ux_keygen_audit_length H sk prf seed layout hsh depth,
          ux_keygen_unique H sk prf seed layout hsh depth⟩) ds huxL
      obtain ⟨_, _, tR'', rR'', sufR⟩ := audit_fresh_tape_suffix
        (Oracle.generateKey (query .keygen) sk prf seed layout) uxKeygenDraws
        (fun H => ⟨ux_keygen_audit_length H sk prf seed layout hsh depth,
          ux_keygen_unique H sk prf seed layout hsh depth⟩) (ds.set idx dR) huxR
      have eqL := Option.some.inj (runL.symm.trans rL')
      have eqR := Option.some.inj (runR.symm.trans rR')
      have eqL2 := Option.some.inj (runL.symm.trans rL'')
      have eqR2 := Option.some.inj (runR.symm.trans rR'')
      have htrL : trL = trL' := congrArg (fun x => x.2.1) eqL
      have htrR : trR = trR' := congrArg (fun x => x.2.1) eqR
      have htL : tL = tL'' := congrArg (fun x => x.2.2) eqL2
      have htR : tR = tR'' := congrArg (fun x => x.2.2) eqR2
      rw [hdraws] at hlt ⊢
      refine ⟨htrL ▸ lenL, htrR ▸ lenR, ?_, htrL ▸ outL, htrR ▸ outR⟩
      rw [htL, htR, sufL, sufR, drop_set_eq_of_lt ds idx uxKeygenDraws dR hlt]
  | bx =>
      have hdraws : depth8KeygenDraws layout = bxKeygenDraws := by simp [depth8KeygenDraws, hsh]
      obtain ⟨_, trL', _, tL', rL', lenL, _, outL⟩ := bx_keygen_tape sk prf seed layout hsh depth ds length
      obtain ⟨_, trR', _, tR', rR', lenR, _, outR⟩ := bx_keygen_tape sk prf seed layout hsh depth (ds.set idx dR) hlenR
      obtain ⟨_, _, tL'', rL'', sufL⟩ := audit_fresh_tape_suffix
        (Oracle.generateKey (query .keygen) sk prf seed layout) bxKeygenDraws
        (fun H => ⟨bx_keygen_audit_length H sk prf seed layout hsh depth,
          bx_keygen_unique H sk prf seed layout hsh depth⟩) ds length
      obtain ⟨_, _, tR'', rR'', sufR⟩ := audit_fresh_tape_suffix
        (Oracle.generateKey (query .keygen) sk prf seed layout) bxKeygenDraws
        (fun H => ⟨bx_keygen_audit_length H sk prf seed layout hsh depth,
          bx_keygen_unique H sk prf seed layout hsh depth⟩) (ds.set idx dR) hlenR
      have eqL := Option.some.inj (runL.symm.trans rL')
      have eqR := Option.some.inj (runR.symm.trans rR')
      have eqL2 := Option.some.inj (runL.symm.trans rL'')
      have eqR2 := Option.some.inj (runR.symm.trans rR'')
      have htrL : trL = trL' := congrArg (fun x => x.2.1) eqL
      have htrR : trR = trR' := congrArg (fun x => x.2.1) eqR
      have htL : tL = tL'' := congrArg (fun x => x.2.2) eqL2
      have htR : tR = tR'' := congrArg (fun x => x.2.2) eqR2
      rw [hdraws] at hlt ⊢
      refine ⟨htrL ▸ lenL, htrR ▸ lenR, ?_, htrL ▸ outL, htrR ▸ outR⟩
      rw [htL, htR, sufL, sufR, drop_set_eq_of_lt ds idx bxKeygenDraws dR hlt]

/-- Patching a single nonroot depth-eight keygen draw `idx` preserves the
    public key and initializes `DrawSignInv` at the end of key generation,
    with `pairs` containing every nonpatched keygen coordinate `(trL[j], trR[j])`. -/
theorem depth8_draw_initial_inv
    (sk prf seed : Node) (layout : Layout) (depth : layout.depth = 8)
    {ds : List Digest} (length : bxKeygenDraws ≤ ds.length)
    {kL kR : StatefulSecretKey} {trL trR : Trace} {tL tR : Table}
    (runL : (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[], ds⟩ =
      some (kL, trL, tL))
    (idx : Nat) (hlt : idx < depth8KeygenDraws layout)
    (nonSl : idx ≠ 287742)
    (nonSf : idx ≠ if layout.shape = .ux then 292367 else 419325)
    (dR : Digest)
    (runR : (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[], ds.set idx dR⟩ =
      some (kR, trR, tR))
    (a₀ : Bytes) (hwithin : idx < ds.length)
    (haL : (trL[idx]?).map Entry.input = some a₀)
    (haR : (trR[idx]?).map Entry.input = some a₀) :
    kL.publicKey = kR.publicKey ∧
    DrawSignInv a₀ (ds[idx]'hwithin) dR (a₀ :: cacheDivergences tL tR)
      (nonPatchedTracePairs idx trL trR) tL tR trL.reverse trR.reverse := by
  have samePk := depth8_nonroot_draw_public sk prf seed layout depth length
    runL idx dR nonSl nonSf runR
  obtain ⟨lenL, lenR, sameFresh, outL, outR⟩ :=
    keygen_unused_tape_eq sk prf seed layout depth length runL idx hlt dR runR
  have hidxL : idx < trL.length := by omega
  have hidxR : idx < trR.length := by omega
  have hinL : (trL[idx]'hidxL).input = a₀ := by
    rw [List.getElem?_eq_getElem hidxL] at haL
    exact Option.some.inj haL
  have hinR : (trR[idx]'hidxR).input = a₀ := by
    rw [List.getElem?_eq_getElem hidxR] at haR
    exact Option.some.inj haR
  have houtL : (trL[idx]'hidxL).output = ds[idx]'hwithin := by
    have h1 := congrArg (·[idx]?) outL
    rw [List.getElem?_map, List.getElem?_eq_getElem hidxL,
      List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem hwithin] at h1
    exact Option.some.inj h1
  have houtR : (trR[idx]'hidxR).output = dR := by
    have h1 := congrArg (·[idx]?) outR
    have hsetLen : idx < (ds.set idx dR).length := by simpa using hwithin
    rw [List.getElem?_map, List.getElem?_eq_getElem hidxR,
      List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem hsetLen,
      List.getElem_set_self] at h1
    exact Option.some.inj h1
  have hanchorL : tL.answers.lookup a₀ = some (ds[idx]'hwithin) := by
    rw [← hinL, ← houtL]
    exact (sample_lookup runL).1 (trL[idx]'hidxL) (List.getElem_mem hidxL)
  have hanchorR : tR.answers.lookup a₀ = some dR := by
    rw [← hinR, ← houtR]
    exact (sample_lookup runR).1 (trR[idx]'hidxR) (List.getElem_mem hidxR)
  have mem_of_lookup : ∀ (xs : List (Bytes × Digest)) (a : Bytes) (v : Digest),
      xs.lookup a = some v → (a, v) ∈ xs := by
    intro xs a v
    induction xs with
    | nil => intro h; simp at h
    | cons p rest ih =>
        intro h
        rcases p with ⟨k, v'⟩
        simp only [List.lookup_cons] at h
        cases hbeq : (a == k) with
        | true =>
            simp only [hbeq, Option.some.injEq] at h
            have heq : a = k := beq_iff_eq.mp hbeq
            cases heq; cases h
            exact List.mem_cons_self
        | false =>
            simp only [hbeq] at h
            exact List.mem_cons_of_mem _ (ih h)
  have haway : TableAway (a₀ :: cacheDivergences tL tR) tL tR := by
    refine ⟨sameFresh, fun a hna => ?_⟩
    have hnotDiv : a ∉ cacheDivergences tL tR := fun h => hna (List.mem_cons_of_mem _ h)
    exact Classical.byContradiction fun hne => by
      apply hnotDiv
      unfold cacheDivergences
      refine List.mem_filter.mpr ⟨?_, by simp [hne]⟩
      cases hl : tL.answers.lookup a with
      | some v =>
          exact List.mem_append_left _ (List.mem_map.mpr ⟨(a, v), mem_of_lookup _ _ _ hl, rfl⟩)
      | none =>
          cases hr : tR.answers.lookup a with
          | some v =>
              exact List.mem_append_right _ (List.mem_map.mpr ⟨(a, v), mem_of_lookup _ _ _ hr, rfl⟩)
          | none => exact False.elim (hne (hl.trans hr.symm))
  have privL := privOnly_trace_not_ord (privOnly_generateKey sk prf seed layout) runL
  have privR := privOnly_trace_not_ord (privOnly_generateKey sk prf seed layout) runR
  have emptyL : (trL.reverse.filter fun e => ordinary e.phase) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he ord
    rw [privL e (List.mem_reverse.mp he)] at ord
    cases ord
  have emptyR : (trR.reverse.filter fun e => ordinary e.phase) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he ord
    rw [privR e (List.mem_reverse.mp he)] at ord
    cases ord
  have hrel : SignRel (a₀ :: cacheDivergences tL tR) tL tR trL.reverse trR.reverse := by
    refine ⟨haway, by simp [lenL, lenR], by rw [emptyL, emptyR], ?_, ?_, ?_, ?_⟩
    · intro e he ord; rw [privL e (List.mem_reverse.mp he)] at ord; cases ord
    · intro e he ord; rw [privR e (List.mem_reverse.mp he)] at ord; cases ord
    · intro _ _; rw [emptyL]; simp
    · intro _ _; rw [emptyR]; simp
  have hforbCached : ∀ a ∈ a₀ :: cacheDivergences tL tR,
      (tL.answers.lookup a).isSome = true ∨ (tR.answers.lookup a).isSome = true := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hdiv
    · exact Or.inl (by rw [hanchorL]; rfl)
    · have hdiff : tL.answers.lookup a ≠ tR.answers.lookup a := by
        have hf := (List.mem_filter.mp hdiv).2
        simpa using hf
      cases hl : tL.answers.lookup a with
      | some _ => exact Or.inl rfl
      | none =>
          cases hr : tR.answers.lookup a with
          | some _ => exact Or.inr rfl
          | none => exact False.elim (hdiff (hl.trans hr.symm))
  have hpaired : PairedRows (nonPatchedTracePairs idx trL trR) tL tR := by
    intro aL aR hmem
    obtain ⟨j, hjRange, hcond⟩ := List.mem_filterMap.mp hmem
    have hjL : j < trL.length := List.mem_range.mp hjRange
    have hjR : j < trR.length := by omega
    by_cases hjeq : j = idx
    · simp [hjeq] at hcond
    · simp only [hjeq, ↓reduceIte, List.getElem?_eq_getElem hjL,
        List.getElem?_eq_getElem hjR, Option.some.injEq, Prod.mk.injEq] at hcond
      rcases hcond with ⟨rfl, rfl⟩
      have houtAgree := depth8_keygen_patched_output_agree sk prf seed layout depth length
        runL idx dR runR j hjeq
      rw [List.getElem?_eq_getElem hjL, List.getElem?_eq_getElem hjR] at houtAgree
      have houtEq : (trL[j]'hjL).output = (trR[j]'hjR).output := Option.some.inj houtAgree
      refine ⟨(trL[j]'hjL).output,
        (sample_lookup runL).1 (trL[j]'hjL) (List.getElem_mem hjL), ?_⟩
      rw [houtEq]
      exact (sample_lookup runR).1 (trR[j]'hjR) (List.getElem_mem hjR)
  refine ⟨samePk, hrel, hforbCached, hpaired, hanchorL, hanchorR, List.mem_cons_self,
    sampled_keygen_cacheTraceExact sk prf seed layout runL,
    sampled_keygen_cacheTraceExact sk prf seed layout runR⟩

end Shrincs.Security.ROM.FirstHidden
