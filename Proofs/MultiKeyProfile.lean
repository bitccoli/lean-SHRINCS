import Model.MultiKeyClassical
import Statements.ProfileFinal

namespace Shrincs.Security.MultiKey
open Shrincs Shrincs.Security Shrincs.Security.ROM Shrincs.Security.ROM.FirstHidden
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Two transcripts agree on everything except direct-hash accounting. -/
def sameNonDirect (t₁ t₂ : Transcript) : Prop :=
  t₁.issued = t₂.issued ∧
  t₁.wallet = t₂.wallet ∧
  t₁.stateful = t₂.stateful ∧
  t₁.stateless = t₂.stateless

theorem signStep_sameNonDirect [HashSemantics] {k b t₁ t₂ req}
    (hsame : sameNonDirect t₁ t₂) :
    match signStep k b t₁ req, signStep k b t₂ req with
    | none, none => True
    | some (u₁, ans₁), some (u₂, ans₂) => ans₁ = ans₂ ∧ sameNonDirect u₁ u₂
    | _, _ => False := by
  unfold signStep
  rcases t₁ with ⟨iss₁, wal₁, sf₁, sl₁, d₁⟩
  rcases t₂ with ⟨iss₂, wal₂, sf₂, sl₂, d₂⟩
  rcases hsame with ⟨rfl, rfl, rfl, rfl⟩
  dsimp only
  by_cases hc :
      (decide (sf₁ + (if req.reserve = true then Wallet.reserve k.layout wal₁ else (wal₁, none)).2.isSome.toNat > b.stateful) ||
        decide (sl₁ + (if req.reserve = true then Wallet.reserve k.layout wal₁ else (wal₁, none)).2.isNone.toNat > b.stateless)) = true
  · simp [hc]
  · simp [hc, pure, sameNonDirect]

/-- Project a multi-key adversary program onto single-key target user `i`
    by answering all `j ≠ i` signing queries in-place via `signStep`. -/
def projectProgram [HashSemantics] (keys : Fin users → StatefulSecretKey)
    (b : Fin users → Budget) (i : Fin users) :
    Nat → (Fin users → Transcript) → ClassicalProgram users → Program
  | 0, _, _ => .finish ⟨[], [], []⟩
  | _ + 1, _, .finish j x => if j = i then .finish x else .finish ⟨[], [], []⟩
  | fuel + 1, ts, .hash a next =>
    .hash a fun d => projectProgram keys b i fuel ts (next d)
  | fuel + 1, ts, .sign j req next =>
    if _ : j = i then
      .sign req fun ans => projectProgram keys b i fuel ts (next ans)
    else
      match signStep (keys j) (b j) (ts j) req with
      | none => .finish ⟨[], [], []⟩
      | some (u, ans) =>
        projectProgram keys b i fuel (fun k => if k = j then u else ts k) (next ans)

private theorem cost_blocks_pos (n : Nat) : 0 < Cost.blocks n := by
  unfold Cost.blocks
  omega

private def singleBudget (b : Budget) (hashLimit : Nat) : Budget :=
  { b with hash := hashLimit }

private def capRemaining (b : Budget) (t : Transcript) : Nat :=
  (b.stateful - t.stateful) + (b.stateless - t.stateless) + (b.hash - t.direct) + 1

private theorem run_finish [HashSemantics] (k : StatefulSecretKey) (b : Budget) (sf : Nat)
    (t : Transcript) (x : Triple) :
    run k b (sf + 1) t (.finish x) = some (t, x) := rfl

private theorem run_hash [HashSemantics] (k : StatefulSecretKey) (b : Budget) (sf : Nat)
    (t : Transcript) (a : Bytes) (next : Digest → Program) :
    run k b (sf + 1) t (.hash a next) =
      if t.direct + Cost.blocks a.length ≤ b.hash then
        run k b sf { t with direct := t.direct + Cost.blocks a.length } (next (evalHash a))
      else none := rfl

private theorem run_sign_eq [HashSemantics]
    (k : StatefulSecretKey) (b : Budget) (sf : Nat)
    (t : Transcript) (req : Request) (next : Except Error Bytes → Program) :
    run k b (sf + 1) t (.sign req next) =
      match signStep k b t req with
      | none => none
      | some (u, ans) => run k b sf { u with direct := t.direct } (next ans) := by
  conv => lhs; unfold run
  dsimp only [run._f]
  by_cases hcond :
      (decide (t.stateful + (if req.reserve = true then Wallet.reserve k.layout t.wallet else (t.wallet, none)).2.isSome.toNat > b.stateful) ||
        decide (t.stateless + (if req.reserve = true then Wallet.reserve k.layout t.wallet else (t.wallet, none)).2.isNone.toNat > b.stateless)) = true
  · simp [signStep, hcond]
  · simp [signStep, hcond, pure]
    rfl

private theorem classicalRun_hash [HashSemantics]
    (keys : Fin users → StatefulSecretKey) (b : Fin users → Budget) (lim n spent : Nat)
    (ts : Fin users → Transcript) (a : Bytes) (next : Digest → ClassicalProgram users) :
    classicalRun keys b lim (n + 1) spent ts (.hash a next) =
      let used := spent + Cost.blocks a.length
      if used ≤ lim then
        classicalRun keys b lim n used (fun j => { ts j with direct := used }) (next (evalHash a))
      else none := rfl

private theorem classicalRun_sign [HashSemantics]
    (keys : Fin users → StatefulSecretKey) (b : Fin users → Budget) (lim n spent : Nat)
    (ts : Fin users → Transcript) (i : Fin users) (req : Request)
    (next : Except Error Bytes → ClassicalProgram users) :
    classicalRun keys b lim (n + 1) spent ts (.sign i req next) =
      (signStep (keys i) (b i) (ts i) req).bind fun p =>
        classicalRun keys b lim n spent (fun j => if j = i then p.1 else ts j) (next p.2) := rfl

/-- Exact soundness of single-key projection: any `classicalRun` targeting user `i`
    runs to the exact same final transcript and forged triple inside single-key `run`
    under `{ b i with hash := hashLimit }`. -/
theorem classicalRun_project_eq [HashSemantics]
    (keys : Fin users → StatefulSecretKey) (b : Fin users → Budget)
    (i : Fin users) (hashLimit : Nat)
    (mkFuel singleFuel spent : Nat) (ts₁ ts₂ : Fin users → Transcript)
    (t : Transcript) (p : ClassicalProgram users) (tOut : Transcript) (x : Triple)
    (hspent : spent = t.direct)
    (hti : ts₁ i = t)
    (hsame : ∀ j, j ≠ i → sameNonDirect (ts₁ j) (ts₂ j))
    (hfuel : capRemaining (singleBudget (b i) hashLimit) t ≤ singleFuel)
    (hrun : classicalRun keys b hashLimit mkFuel spent ts₁ p = some (i, tOut, x)) :
    run (keys i) (singleBudget (b i) hashLimit) singleFuel t
        (projectProgram keys b i mkFuel ts₂ p) =
      some (tOut, x) := by
  induction mkFuel generalizing singleFuel spent ts₁ ts₂ t p with
  | zero => cases hrun
  | succ mkFuel ih =>
    cases p with
    | finish j y =>
      have hres : j = i ∧ ts₁ j = tOut ∧ y = x := by
        simpa [classicalRun] using hrun
      rcases hres with ⟨rfl, ht, rfl⟩
      have hspos : 1 ≤ singleFuel :=
        Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 0 + 1) (Nat.le_add_left 1 _)) hfuel
      obtain ⟨sf, rfl⟩ : ∃ sf, singleFuel = sf + 1 := ⟨singleFuel - 1, by omega⟩
      have hteq : t = tOut := hti.symm.trans ht
      simp [projectProgram, run_finish, hteq]
    | hash a next =>
      rw [classicalRun_hash] at hrun
      dsimp only at hrun
      split at hrun
      · rename_i hlim
        have hpos := cost_blocks_pos a.length
        have hspos : 1 ≤ singleFuel :=
          Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 0 + 1) (Nat.le_add_left 1 _)) hfuel
        obtain ⟨sf, rfl⟩ : ∃ sf, singleFuel = sf + 1 := ⟨singleFuel - 1, by omega⟩
        let t' : Transcript := { t with direct := spent + Cost.blocks a.length }
        have hused : t.direct + Cost.blocks a.length ≤ (singleBudget (b i) hashLimit).hash := by
          simpa [singleBudget, hspent] using hlim
        simp only [projectProgram]
        rw [run_hash]
        simp only [hused, ↓reduceIte]
        have hfuel' : capRemaining (singleBudget (b i) hashLimit) t' ≤ sf := by
          simp only [capRemaining, singleBudget, t'] at hfuel ⊢
          omega
        have hti' : ({ ts₁ i with direct := spent + Cost.blocks a.length } : Transcript) = t' := by
          simp [t', hti]
        have hsame' : ∀ j, j ≠ i →
            sameNonDirect { ts₁ j with direct := spent + Cost.blocks a.length } (ts₂ j) := by
          intro j hne
          rcases hsame j hne with ⟨a1, a2, a3, a4⟩
          exact ⟨a1, a2, a3, a4⟩
        simpa [t', hspent] using ih sf (spent + Cost.blocks a.length)
          (fun j => { ts₁ j with direct := spent + Cost.blocks a.length }) ts₂ t'
          (next (evalHash a)) rfl hti' hsame' hfuel' hrun
      · cases hrun
    | sign j req next =>
      rw [classicalRun_sign, Option.bind_eq_some_iff] at hrun
      obtain ⟨⟨u, ans⟩, hstep₁, hsub⟩ := hrun
      by_cases hji : j = i
      · subst hji
        have hstep1' : signStep (keys j) (b j) t req = some (u, ans) := by
          simpa [hti] using hstep₁
        have hbounds : u.stateful ≤ (b j).stateful ∧ u.stateless ≤ (b j).stateless ∧
            u.stateful + u.stateless = t.stateful + t.stateless + 1 ∧ u.direct = t.direct := by
          let res := if req.reserve = true then Wallet.reserve (keys j).layout t.wallet else (t.wallet, none)
          unfold signStep at hstep1'
          by_cases hcond :
              (decide (t.stateful + res.2.isSome.toNat > (b j).stateful) ||
                decide (t.stateless + res.2.isNone.toNat > (b j).stateless)) = true
          · simp only [res, hcond, ↓reduceIte] at hstep1'
            cases hstep1'
          · simp only [res, hcond, Bool.false_eq_true, ↓reduceIte, pure, Option.some.injEq,
              Prod.mk.injEq] at hstep1'
            rcases hstep1' with ⟨rfl, _⟩
            have hsum : res.2.isSome.toNat + res.2.isNone.toNat = 1 := by
              cases res.2 <;> rfl
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hcond
            simp only [res] at hsum hcond
            exact ⟨hcond.1, hcond.2, by dsimp only; omega, rfl⟩
        have hspos : 1 ≤ singleFuel :=
          Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 0 + 1) (Nat.le_add_left 1 _)) hfuel
        obtain ⟨sf, rfl⟩ : ∃ sf, singleFuel = sf + 1 := ⟨singleFuel - 1, by omega⟩
        have hstep1B : signStep (keys j) (singleBudget (b j) hashLimit) t req = some (u, ans) := by
          simpa [signStep, singleBudget] using hstep1'
        simp only [projectProgram, ↓reduceDIte]
        rw [run_sign_eq, hstep1B]
        dsimp only
        have hu : ({ u with direct := t.direct } : Transcript) = u := by
          cases u; simp only at hbounds; simp [hbounds.2.2.2]
        rw [hu]
        have hfuel' : capRemaining (singleBudget (b j) hashLimit) u ≤ sf := by
          simp only [capRemaining, singleBudget] at hfuel ⊢
          omega
        have hsame' : ∀ k, k ≠ j → sameNonDirect (if k = j then u else ts₁ k) (ts₂ k) := by
          intro k hne
          simp [hne, hsame k hne]
        exact ih sf spent (fun k => if k = j then u else ts₁ k) ts₂ u (next ans)
          (hbounds.2.2.2 ▸ hspent) (by simp) hsame' hfuel' hsub
      · have hsnd := signStep_sameNonDirect (k := keys j) (b := b j) (req := req) (hsame j hji)
        rw [hstep₁] at hsnd
        cases hstep₂ : signStep (keys j) (b j) (ts₂ j) req with
        | none => simp [hstep₂] at hsnd
        | some res₂ =>
          rcases res₂ with ⟨u₂, ans₂⟩
          simp only [hstep₂] at hsnd
          rcases hsnd with ⟨hans, hsameu⟩
          subst hans
          simp only [projectProgram, hji, ↓reduceDIte, hstep₂]
          have hti' : (if i = j then u else ts₁ i) = t := by
            simp [Ne.symm hji, hti]
          have hsame' : ∀ k, k ≠ i →
              sameNonDirect (if k = j then u else ts₁ k) (if k = j then u₂ else ts₂ k) := by
            intro k hne
            by_cases hkj : k = j
            · subst hkj; simpa using hsameu
            · simp [hkj, hsame k hne]
          exact ih singleFuel spent (fun k => if k = j then u else ts₁ k)
            (fun k => if k = j then u₂ else ts₂ k) t (next ans)
            hspent hti' hsame' hfuel hsub

private theorem run_mono_hash [HashSemantics] {k : StatefulSecretKey} {b : Budget}
    {h₁ h₂ fuel : Nat} (hle : h₁ ≤ h₂) (t : Transcript) (p : Program) (res : Transcript × Triple)
    (hrun : run k { b with hash := h₁ } fuel t p = some res) :
    run k { b with hash := h₂ } fuel t p = some res := by
  induction fuel generalizing t p with
  | zero => cases hrun
  | succ fuel ih =>
    cases p with
    | finish x => simpa [run_finish] using hrun
    | hash bs next =>
      rw [run_hash] at hrun ⊢
      split at hrun
      · rename_i hused
        have hused' : t.direct + Cost.blocks bs.length ≤ h₂ := Nat.le_trans hused hle
        simp only [hused', ↓reduceIte]
        exact ih _ _ hrun
      · cases hrun
    | sign req next =>
      rw [run_sign_eq] at hrun ⊢
      have hss : signStep k { b with hash := h₁ } t req =
          signStep k { b with hash := h₂ } t req := rfl
      rw [hss] at hrun
      cases hst : signStep k { b with hash := h₂ } t req with
      | none => simp [hst] at hrun
      | some res2 =>
        simp only [hst] at hrun ⊢
        exact ih _ _ hrun

private theorem wins_mono_hash [HashSemantics] {b : Budget} {h₁ h₂ : Nat}
    (hle : h₁ ≤ h₂) (pk : StatefulPublicKey) (t : Transcript) (x : Triple)
    (hw : wins { b with hash := h₁ } pk t x = true) :
    wins { b with hash := h₂ } pk t x = true := by
  simp only [wins, charged, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
  rcases hw with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨⟨⟨⟨h1, h2⟩, Nat.le_trans h3 hle⟩, h4⟩, h5⟩

/-- If `classicalWinner` declares user `i` victorious under `limit ≤ (b i).hash`,
    the projected single-key adversary wins against `keyFromTape (layouts i) (tapes i)`. -/
theorem classicalWinner_project_wins [HashSemantics]
    (layouts : Fin users → Layout) (b : Fin users → Budget)
    (limit mkFuel : Nat) (hlim : limit ≤ (b i).hash)
    (A : (Fin users → Bytes) → ClassicalProgram users)
    (tapes : Fin users → Fin (2^384))
    (hwin : classicalWinner layouts b limit mkFuel A tapes = some i) :
    let keys := fun j => keyFromTape (layouts j) (tapes j)
    let ts₀ : Fin users → Transcript := fun _ => {}
    let proj : Program := projectProgram keys b i mkFuel ts₀ (A fun j => (keys j).publicKey.bytes)
    match run (keys i) (b i) ((b i).stateful + (b i).stateless + (b i).hash + 1) {} proj with
    | some (t, x) => wins (b i) (keys i).publicKey t x = true
    | none => False := by
  intro keys ts₀ proj
  unfold classicalWinner at hwin
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hwin
  obtain ⟨⟨j, tOut, x⟩, hrun, hite⟩ := hwin
  split at hite
  · rename_i hwo
    simp only [Option.some.injEq] at hite
    subst hite
    have hproj := classicalRun_project_eq keys b j limit mkFuel
      ((b j).stateful + (b j).stateless + (b j).hash + 1) 0 ts₀ ts₀ {}
      (A fun k => (keys k).publicKey.bytes) tOut x rfl rfl
      (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)
      (by simp [capRemaining, singleBudget]; omega)
      hrun
    have hrun' := run_mono_hash hlim {} proj (tOut, x) hproj
    have hbi : ({ b j with hash := (b j).hash } : Budget) = b j := by
      cases b j; rfl
    rw [hbi] at hrun'
    rw [hrun']
    simpa [hbi] using wins_mono_hash hlim (keys j).publicKey tOut x hwo
  · cases hite

-- Multi-key world enumeration and coordinate-swap / bijection lemmas

def finCons {n : Nat} {α : Sort _} (x : α) (f : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases x f

theorem finCons_zero {n : Nat} {α : Sort _} (x : α) (f : Fin n → α) :
    finCons x f 0 = x := rfl

theorem finCons_succ {n : Nat} {α : Sort _} (x : α) (f : Fin n → α) (j : Fin n) :
    finCons x f j.succ = f j := rfl

private theorem nodup_product_finRange (m n : Nat) :
    ((List.finRange m).flatMap fun a => (List.finRange n).map fun b => (a, b)).Nodup := by
  suffices h : ∀ (xs : List (Fin m)), xs.Nodup →
      (xs.flatMap fun a => (List.finRange n).map fun b => (a, b)).Nodup from
    h (List.finRange m) (List.nodup_finRange m)
  intro xs hx
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hx
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hx.2, ?_⟩
    · apply List.pairwise_map.mpr
      apply (List.nodup_finRange n).imp_of_mem
      intro b₁ _ b₂ _ hne heq
      cases heq
      exact hne rfl
    · intro pair hp1 pair2 hp2 heq
      subst heq
      obtain ⟨b₁, _, h1⟩ := List.mem_map.mp hp1
      obtain ⟨x', hx', hxs⟩ := List.mem_flatMap.mp hp2
      obtain ⟨b₂, _, h2⟩ := List.mem_map.mp hxs
      rw [← h1] at h2
      cases h2
      exact hx.1 hx'

def decodeTapes : (u : Nat) → Fin ((2^384)^u) → (Fin u → Fin (2^384))
  | 0, _ => Fin.elim0
  | u + 1, idx =>
    finCons
      ⟨idx.val / (2^384)^u, (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
        (Nat.lt_of_lt_of_eq idx.isLt (@Nat.pow_succ' (2^384) u))⟩
      (decodeTapes u ⟨idx.val % (2^384)^u, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)

private theorem pack_bound (a b A B : Nat) (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : a + 1 ≤ A := ha
  have h2 := Nat.mul_le_mul_right B h1
  have h3 : (a + 1) * B = a * B + B := by rw [Nat.add_mul, Nat.one_mul]
  omega

def encodeTapes : (u : Nat) → (Fin u → Fin (2^384)) → Fin ((2^384)^u)
  | 0, _ => ⟨0, by decide⟩
  | u + 1, v =>
    ⟨(v 0).val * (2^384)^u + (encodeTapes u (fun j => v j.succ)).val,
      Nat.lt_of_lt_of_eq
        (pack_bound _ _ _ _ (v 0).isLt (encodeTapes u (fun j => v j.succ)).isLt)
        (@Nat.pow_succ' (2^384) u).symm⟩

theorem decode_encode (u : Nat) (v : Fin u → Fin (2^384)) :
    decodeTapes u (encodeTapes u v) = v := by
  induction u with
  | zero =>
    funext k
    exact Fin.elim0 k
  | succ u ih =>
    funext k
    have hr : (encodeTapes u (fun j => v j.succ)).val < (2^384)^u :=
      (encodeTapes u _).isLt
    have hpos : 0 < (2^384)^u := Nat.pow_pos (by decide)
    cases k using Fin.cases with
    | zero =>
      apply Fin.ext
      simp only [decodeTapes, encodeTapes, finCons_zero]
      rw [Nat.mul_comm (v 0).val, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, Nat.add_zero]
    | succ j =>
      simp only [decodeTapes, encodeTapes, finCons_succ]
      have hmod :
          ((v 0).val * (2^384)^u + (encodeTapes u (fun j => v j.succ)).val) % (2^384)^u =
            (encodeTapes u (fun j => v j.succ)).val := by
        rw [Nat.mul_comm (v 0).val, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have heq : (⟨((v 0).val * (2^384)^u + (encodeTapes u (fun j => v j.succ)).val) % (2^384)^u,
          Nat.mod_lt _ hpos⟩ : Fin ((2^384)^u)) = encodeTapes u (fun j => v j.succ) :=
        Fin.ext hmod
      rw [heq, ih]

theorem encode_decode (u : Nat) (idx : Fin ((2^384)^u)) :
    encodeTapes u (decodeTapes u idx) = idx := by
  induction u with
  | zero =>
    apply Fin.ext
    have h := idx.isLt
    change idx.val < 1 at h
    omega
  | succ u ih =>
    apply Fin.ext
    simp only [encodeTapes, decodeTapes, finCons_zero, finCons_succ]
    rw [ih]
    have hm := Nat.div_add_mod idx.val ((2^384)^u)
    rw [Nat.mul_comm]
    exact hm

def swapIdx {u : Nat} (i j : Fin u) : Fin u → Fin u :=
  fun k => if k = i then j else if k = j then i else k

theorem swapIdx_involutive {u : Nat} (i j k : Fin u) :
    swapIdx i j (swapIdx i j k) = k := by
  unfold swapIdx
  by_cases hki : k = i
  · subst hki
    by_cases hij : k = j
    · simp [hij]
    · simp [Ne.symm hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hki]
    · simp [hki, hkj]

def swapZeroIdx {u : Nat} (i : Fin (u + 1)) (idx : Fin ((2^384)^(u + 1))) :
    Fin ((2^384)^(u + 1)) :=
  encodeTapes (u + 1) fun k => decodeTapes (u + 1) idx (swapIdx 0 i k)

theorem swapZeroIdx_involutive {u : Nat} (i : Fin (u + 1)) (idx : Fin ((2^384)^(u + 1))) :
    swapZeroIdx i (swapZeroIdx i idx) = idx := by
  unfold swapZeroIdx
  rw [decode_encode]
  have hfun : (fun k => decodeTapes (u + 1) idx (swapIdx 0 i (swapIdx 0 i k))) =
      decodeTapes (u + 1) idx := by
    funext k
    rw [swapIdx_involutive]
  rw [hfun, encode_decode]

theorem countP_involutive_eq {xs : List α} (hnodup : xs.Nodup)
    (f : α → α) (hf_mem : ∀ x ∈ xs, f x ∈ xs) (hf_inv : ∀ x ∈ xs, f (f x) = x)
    (p q : α → Bool) (hpq : ∀ x ∈ xs, p x = q (f x)) :
    xs.countP p = xs.countP q := by
  have hle : ∀ (L₁ L₂ : List α) (g : α → α) (p₁ p₂ : α → Bool),
      L₁.Nodup → (∀ x ∈ L₁, g x ∈ L₂) → (∀ x ∈ L₁, g (g x) = x) →
      (∀ x ∈ L₁, p₁ x = true → p₂ (g x) = true) →
      L₁.countP p₁ ≤ L₂.countP p₂ := by
    intro L₁ L₂ g p₁ p₂ hnd hg_mem hg_inv hp12
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    have hfnd : ((L₁.filter p₁).map g).Nodup := by
      apply List.pairwise_map.mpr
      apply (hnd.filter p₁).imp_of_mem
      intro x y hx hy hne heq
      have hx1 : x ∈ L₁ := (List.mem_filter.mp hx).1
      have hy1 : y ∈ L₁ := (List.mem_filter.mp hy).1
      apply hne
      calc
        x = g (g x) := (hg_inv x hx1).symm
        _ = g (g y) := congrArg g heq
        _ = y := hg_inv y hy1
    have hsub : (L₁.filter p₁).map g ⊆ L₂.filter p₂ := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hx' := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨hg_mem x hx'.1, hp12 x hx'.1 hx'.2⟩
    simpa [List.length_map] using hfnd.length_le_of_subset hsub
  have h1 := hle xs xs f p q hnodup hf_mem hf_inv (fun x hx hpx => (hpq x hx).symm.trans hpx)
  have h2 := hle xs xs f q p hnodup hf_mem hf_inv (fun x hx hqx => by
    rw [← hf_inv x hx] at hqx
    exact (hpq (f x) (hf_mem x hx)).trans hqx)
  exact Nat.le_antisymm h1 h2

/-- Multi-key world enumeration: all `(2^384)^users × coins` independent
    secret-entropy vectors paired with adversary coin indices. -/
def mkWorlds (users coins : Nat) : List ((Fin users → Fin (2^384)) × Fin coins) :=
  (List.finRange ((2^384)^users)).flatMap fun idx =>
    (List.finRange coins).map fun r => (decodeTapes users idx, r)

private theorem length_flatMap_finRange' {α β γ : Type} (xs : List α) (ys : List β)
    (f : α → β → γ) :
    (xs.flatMap fun x => ys.map (f x)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih,
      Nat.succ_mul, Nat.add_comm]

theorem mkWorlds_length (users coins : Nat) :
    (mkWorlds users coins).length = (2^384)^users * coins := by
  unfold mkWorlds
  rw [length_flatMap_finRange']
  simp [List.length_finRange]

private theorem pack_div (a b B : Nat) (hB : 0 < B) (hb : b < B) :
    (a * B + b) / B = a := by
  rw [Nat.mul_comm a B, Nat.mul_add_div hB, Nat.div_eq_of_lt hb, Nat.add_zero]

private theorem pack_mod (a b B : Nat) (hb : b < B) :
    (a * B + b) % B = b := by
  rw [Nat.mul_comm a B, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- Bijection from extended single-key `(e, c)` in `tapes (coins * (2^384)^u)`
    to `(mkWorlds (u + 1) coins)` at swapped target coordinate `i`. -/
theorem mkWorlds_eq_tapes_countP {u coins : Nat} (i : Fin (u + 1))
    (p : (Fin (u + 1) → Fin (2^384)) × Fin coins → Bool)
    (q : Fin (2^384) × Fin (coins * (2^384)^u) → Bool)
    (hpq : ∀ (e : Fin (2^384)) (c : Fin (coins * (2^384)^u)),
      let r : Fin coins := ⟨c.val / (2^384)^u,
        (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr c.isLt⟩
      let rest : Fin u → Fin (2^384) :=
        decodeTapes u ⟨c.val % (2^384)^u, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      let te : Fin (u + 1) → Fin (2^384) :=
        fun k => finCons e rest (swapIdx 0 i k)
      p (te, r) = q (e, c)) :
    (mkWorlds (u + 1) coins).countP p = (tapes (coins * (2^384)^u)).countP q := by
  let extCoins := coins * (2^384)^u
  let L := (List.finRange ((2^384)^(u + 1))).flatMap fun idx =>
    (List.finRange coins).map fun r => (idx, r)
  have hL_nodup : L.Nodup := nodup_product_finRange ((2^384)^(u + 1)) coins
  have hswap : L.countP (fun x => p (decodeTapes (u + 1) x.1, x.2)) =
      L.countP (fun x => p (fun k => decodeTapes (u + 1) x.1 (swapIdx 0 i k), x.2)) := by
    apply countP_involutive_eq hL_nodup (fun x => (swapZeroIdx i x.1, x.2))
    · intro x _
      exact List.mem_flatMap.mpr ⟨swapZeroIdx i x.1, List.mem_finRange _,
        List.mem_map.mpr ⟨x.2, List.mem_finRange _, rfl⟩⟩
    · intro x _
      exact Prod.ext (swapZeroIdx_involutive i x.1) rfl
    · intro x _
      simp only [swapZeroIdx, decode_encode, swapIdx_involutive]
  have hL_eq : (mkWorlds (u + 1) coins).countP p =
      L.countP (fun x => p (decodeTapes (u + 1) x.1, x.2)) := by
    simp only [mkWorlds, L, List.countP_flatMap, List.countP_map, Function.comp_def]
  rw [hL_eq, hswap]
  have hpos : 0 < (2^384)^u := Nat.pow_pos (by decide)
  let B := (2^384)^u
  have hB : 0 < B := hpos
  let fwd : Fin ((2^384)^(u + 1)) × Fin coins → Fin (2^384) × Fin extCoins :=
    fun (idx, r) =>
      (⟨idx.val / B, (Nat.div_lt_iff_lt_mul hB).mpr
          (Nat.lt_of_lt_of_eq idx.isLt (@Nat.pow_succ' (2^384) u))⟩,
       ⟨r.val * B + idx.val % B, pack_bound r.val (idx.val % B) coins B r.isLt (Nat.mod_lt _ hB)⟩)
  let bwd : Fin (2^384) × Fin extCoins → Fin ((2^384)^(u + 1)) × Fin coins :=
    fun (e, c) =>
      (⟨e.val * B + c.val % B,
          Nat.lt_of_lt_of_eq (pack_bound e.val (c.val % B) (2^384) B e.isLt (Nat.mod_lt _ hB))
            (@Nat.pow_succ' (2^384) u).symm⟩,
       ⟨c.val / B, (Nat.div_lt_iff_lt_mul hB).mpr c.isLt⟩)
  have hfb : ∀ x, bwd (fwd x) = x := by
    intro ⟨idx, r⟩
    apply Prod.ext <;> apply Fin.ext
    · simp only [bwd, fwd]
      rw [pack_mod r.val _ B (Nat.mod_lt idx.val hB), Nat.mul_comm (idx.val / B) B, Nat.div_add_mod]
    · simp only [bwd, fwd]
      exact pack_div r.val _ B hB (Nat.mod_lt idx.val hB)
  have hbf : ∀ y, fwd (bwd y) = y := by
    intro ⟨e, c⟩
    apply Prod.ext <;> apply Fin.ext
    · simp only [fwd, bwd]
      exact pack_div e.val _ B hB (Nat.mod_lt c.val hB)
    · simp only [fwd, bwd]
      rw [pack_mod e.val _ B (Nat.mod_lt c.val hB), Nat.mul_comm (c.val / B) B, Nat.div_add_mod]
  have hT_nodup : (tapes extCoins).Nodup := nodup_product_finRange (2^384) extCoins
  have hmem_L : ∀ y ∈ tapes extCoins, bwd y ∈ L := by
    intro ⟨e, c⟩ _
    exact List.mem_flatMap.mpr ⟨_, List.mem_finRange _,
      List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩⟩
  have hmem_T : ∀ x ∈ L, fwd x ∈ tapes extCoins := by
    intro ⟨idx, r⟩ _
    exact List.mem_flatMap.mpr ⟨_, List.mem_finRange _,
      List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩⟩
  have h_inv_match : ∀ y : Fin (2^384) × Fin extCoins,
      p (fun k => decodeTapes (u + 1) (bwd y).1 (swapIdx 0 i k), (bwd y).2) = q y := by
    intro ⟨e, c⟩
    let r : Fin coins := ⟨c.val / B, (Nat.div_lt_iff_lt_mul hB).mpr c.isLt⟩
    let cm : Fin B := ⟨c.val % B, Nat.mod_lt _ hB⟩
    let rest := decodeTapes u cm
    have hdec : decodeTapes (u + 1) (bwd (e, c)).1 = finCons e rest := by
      funext k
      cases k using Fin.cases with
      | zero =>
        apply Fin.ext
        exact pack_div e.val (c.val % B) B hB (Nat.mod_lt c.val hB)
      | succ j =>
        simp only [bwd, decodeTapes, finCons_succ]
        congr 1
        apply Fin.ext
        exact pack_mod e.val (c.val % B) B (Nat.mod_lt c.val hB)
    change p (fun k => decodeTapes (u + 1) (bwd (e, c)).1 (swapIdx 0 i k), r) = q (e, c)
    rw [hdec]
    exact hpq e c
  have hle1 : L.countP (fun x => p (fun k => decodeTapes (u + 1) x.1 (swapIdx 0 i k), x.2)) ≤
      (tapes extCoins).countP q := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    have hnd : ((L.filter (fun x => p (fun k => decodeTapes (u + 1) x.1 (swapIdx 0 i k), x.2))).map fwd).Nodup := by
      apply List.pairwise_map.mpr
      apply (hL_nodup.filter _).imp_of_mem
      intro x y _ _ hne heq
      apply hne
      calc
        x = bwd (fwd x) := (hfb x).symm
        _ = bwd (fwd y) := congrArg bwd heq
        _ = y := hfb y
    have hsub : (L.filter (fun x => p (fun k => decodeTapes (u + 1) x.1 (swapIdx 0 i k), x.2))).map fwd ⊆
        (tapes extCoins).filter q := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hx' := List.mem_filter.mp hx
      refine List.mem_filter.mpr ⟨hmem_T x hx'.1, ?_⟩
      rw [← h_inv_match (fwd x), hfb x]
      exact hx'.2
    simpa [List.length_map] using hnd.length_le_of_subset hsub
  have hle2 : (tapes extCoins).countP q ≤
      L.countP (fun x => p (fun k => decodeTapes (u + 1) x.1 (swapIdx 0 i k), x.2)) := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    have hnd : (((tapes extCoins).filter q).map bwd).Nodup := by
      apply List.pairwise_map.mpr
      apply (hT_nodup.filter q).imp_of_mem
      intro x y _ _ hne heq
      apply hne
      calc
        x = fwd (bwd x) := (hbf x).symm
        _ = fwd (bwd y) := congrArg fwd heq
        _ = y := hbf y
    have hsub : ((tapes extCoins).filter q).map bwd ⊆
        L.filter (fun x => p (fun k => decodeTapes (u + 1) x.1 (swapIdx 0 i k), x.2)) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hy' := List.mem_filter.mp hy
      refine List.mem_filter.mpr ⟨hmem_L y hy'.1, ?_⟩
      rw [h_inv_match y]
      exact hy'.2
    simpa [List.length_map] using hnd.length_le_of_subset hsub
  exact Nat.le_antisymm hle1 hle2

end Shrincs.Security.MultiKey
