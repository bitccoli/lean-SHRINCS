import Proofs.MultiKeyProfile

namespace Shrincs.Security.MultiKey
open Shrincs Shrincs.Security Shrincs.Security.ROM Shrincs.Security.ROM.FirstHidden
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

/-- Multi-key sample volume `(2^384)^users * coins`. -/
def mkSamples (users coins : Nat) : Nat := (2^384)^users * coins

/-- Winning world count for `classicalWinner` across all `users` independent
    384-bit key tapes and `coins` adversary private coins (concrete SHA-256). -/
def mkWinsCount (users : Nat) (l : Layout) (b : Budget)
    (limit mkFuel : Nat)
    (A : Fin coins → (Fin users → Bytes) → ClassicalProgram users) : Nat :=
  (mkWorlds users coins).countP fun w =>
    (classicalWinner (fun _ => l) (fun _ => b) limit mkFuel (A w.2) w.1).isSome

private theorem swapIdx_right_eq_zero {u : Nat} (i : Fin (u + 1)) :
    swapIdx 0 i i = 0 := by
  unfold swapIdx
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

private theorem sum_map_le_mul {α : Type} (xs : List α) (f : α → Nat) (M : Nat)
    (hle : ∀ x ∈ xs, f x ≤ M) :
    (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := hle x (by simp)
    have hxs := ih (fun y hy => hle y (by simp [hy]))
    omega

private theorem trial_wins_eq_run (l : Layout) (b : Budget)
    (A : Adversary coins) (e : Fin (2^384)) (r : Fin coins) :
    trial l b A (fun k t x => wins b k.publicKey t x) e r =
      match run (keyFromTape l e) b (b.stateful + b.stateless + b.hash + 1) {}
          (A r (keyFromTape l e).publicKey.bytes) with
      | some (t, x) => wins b (keyFromTape l e).publicKey t x
      | none => false := by
  unfold Security.trial Security.play
  cases run (keyFromTape l e) b (b.stateful + b.stateless + b.hash + 1) {}
      (A r (keyFromTape l e).publicKey.bytes) <;> rfl

private theorem winsCount_eq_countP (l : Layout) (b : Budget)
    (A : Adversary coins) :
    winsCount l b A =
      (tapes coins).countP fun w =>
        match run (keyFromTape l w.1) b (b.stateful + b.stateless + b.hash + 1) {}
            (A w.2 (keyFromTape l w.1).publicKey.bytes) with
        | some (t, x) => wins b (keyFromTape l w.1).publicKey t x
        | none => false := by
  unfold winsCount countRuns
  apply List.countP_congr
  intro ⟨e, r⟩ _
  simp only [trial_wins_eq_run]

private theorem mk_per_user_bound
    (shape : TreeShape) (use : Profiles.Usage)
    (extCoins : Nat) (code : List Machine.Op) (slack cCount : Nat)
    (sha : SHAComparison (Profiles.layout shape) (Profiles.budget use) code Profiles.limits extCoins slack)
    (hle : cCount ≤ winsCount (Profiles.layout shape) (Profiles.budget use)
      (Machine.adversary (n := extCoins) code Profiles.limits)) :
    let b := Profiles.budget use
    let q := (Profiles.certificate shape use).1
    let J := jointStopAllowanceFull b q
    cCount * 2^256 ≤
      samples extCoins *
        (J + (2^128 + J) + 2^128 +
          q * q * (2^128 + forestFiber b.stateless) + slack) :=
  Nat.le_trans (Nat.mul_le_mul_right (2^256) hle)
    (bitcoin_profile_rom_closed shape use extCoins code slack sha)

private def castProg {m n : Nat} (h : m = n) (p : ClassicalProgram m) : ClassicalProgram n :=
  h ▸ p

/-- Unconditional ideal-oracle multi-key security lift for all 14 depth-8
    UXMSS/BXMSS Bitcoin usage profiles over `users` independent keys:
    whenever each target user `i` admits a compiled single-key reduction
    (`code i`, with sibling keys packed into the extended coin tape
    `Fin (coins * (2^384)^(users - 1))`) and explicit `SHAComparison`,
    `classicalWinner` wins with at most `users` times the closed
    single-key profile bound (`bitcoin_profile_rom_closed`). -/
theorem bitcoin_multikey_rom_closed
    (shape : TreeShape) (use : Profiles.Usage)
    (users : Nat) (coins limit mkFuel : Nat)
    (hlim : limit ≤ (Profiles.budget use).hash)
    (A : Fin coins → (Fin users → Bytes) → ClassicalProgram users)
    (code : Fin users → List Machine.Op) (slack : Nat)
    (realizes : ∀ {u : Nat} (hu : users = u + 1) (i : Fin (u + 1))
      (e : Fin (2^384)) (c : Fin (coins * (2^384)^u)),
      let hpow : 0 < (2^384)^u := Nat.pow_pos (by decide)
      let r : Fin coins := ⟨c.val / (2^384)^u, (Nat.div_lt_iff_lt_mul hpow).mpr c.isLt⟩
      let rest : Fin u → Fin (2^384) :=
        decodeTapes u ⟨c.val % (2^384)^u, Nat.mod_lt _ hpow⟩
      let te : Fin (u + 1) → Fin (2^384) := fun k => finCons e rest (swapIdx 0 i k)
      let keys := fun j => keyFromTape (Profiles.layout shape) (te j)
      Machine.adversary (n := coins * (2^384)^u)
          (code (Fin.cast hu.symm i)) Profiles.limits c
          (keyFromTape (Profiles.layout shape) e).publicKey.bytes =
        projectProgram keys (fun _ => Profiles.budget use) i mkFuel (fun _ => {})
          (castProg hu (A r fun j => (keys (Fin.cast hu j)).publicKey.bytes)))
    (sha : ∀ i : Fin users,
      SHAComparison (Profiles.layout shape) (Profiles.budget use)
        (code i) Profiles.limits (coins * (2^384)^(users - 1)) slack) :
    let l := Profiles.layout shape
    let b := Profiles.budget use
    let q := (Profiles.certificate shape use).1
    let J := jointStopAllowanceFull b q
    mkWinsCount users l b limit mkFuel A * 2^256 ≤
      mkSamples users coins *
        (users * (J + (2^128 + J) + 2^128 +
          q * q * (2^128 + forestFiber b.stateless) + slack)) := by
  let l := Profiles.layout shape
  let b := Profiles.budget use
  let q := (Profiles.certificate shape use).1
  let J := jointStopAllowanceFull b q
  let singleBound := J + (2^128 + J) + 2^128 +
    q * q * (2^128 + forestFiber b.stateless) + slack
  cases users with
  | zero =>
    have hzero : mkWinsCount 0 l b limit mkFuel A = 0 := by
      unfold mkWinsCount
      apply List.countP_eq_zero.mpr
      intro ⟨te, r⟩ _
      simp only [Option.isSome]
      cases hcw : classicalWinner (fun _ => l) (fun _ => b) limit mkFuel (A r) te with
      | none => simp
      | some idx => exact Fin.elim0 idx
    dsimp only
    rw [hzero]
    simp
  | succ u =>
    have htargets := classical_targets (mkWorlds (u + 1) coins)
      (fun w => classicalWinner (fun _ => l) (fun _ => b) limit mkFuel (A w.2) w.1)
    have hmk : mkWinsCount (u + 1) l b limit mkFuel A =
        ((List.finRange (u + 1)).map fun i =>
          (mkWorlds (u + 1) coins).countP
            (fun w => classicalWinner (fun _ => l) (fun _ => b) limit mkFuel (A w.2) w.1 == some i)).sum :=
      htargets
    let extCoins := coins * (2^384)^u
    have hsamp : samples extCoins = mkSamples (u + 1) coins := by
      simp only [samples, mkSamples, extCoins]
      rw [@Nat.pow_succ' (2^384) u]
      ac_rfl
    have hperUser : ∀ i ∈ List.finRange (u + 1),
        (mkWorlds (u + 1) coins).countP
            (fun w => classicalWinner (fun _ => l) (fun _ => b) limit mkFuel (A w.2) w.1 == some i) * 2^256 ≤
          mkSamples (u + 1) coins * singleBound := by
      intro i _
      have shai : SHAComparison (Profiles.layout shape) (Profiles.budget use)
          (code i) Profiles.limits extCoins slack :=
        sha i
      have hcount_le :
          (mkWorlds (u + 1) coins).countP
              (fun w => classicalWinner (fun _ => l) (fun _ => b) limit mkFuel (A w.2) w.1 == some i) ≤
            winsCount (Profiles.layout shape) (Profiles.budget use)
              (Machine.adversary (n := extCoins) (code i) Profiles.limits) := by
        let qPred : Fin (2^384) × Fin extCoins → Bool := fun (e, c) =>
          let hpow : 0 < (2^384)^u := Nat.pow_pos (by decide)
          let r : Fin coins := ⟨c.val / (2^384)^u, (Nat.div_lt_iff_lt_mul hpow).mpr c.isLt⟩
          let rest := decodeTapes u ⟨c.val % (2^384)^u, Nat.mod_lt _ hpow⟩
          let te : Fin (u + 1) → Fin (2^384) := fun k => finCons e rest (swapIdx 0 i k)
          classicalWinner (fun _ => l) (fun _ => b) limit mkFuel (A r) te == some i
        have hbij := mkWorlds_eq_tapes_countP i
          (fun w => classicalWinner (fun _ => l) (fun _ => b) limit mkFuel (A w.2) w.1 == some i)
          qPred (fun e c => rfl)
        rw [hbij, winsCount_eq_countP]
        apply List.countP_mono_left
        intro ⟨e, c⟩ _ hwin
        dsimp only [qPred] at hwin
        rw [beq_iff_eq] at hwin
        let hpow : 0 < (2^384)^u := Nat.pow_pos (by decide)
        let r : Fin coins := ⟨c.val / (2^384)^u, (Nat.div_lt_iff_lt_mul hpow).mpr c.isLt⟩
        let rest := decodeTapes u ⟨c.val % (2^384)^u, Nat.mod_lt _ hpow⟩
        let te : Fin (u + 1) → Fin (2^384) := fun k => finCons e rest (swapIdx 0 i k)
        let keys := fun j => keyFromTape l (te j)
        have hproj := classicalWinner_project_wins (fun _ => l) (fun _ => b) limit mkFuel hlim (A r) te hwin
        have htei : te i = e := by
          simp only [te, swapIdx_right_eq_zero]
          rfl
        have hki : keys i = keyFromTape l e := by
          simp only [keys, htei]
        have hred : Machine.adversary (n := extCoins) (code i) Profiles.limits c
            (keyFromTape l e).publicKey.bytes =
            projectProgram keys (fun _ => b) i mkFuel (fun _ => {})
              (A r fun j => (keys j).publicKey.bytes) :=
          realizes rfl i e c
        rw [hred, ← hki]
        have hproj' :
            match run (keys i) b (b.stateful + b.stateless + b.hash + 1) {}
                (projectProgram keys (fun _ => b) i mkFuel (fun _ => {})
                  (A r fun j => (keys j).publicKey.bytes)) with
            | some (t, x) => wins b (keys i).publicKey t x = true
            | none => False := hproj
        cases hrun : run (keys i) b (b.stateful + b.stateless + b.hash + 1) {}
            (projectProgram keys (fun _ => b) i mkFuel (fun _ => {})
              (A r fun j => (keys j).publicKey.bytes)) with
        | none =>
          rw [hrun] at hproj'
          exact False.elim hproj'
        | some res =>
          rcases res with ⟨t, x⟩
          rw [hrun] at hproj'
          exact hproj'
      have hle := mk_per_user_bound shape use extCoins (code i) slack _ shai hcount_le
      rw [hsamp] at hle
      exact hle
    have hsum :
        ((List.finRange (u + 1)).map fun i =>
          (mkWorlds (u + 1) coins).countP
            (fun w => classicalWinner (fun _ => l) (fun _ => b) limit mkFuel (A w.2) w.1 == some i) * 2^256).sum ≤
          (u + 1) * (mkSamples (u + 1) coins * singleBound) := by
      have hm := sum_map_le_mul (List.finRange (u + 1))
        (fun i => (mkWorlds (u + 1) coins).countP
          (fun w => classicalWinner (fun _ => l) (fun _ => b) limit mkFuel (A w.2) w.1 == some i) * 2^256)
        (mkSamples (u + 1) coins * singleBound) hperUser
      simpa only [List.length_finRange] using hm
    have hmul_sum : ∀ (xs : List (Fin (u + 1))) (f : Fin (u + 1) → Nat) (k : Nat),
        (xs.map f).sum * k = (xs.map fun i => f i * k).sum := by
      intro xs f k
      induction xs with
      | nil => simp
      | cons x xs ih => simp [Nat.add_mul, ih]
    dsimp only
    rw [hmk, hmul_sum]
    have hreorg : (u + 1) * (mkSamples (u + 1) coins * singleBound) =
        mkSamples (u + 1) coins * ((u + 1) * singleBound) := by
      rw [Nat.mul_left_comm]
    have hfin : ((List.finRange (u + 1)).map fun i =>
        (mkWorlds (u + 1) coins).countP
          (fun w => classicalWinner (fun _ => l) (fun _ => b) limit mkFuel (A w.2) w.1 == some i) * 2^256).sum ≤
        mkSamples (u + 1) coins * ((u + 1) * singleBound) := by
      rw [← hreorg]
      exact hsum
    exact hfin

end Shrincs.Security.MultiKey
