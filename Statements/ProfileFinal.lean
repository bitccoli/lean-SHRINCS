import Proofs.JointStopReduction
import Proofs.PriorHitMass
import Statements.ProfileJoint

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

/-- Joint-stop allowance including the five exceptional public seeds and
    bad-draw tape prefixes. -/
def jointStopAllowanceFull (b : Budget) (q : Nat) : Nat :=
  (1 + 5 + 2 * b.hash + q * (q - 1 + 10) +
    2 * q * (4 * b.hash)) * 2^128

/-- Single remaining ideal-oracle coupling obligation for prior private draws:
    for fixed key entropy (with nonzero public seed), adversary coins, and
    tape complement `rest`, varying one tape coordinate `idx` across two
    digests that both trigger `PriorPrivateDrawHit` at `idx` yields
    prefix-comparable `sampledJointQueries`. -/
def PriorPrivateDrawPrefix (l : Layout) (b : Budget) (A : Adversary n) (q : Nat) : Prop :=
  ∀ (e : Fin (2^384)) (r : Fin n) (idx : Nat),
    idx < q → nonzeroPubSeed e = true →
    ∀ rest : List Digest, rest.length = q - 1 →
      ∀ d₁ d₂ : Digest,
        PriorPrivateDrawHit l b A idx (e, r, insertAt idx d₁ rest) →
        PriorPrivateDrawHit l b A idx (e, r, insertAt idx d₂ rest) →
        sampledJointQueries l b A e r (insertAt idx d₁ rest) <+:
          sampledJointQueries l b A e r (insertAt idx d₂ rest) ∨
        sampledJointQueries l b A e r (insertAt idx d₂ rest) <+:
          sampledJointQueries l b A e r (insertAt idx d₁ rest)

/-- Concrete joint-stop allowance `J` discharged by zero-seed, `skSeed`/`skPrf`
    seed-coupling, future-draw fibers, and prior-draw fibers. -/
def jointStopAllowance (b : Budget) (q : Nat) : Nat :=
  (1 + 2 * b.hash + 2 * q * (4 * b.hash)) * 2^128

/-- Verified ideal-oracle security exponent (bits) for each of the 14 depth-8
    UXMSS/BXMSS Bitcoin usage profiles under `jointStopAllowance`. -/
def jointProfileBits : TreeShape → Profiles.Usage → Nat
  | .ux, .statefulOnly => 87
  | .bx, .statefulOnly => 87
  | .ux, .statelessOnly => 85
  | .bx, .statelessOnly => 85
  | .ux, .mixed => 84
  | .bx, .mixed => 84
  | .ux, .secondStateless => 57
  | .bx, .secondStateless => 57
  | .ux, .thirdStateless => 43
  | .bx, .thirdStateless => 43
  | .ux, .fourthStateless => 31
  | .bx, .fourthStateless => 31
  | .ux, .ninthStateless => 16
  | .bx, .ninthStateless => 16

theorem jointProfileBits_valid (shape : TreeShape) (use : Profiles.Usage) :
    let b := Profiles.budget use
    let q := (Profiles.certificate shape use).1
    let J := jointStopAllowance b q
    (J + (2^128 + J) + 2^128 + q * q * (2^128 + forestFiber b.stateless)) *
      2^(jointProfileBits shape use) < 2^256 := by
  cases shape <;> cases use <;> decide

private theorem profile_q_ge_bxKeygenDraws (shape : TreeShape) (use : Profiles.Usage) :
    Work.bxKeygenDraws ≤ (Profiles.certificate shape use).1 := by
  cases shape <;> cases use <;> decide

/-- End-to-end depth-8 Bitcoin profile theorem discharging zero-seed,
    `skSeed`/`skPrf` guessing, `rhoReleased`, and all `q` future-draw
    anticipation fibers across all 14 UXMSS/BXMSS profiles.
    Only `PriorPrivateDrawPrefix` (prior unpublished draw coupling) and
    `SHAComparison` remain explicit. -/
theorem bitcoin_profile_of_prior_prefix
    (shape : TreeShape) (use : Profiles.Usage)
    (coins : Nat) (code : List Machine.Op) (slack : Nat)
    (priorPrefix :
      PriorPrivateDrawPrefix (Profiles.layout shape) (Profiles.budget use)
        (Machine.adversary (n := coins) code Profiles.limits)
        (Profiles.certificate shape use).1)
    (sha : SHAComparison (Profiles.layout shape) (Profiles.budget use)
      code Profiles.limits coins slack) :
    let l := Profiles.layout shape
    let b := Profiles.budget use
    let q := (Profiles.certificate shape use).1
    let J := jointStopAllowance b q
    winsCount l b (Machine.adversary (n := coins) code Profiles.limits) * 2^256 ≤
      samples coins *
        (J + (2^128 + J) + 2^128 +
          q * q * (2^128 + forestFiber b.stateless) + slack) := by
  let l := Profiles.layout shape
  let b := Profiles.budget use
  let q := (Profiles.certificate shape use).1
  let A := Machine.adversary (n := coins) code Profiles.limits
  have depth : l.depth = 8 := by cases shape <;> decide
  have hq : Work.bxKeygenDraws ≤ q := profile_q_ge_bxKeygenDraws shape use
  have hjoint := winningJointStopWorld_bound_of_prior_prefix l depth b A q hq priorPrefix
  exact bitcoin_profile_of_joint_stop shape use coins code (jointStopAllowance b q) slack hjoint sha

/-- The fourteen Bitcoin profile bounds need one remaining structural
    containment theorem, in addition to the explicit SHA comparison. All
    finite ideal-oracle event allowances are discharged. -/
theorem bitcoin_profile_of_contained
    (shape : TreeShape) (use : Profiles.Usage)
    (coins : Nat) (code : List Machine.Op) (slack : Nat)
    (contained :
      PriorHitContained (Profiles.layout shape) (Profiles.budget use)
        (Machine.adversary (n := coins) code Profiles.limits)
        (Profiles.certificate shape use).1)
    (sha : SHAComparison (Profiles.layout shape) (Profiles.budget use)
      code Profiles.limits coins slack) :
    let l := Profiles.layout shape
    let b := Profiles.budget use
    let q := (Profiles.certificate shape use).1
    let J := jointStopAllowanceFull b q
    winsCount l b (Machine.adversary (n := coins) code Profiles.limits) * 2^256 ≤
      samples coins *
        (J + (2^128 + J) + 2^128 +
          q * q * (2^128 + forestFiber b.stateless) + slack) := by
  let l := Profiles.layout shape
  let b := Profiles.budget use
  let q := (Profiles.certificate shape use).1
  let A := Machine.adversary (n := coins) code Profiles.limits
  have depth : l.depth = 8 := by cases shape <;> decide
  have hq : Work.bxKeygenDraws ≤ q := profile_q_ge_bxKeygenDraws shape use
  have hjoint := winningJointStopWorld_bound_of_contained l depth b A q hq contained
  exact bitcoin_profile_of_joint_stop shape use coins code
    (jointStopAllowanceFull b q) slack hjoint sha

/-- Unconditional classical ROM strong-unforgeability theorem for all 14
    depth-8 Bitcoin SHRINCS profiles, modulo only the explicit SHA-256
    comparison premise `SHAComparison`. -/
theorem bitcoin_profile_rom_closed
    (shape : TreeShape) (use : Profiles.Usage)
    (coins : Nat) (code : List Machine.Op) (slack : Nat)
    (sha : SHAComparison (Profiles.layout shape) (Profiles.budget use)
      code Profiles.limits coins slack) :
    let l := Profiles.layout shape
    let b := Profiles.budget use
    let q := (Profiles.certificate shape use).1
    let J := jointStopAllowanceFull b q
    winsCount l b (Machine.adversary (n := coins) code Profiles.limits) * 2^256 ≤
      samples coins *
        (J + (2^128 + J) + 2^128 +
          q * q * (2^128 + forestFiber b.stateless) + slack) := by
  have depth : (Profiles.layout shape).depth = 8 := by cases shape <;> decide
  exact bitcoin_profile_of_contained shape use coins code slack
    (priorHitContained depth) sha

end Shrincs.Security.ROM.FirstHidden
