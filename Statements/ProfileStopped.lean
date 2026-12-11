import Statements.StoppedClassical
import Statements.BitcoinProfiles

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace
set_option exponentiation.threshold 512
attribute [local irreducible] game domain experiments

/-- The stopped first-query argument applies to either Bitcoin tree layout
    and every signing quota. Its two scheme-dependent probabilities remain
    explicit until the adaptive operand concentration is proved. -/
theorem profile_stopped_bound (l : Layout) (b : Budget) (A : Adversary n)
    (T rho : Nat)
    (concentration : Density (winningGroups l b A (jointWorlds n (Work.drawCap l b))) T)
    (residual : (jointWorlds n (Work.drawCap l b)).countP (noHitOperand l b A) *
        domain.length ≤ total n (Work.drawCap l b) * rho) :
    forgery l b A (Work.drawCap l b) * domain.length ≤
      total n (Work.drawCap l b) *
        (Work.drawCap l b * T * 2^128 + rho +
          Work.drawCap l b * Work.drawCap l b * (2^128 + forestFiber b.stateless)) := by
  let q := Work.drawCap l b
  have first := winning_first_hit l b A (jointWorlds n q) T concentration
  rw [jointWorlds_count] at first
  have scaled := Nat.mul_le_mul_right (2^128) first
  rw [Nat.mul_assoc,show (2:Nat)^128 * 2^128 = domain.length by rw [domain_length]] at scaled
  have h := stopped_ensemble l b A q
  apply Nat.le_trans h
  rw [Nat.add_mul]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add scaled residual) (Nat.le_refl _))
  apply Nat.le_of_eq
  dsimp only [q]
  simp only [Nat.mul_add,Nat.mul_assoc]

/-- Concrete SHA-256 transfer for the same conditional profile bound. The
    allowance `slack` prices a whole-game comparison with the pinned hash. -/
theorem profile_sha_bound (l : Layout) (b : Budget) (coins : Nat)
    (code : List Machine.Op) (T rho slack : Nat)
    (concentration : Density
      (winningGroups l b (Machine.adversary (n := coins) code Profiles.limits)
        (jointWorlds coins (Work.drawCap l b))) T)
    (residual : (jointWorlds coins (Work.drawCap l b)).countP
        (noHitOperand l b (Machine.adversary (n := coins) code Profiles.limits)) *
          domain.length ≤ total coins (Work.drawCap l b) * rho)
    (sha : SHAComparison l b code Profiles.limits coins slack) :
    winsCount l b (Machine.adversary (n := coins) code Profiles.limits) * domain.length ≤
      samples coins *
        (Work.drawCap l b * T * 2^128 + rho +
          Work.drawCap l b * Work.drawCap l b * (2^128 + forestFiber b.stateless) + slack) := by
  have rom := profile_stopped_bound l b _ T rho concentration residual
  have both := Nat.le_trans sha (Nat.add_le_add_right rom _)
  have pos : 0 < domain.length^(Work.drawCap l b) := Nat.pow_pos (by rw [domain_length]; decide)
  apply Nat.le_of_mul_le_mul_right (c := domain.length^(Work.drawCap l b)) _ pos
  rw [Nat.mul_right_comm _ domain.length]
  refine Nat.le_trans both (Nat.le_of_eq ?_)
  rw [← Nat.mul_add,total]
  exact Nat.mul_right_comm _ _ _

/-- Every certified depth-eight Bitcoin profile instantiates the stopped
    theorem with its exact admitted draw cap. The first-hit concentration,
    no-hit residual and concrete SHA comparison are still named hypotheses. -/
theorem bitcoin_stopped_profile (shape : TreeShape) (use : Profiles.Usage)
    (coins : Nat) (code : List Machine.Op) (T rho slack : Nat)
    (concentration : Density
      (winningGroups (Profiles.layout shape) (Profiles.budget use)
        (Machine.adversary (n := coins) code Profiles.limits)
        (jointWorlds coins (Profiles.certificate shape use).1)) T)
    (residual : (jointWorlds coins (Profiles.certificate shape use).1).countP
        (noHitOperand (Profiles.layout shape) (Profiles.budget use)
          (Machine.adversary (n := coins) code Profiles.limits)) * domain.length ≤
          total coins (Profiles.certificate shape use).1 * rho)
    (sha : SHAComparison (Profiles.layout shape) (Profiles.budget use)
      code Profiles.limits coins slack) :
    let l := Profiles.layout shape
    let b := Profiles.budget use
    let q := (Profiles.certificate shape use).1
    winsCount l b (Machine.adversary (n := coins) code Profiles.limits) * 2^256 ≤
      samples coins *
        (q * T * 2^128 + rho + q*q*(2^128 + forestFiber b.stateless) + slack) := by
  have cap : Work.drawCap (Profiles.layout shape) (Profiles.budget use) =
      (Profiles.certificate shape use).1 := by
    cases shape <;> cases use <;> decide
  have h := profile_sha_bound (Profiles.layout shape) (Profiles.budget use)
    coins code T rho slack (by simpa only [cap] using concentration)
    (by simpa only [cap] using residual) sha
  simpa only [cap,domain_length] using h

/-- Direct stopped-ensemble bound bypassing `Density (winningGroups ...)`, which
    cannot hold for arbitrary adversaries that filter `winningGroups` on hidden
    draws. Any direct first-hit numerator bound `H` substitutes directly. -/
theorem profile_stopped_bound_direct (l : Layout) (b : Budget) (A : Adversary n)
    (H rho : Nat)
    (firstHit : (jointWorlds n (Work.drawCap l b)).countP
        (fun w => won l b A w.1 w.2.1 w.2.2 && actualHit l b A w.1 w.2.1 w.2.2) *
          domain.length ≤ total n (Work.drawCap l b) * H)
    (residual : (jointWorlds n (Work.drawCap l b)).countP (noHitOperand l b A) *
        domain.length ≤ total n (Work.drawCap l b) * rho) :
    forgery l b A (Work.drawCap l b) * domain.length ≤
      total n (Work.drawCap l b) *
        (H + rho + Work.drawCap l b * Work.drawCap l b * (2^128 + forestFiber b.stateless)) := by
  have h := stopped_ensemble l b A (Work.drawCap l b)
  apply Nat.le_trans h
  rw [Nat.add_mul]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add firstHit residual) (Nat.le_refl _))
  apply Nat.le_of_eq
  simp only [Nat.mul_add]

theorem profile_sha_bound_direct (l : Layout) (b : Budget) (coins : Nat)
    (code : List Machine.Op) (H rho slack : Nat)
    (firstHit : (jointWorlds coins (Work.drawCap l b)).countP
        (fun w =>
          won l b (Machine.adversary (n := coins) code Profiles.limits) w.1 w.2.1 w.2.2 &&
          actualHit l b (Machine.adversary (n := coins) code Profiles.limits) w.1 w.2.1 w.2.2) *
          domain.length ≤ total coins (Work.drawCap l b) * H)
    (residual : (jointWorlds coins (Work.drawCap l b)).countP
        (noHitOperand l b (Machine.adversary (n := coins) code Profiles.limits)) *
          domain.length ≤ total coins (Work.drawCap l b) * rho)
    (sha : SHAComparison l b code Profiles.limits coins slack) :
    winsCount l b (Machine.adversary (n := coins) code Profiles.limits) * domain.length ≤
      samples coins *
        (H + rho + Work.drawCap l b * Work.drawCap l b * (2^128 + forestFiber b.stateless) + slack) := by
  have rom := profile_stopped_bound_direct l b _ H rho firstHit residual
  have both := Nat.le_trans sha (Nat.add_le_add_right rom _)
  have pos : 0 < domain.length^(Work.drawCap l b) := Nat.pow_pos (by rw [domain_length]; decide)
  apply Nat.le_of_mul_le_mul_right (c := domain.length^(Work.drawCap l b)) _ pos
  rw [Nat.mul_right_comm _ domain.length]
  refine Nat.le_trans both (Nat.le_of_eq ?_)
  rw [← Nat.mul_add,total]
  exact Nat.mul_right_comm _ _ _

theorem bitcoin_stopped_profile_direct (shape : TreeShape) (use : Profiles.Usage)
    (coins : Nat) (code : List Machine.Op) (H rho slack : Nat)
    (firstHit : (jointWorlds coins (Profiles.certificate shape use).1).countP
        (fun w =>
          won (Profiles.layout shape) (Profiles.budget use)
            (Machine.adversary (n := coins) code Profiles.limits) w.1 w.2.1 w.2.2 &&
          actualHit (Profiles.layout shape) (Profiles.budget use)
            (Machine.adversary (n := coins) code Profiles.limits) w.1 w.2.1 w.2.2) *
          domain.length ≤ total coins (Profiles.certificate shape use).1 * H)
    (residual : (jointWorlds coins (Profiles.certificate shape use).1).countP
        (noHitOperand (Profiles.layout shape) (Profiles.budget use)
          (Machine.adversary (n := coins) code Profiles.limits)) * domain.length ≤
          total coins (Profiles.certificate shape use).1 * rho)
    (sha : SHAComparison (Profiles.layout shape) (Profiles.budget use)
      code Profiles.limits coins slack) :
    let l := Profiles.layout shape
    let b := Profiles.budget use
    let q := (Profiles.certificate shape use).1
    winsCount l b (Machine.adversary (n := coins) code Profiles.limits) * 2^256 ≤
      samples coins * (H + rho + q * q * (2^128 + forestFiber b.stateless) + slack) := by
  have cap : Work.drawCap (Profiles.layout shape) (Profiles.budget use) =
      (Profiles.certificate shape use).1 := by
    cases shape <;> cases use <;> decide
  have h := profile_sha_bound_direct (Profiles.layout shape) (Profiles.budget use)
    coins code H rho slack (by simpa only [cap] using firstHit)
    (by simpa only [cap] using residual) sha
  simpa only [cap,domain_length] using h

end Shrincs.Security.ROM.FirstHidden
