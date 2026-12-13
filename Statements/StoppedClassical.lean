import Statements.UxFirstHidden
import Proofs.NoHitOperand

namespace Shrincs.Security.ROM.FirstHidden
open Shared Grinding DigestSpace
attribute [local irreducible] game domain draws experiments
set_option exponentiation.threshold 512

def jointWorlds (n q : Nat) : List (Trial n) :=
  (experiments n q).map fun ((e,r),ds) => (e,r,ds)

theorem jointWorlds_count (n q : Nat) : (jointWorlds n q).length = total n q := by
  rw [jointWorlds,List.length_map,experiment_count]

noncomputable def noHitOperand (l b) (A : Adversary n) (w : Trial n) :=
  won l b A w.1 w.2.1 w.2.2 &&
    onTape (game l b A w.1 w.2.1) operand w.2.2 &&
    !actualHit l b A w.1 w.2.1 w.2.2

private theorem sum_inequality {α : Type} (xs : List α) (f g : α → Nat) (d c : Nat)
    (h : ∀ a, f a*d ≤ g a*d+c) : (xs.map f).sum*d ≤ (xs.map g).sum*d + xs.length*c := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.succ_mul]
    have := h a
    omega

/-- Whole-experiment classical bound with the first-hit, residual operand and
    sampled collision contributions shown separately. -/
theorem stopped_ensemble (l b) (A : Adversary n) (q) :
    let ws := jointWorlds n q
    let hit := fun w : Trial n => won l b A w.1 w.2.1 w.2.2 && actualHit l b A w.1 w.2.1 w.2.2
    forgery l b A q * domain.length ≤
      (ws.countP hit + ws.countP (noHitOperand l b A))*domain.length +
        total n q * (q*q*(2^128 + forestFiber b.stateless)) := by
  intro ws hit
  let f := fun er : Coins n => (draws domain q).countP (fun ds => won l b A er.1 er.2 ds)
  let yes := fun er : Coins n => (draws domain q).countP (fun ds => hit (er.1,er.2,ds))
  let no := fun er : Coins n => (draws domain q).countP (fun ds => noHitOperand l b A (er.1,er.2,ds))
  have part (er : Coins n) : f er * domain.length ≤ (yes er + no er)*domain.length +
      domain.length^q * (q*q*(2^128 + forestFiber b.stateless)) := by
    have h := mixed_restricted l b A er.1 er.2 q
      (fun ds => won l b A er.1 er.2 ds && !actualHit l b A er.1 er.2 ds)
    have eq (ds : List (List Digest)) :
        ds.countP (won l b A er.1 er.2) =
          ds.countP (fun d => hit (er.1,er.2,d)) +
          ds.countP (fun d => won l b A er.1 er.2 d && !actualHit l b A er.1 er.2 d) := by
      induction ds with
      | nil => simp
      | cons d ds ih =>
        by_cases hw : won l b A er.1 er.2 d = true <;>
          by_cases hh : actualHit l b A er.1 er.2 d = true <;>
          simp only [List.countP_cons,hit] at ih ⊢ <;> simp [hw,hh] <;> omega
    change (draws domain q).countP (won l b A er.1 er.2) * _ ≤ _
    rw [eq,Nat.add_mul,Nat.add_mul]
    have small := Nat.add_le_add_left h (yes er*domain.length)
    simpa only [yes,no,noHitOperand,won,Nat.add_assoc,
      Bool.and_assoc,Bool.and_self,Bool.and_comm,Bool.and_left_comm] using small
  have sep (xs : List (Coins n)) :
      (xs.map (fun v => yes v + no v)).sum = (xs.map yes).sum + (xs.map no).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  have h := sum_inequality (tapes n) f (fun v => yes v + no v) domain.length _ part
  rw [sep,sample_count,← Nat.mul_assoc] at h
  have hy : ws.countP hit = ((tapes n).map yes).sum := by
    simp only [ws,jointWorlds,experiments,List.countP_map,List.countP_flatMap,Function.comp_def,yes]
  have hn : ws.countP (noHitOperand l b A) = ((tapes n).map no).sum := by
    simp only [ws,jointWorlds,experiments,List.countP_map,List.countP_flatMap,Function.comp_def,no]
  rw [hy,hn,total]
  exact h

/-- The numeric stateful-only bound, leaving the two remaining hypotheses
    visible. The explicit ROM work and collision terms sum to at most 2^-87.
    The concrete SHA-256 comparison is a separate premise in Phase8Bound. -/
theorem ux_stateful_stopped_bound (A : Adversary n) (rho : Nat)
    (concentration : Density (uxCollisionFreeGroups A) uxOperandCap)
    (residual : (uxWorlds n).countP (noHitOperand Profiles.ux Profiles.stateful A) * domain.length ≤
      total n uxQueryCap * rho) :
    forgery Profiles.ux Profiles.stateful A uxQueryCap * domain.length ≤
      total n uxQueryCap * (2^169 + rho) := by
  have h := stopped_ensemble Profiles.ux Profiles.stateful A uxQueryCap
  have reach := ux_collision_free_certificate A concentration
  have le : (uxWorlds n).countP (uxWinHit A) * 2^88 ≤ total n uxQueryCap :=
    Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left (fun w _ => ux_winHit_admitted A w))) reach
  have first := Nat.mul_le_mul_right (2^168) le
  rw [Nat.mul_assoc,show (2:Nat)^88 * 2^168 = domain.length by rw [domain_length]] at first
  have co : uxQueryCap*uxQueryCap*(2^128 + forestFiber Profiles.stateful.stateless) ≤ 2^168 := by decide
  apply Nat.le_trans h
  rw [Nat.add_mul]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add first residual) (Nat.mul_le_mul_left _ co))
  apply Nat.le_of_eq
  rw [← Nat.mul_add,← Nat.mul_add]
  congr 1
  have eq : (2:Nat)^168 + 2^168 = 2^169 := by decide
  omega

/-- Transfer the split stateful-only bound to a closed SHA-256 adversary
    under the existing whole-game comparison premise. -/
theorem ux_stateful_sha_bound (coins : Nat) (code : List Machine.Op) (rho slack : Nat)
    (concentration : Density (uxCollisionFreeGroups (Machine.adversary (n := coins) code Profiles.limits)) uxOperandCap)
    (residual : (uxWorlds coins).countP
      (noHitOperand Profiles.ux Profiles.stateful (Machine.adversary (n := coins) code Profiles.limits)) *
        domain.length ≤ total coins uxQueryCap * rho)
    (sha : SHAComparison Profiles.ux Profiles.stateful code Profiles.limits coins slack) :
    winsCount Profiles.ux Profiles.stateful (Machine.adversary (n := coins) code Profiles.limits) *
      domain.length ≤ samples coins * (2^169 + rho + slack) := by
  have cap : Work.drawCap Profiles.ux Profiles.stateful = uxQueryCap := by decide
  unfold SHAComparison at sha
  simp only [cap] at sha
  have rom := ux_stateful_stopped_bound _ rho concentration residual
  have both := Nat.le_trans sha (Nat.add_le_add_right rom _)
  have pos : 0 < domain.length^uxQueryCap := Nat.pow_pos (by rw [domain_length]; decide)
  apply Nat.le_of_mul_le_mul_right (c := domain.length^uxQueryCap) _ pos
  rw [Nat.mul_right_comm _ domain.length]
  refine Nat.le_trans both (Nat.le_of_eq ?_)
  rw [← Nat.mul_add,total]
  exact Nat.mul_right_comm _ _ _

end Shrincs.Security.ROM.FirstHidden
