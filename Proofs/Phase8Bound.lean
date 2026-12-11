import Proofs.KeyPrediction
import Proofs.TapeBudget

namespace Shrincs.Security.ROM
open Shared DigestSpace
set_option exponentiation.threshold 512
attribute [local irreducible] domain Grinding.draws

def idealNumerator (l : Layout) (b : Budget) :=
  let q := Work.drawCap l b
  134659 * Concrete.targetCount b * 2^128 + q*q*(2^128 + forestFiber b.stateless)

def leakage (leak : Nat → Nat) := ((List.range 134659).map leak).sum

theorem ideal_bound (l b) (A : Adversary n) (leak)
    (keyed : KeyedPrediction l b A (Work.drawCap l b) leak) :
    forgery l b A (Work.drawCap l b) * domain.length ≤
      total n (Work.drawCap l b) * (idealNumerator l b + leakage leak * 2^128) := by
  let q := Work.drawCap l b
  have pre := prediction_bound l b A q leak keyed
  have scaled := Nat.mul_le_mul_right (2^128) pre
  rw [Nat.mul_assoc,show 2^128 * 2^128 = domain.length by rw [domain_length]] at scaled
  apply Nat.le_trans (ensemble l b A q)
  apply Nat.le_trans (Nat.add_le_add_right scaled _)
  apply Nat.le_of_eq
  have regroup (m t loss u pairs : Nat) :
      m*(t+loss)*u + m*pairs = m*(t*u+pairs+loss*u) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    ac_rfl
  exact regroup _ _ _ _ _

/-- One whole-game distinguishing loss for the concrete pinned SHA-256
    implementation. The closed VM bounds local computation and public advice.
    Both experiments use the same entropy and private-coin distributions. -/
def SHAComparison (l : Layout) (b : Budget) (code : List Machine.Op) (limits : Machine.Limits)
    (coins slack : Nat) : Prop :=
  let A := Machine.adversary (n := coins) code limits
  let q := Work.drawCap l b
  winsCount l b A * domain.length^q * domain.length ≤
    forgery l b A q * domain.length + total coins q * slack

theorem machine_bound (l b code limits coins leak slack)
    (keyed : KeyedPrediction l b (Machine.adversary (n := coins) code limits) (Work.drawCap l b) leak)
    (real : SHAComparison l b code limits coins slack) :
    winsCount l b (Machine.adversary (n := coins) code limits) * domain.length ≤
      samples coins * (idealNumerator l b + leakage leak * 2^128 + slack) := by
  let q := Work.drawCap l b
  have h := ideal_bound l b _ leak keyed
  have sum := Nat.le_trans real (Nat.add_le_add_right h _)
  have pos : 0 < domain.length^q := Nat.pow_pos (by rw [domain_length]; decide)
  apply Nat.le_of_mul_le_mul_right (c := domain.length^q) _ pos
  calc
    _ = winsCount l b (Machine.adversary (n := coins) code limits) * domain.length^q * domain.length := Nat.mul_right_comm ..
    _ ≤ _ := sum
    _ = _ := by
      have regroup (s d a z : Nat) : s*d*a+s*d*z = s*(a+z)*d := by
        rw [← Nat.mul_add,Nat.mul_right_comm]
      exact regroup _ _ _ _

namespace Profiles

def ux : Layout := ⟨.ux,8,by decide,by decide⟩
def bx : Layout := ⟨.bx,8,by decide,by decide⟩
def stateful : Budget := ⟨1,0,65536⟩
def stateless : Budget := ⟨0,1,65536⟩
def mixedUse : Budget := ⟨1,1,65536⟩
def repeatedSL : Budget := ⟨1,2,65536⟩
def limits : Machine.Limits := ⟨4096,65536,8192⟩

/-- A bound for the actual closed code and its private coin tape. The inequality
    in bits refers to the explicit ideal terms alone. -/
theorem scenario {l b bits} (small : idealNumerator l b * 2^bits < 2^256)
    (coins code leak slack)
    (keyed : KeyedPrediction l b (Machine.adversary (n := coins) code limits) (Work.drawCap l b) leak)
    (real : SHAComparison l b code limits coins slack) :
    idealNumerator l b * 2^bits < 2^256 ∧
    winsCount l b (Machine.adversary (n := coins) code limits) * domain.length ≤
      samples coins * (idealNumerator l b + leakage leak * 2^128 + slack) :=
  ⟨small,machine_bound l b code limits coins leak slack keyed real⟩

end Profiles
end Shrincs.Security.ROM
