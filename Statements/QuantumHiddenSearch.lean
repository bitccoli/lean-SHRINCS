import Proofs.QuantumHybrid
import Statements.QuantumTapes

namespace Shrincs.Security.MultiKey
open Quantum
set_option exponentiation.threshold 2048

private theorem repeated (xs : List α) (k : Nat) :
    (xs.map (fun _ => k)).sum = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

private theorem selected (xs : List α) (p : α → Bool) (k : Nat) :
    (xs.map (fun x => if p x then k else 0)).sum = xs.countP p*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h,ih,Nat.succ_mul,Nat.add_comm]

/-- Exact marginal of an independent per-key tape coordinate. -/
theorem vector_marginal (alphabet : List α) (n : Nat) (i : Fin (n+1)) (p : α → Bool) :
    (vectors alphabet (n+1)).countP (fun w => p (w i)) = alphabet.countP p * alphabet.length^n := by
  have front (m : Nat) : (vectors alphabet (m+1)).countP (fun w => p (w 0)) =
      alphabet.countP p * alphabet.length^m := by
    rw [show vectors alphabet (m+1) = alphabet.flatMap (fun x =>
      (vectors alphabet m).map (fun xs => Fin.cases x xs)) from rfl,List.countP_flatMap]
    simp only [List.countP_map,Function.comp_def,Fin.cases_zero]
    have h (x) : (vectors alphabet m).countP (fun _ => p x) =
        if p x then alphabet.length^m else 0 := by
      cases p x <;> simp [vector_count]
    simp only [h,selected]
  induction n with
  | zero =>
    have eq : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact front 0
  | succ n ih =>
    induction i using Fin.cases with
    | zero => exact front (n+1)
    | succ j =>
      rw [show vectors alphabet (n+1+1) = alphabet.flatMap (fun x =>
        (vectors alphabet (n+1)).map (fun xs => Fin.cases x xs)) from rfl,List.countP_flatMap]
      simp only [List.countP_map,Function.comp_def,Fin.cases_succ,ih,repeated,Nat.pow_succ]
      ac_rfl

def hiddenSeedSpace : Nat := 2^128
abbrev EightTapes := Fin 8 → Fin hiddenSeedSpace
def eightWorlds : List EightTapes := vectors (List.finRange hiddenSeedSpace) 8
attribute [local irreducible] eightWorlds hiddenSeedSpace vectors

abbrev eightIncidence : Nat := 8*2^19*hiddenSeedSpace^7

private theorem any_count {α : Type} (ws : List α) (ks : List β) (p : β → α → Bool) :
    ws.countP (fun w => ks.any (fun k => p k w)) ≤ (ks.map (fun k => ws.countP (p k))).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have pair (xs : List α) : xs.countP (fun w => p k w || ks.any (fun j => p j w)) ≤
        xs.countP (p k) + xs.countP (fun w => ks.any (fun j => p j w)) := by
      induction xs with
      | nil => simp
      | cons w ws step =>
        cases h : p k w <;> cases g : ks.any (fun j => p j w) <;> simp [h,g] <;> omega
    exact Nat.le_trans (pair ws) (Nat.add_le_add_left ih _)

def markedEight (need : Fin 8 → Nat → Fin hiddenSeedSpace → Bool)
    (w : EightTapes) (address : Nat) :=
  (List.finRange 8).any fun k => need k address (w k)

theorem eight_incidence (need : Fin 8 → Nat → Fin hiddenSeedSpace → Bool)
    (cap : ∀ k i, (List.finRange hiddenSeedSpace).countP (need k i) ≤ 2^19) (i : Nat) :
    eightWorlds.countP (fun w => markedEight need w i) ≤ eightIncidence := by
  apply Nat.le_trans (any_count eightWorlds (List.finRange 8) (fun k w => need k i (w k)))
  have bound (k : Fin 8) : eightWorlds.countP (fun w => need k i (w k)) ≤ 2^19*hiddenSeedSpace^7 := by
    unfold eightWorlds
    change (vectors (List.finRange hiddenSeedSpace) (7+1)).countP (fun w => need k i (w k)) ≤ _
    rw [vector_marginal (n := 7),List.length_finRange]
    exact Nat.mul_le_mul_right _ (cap k i)
  have sumCap (xs : List (Fin 8)) :
      (xs.map (fun k => eightWorlds.countP (fun w => need k i (w k)))).sum ≤
        xs.length*(2^19*hiddenSeedSpace^7) := by
    induction xs with
    | nil => simp
    | cons k ks ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm (ks.length * (2^19*hiddenSeedSpace^7))]
      exact Nat.add_le_add (bound k) ih
  simpa only [List.length_finRange,eightIncidence,Nat.mul_assoc] using sumCap (List.finRange 8)

/-- Eight independent uniform hidden tapes, up to 2^19 matching labels per
    key and address, and at most 65,536 coherent calls. Each changed oracle
    must satisfy the exposure bound used by lookupStep. This is a hidden
    search lemma, independent of the SHRINCS signing experiment. -/
theorem eight_key_search (need : Fin 8 → Nat → Fin hiddenSeedSpace → Bool)
    (cap : ∀ k i, (List.finRange hiddenSeedSpace).countP (need k i) ≤ 2^19)
    (t : Hybrid eightWorlds (base+a) (4*eightIncidence))
    (calls : t.calls ≤ 65536) :
    (eightWorlds.map (fun u => addressMass base (markedEight need u) a 0 (t.world u))).sum * 2^70 ≤
      (eightWorlds.length : Int)*mass _ t.base := by
  have h := hybrid_search t (markedEight need) eightIncidence (eight_incidence need cap)
  have budget : (t.calls : Int) + 1 ≤ 65537 := by
    have := Int.ofNat_le.mpr calls
    omega
  have nonneg : 0 ≤ (t.calls:Int)+1 := by have := Int.natCast_nonneg t.calls; omega
  have factors : 2*(eightIncidence:Int) +
      2*((t.calls:Int)+1)*((t.calls:Int)+1)*(↑(4*eightIncidence : Nat):Int) ≤
      2*(eightIncidence:Int)+2*65537*65537*(↑(4*eightIncidence : Nat):Int) := by
    have a := Int.mul_le_mul_of_nonneg_right budget nonneg
    have b := Int.mul_le_mul_of_nonneg_left budget (by decide : (0:Int) ≤ 65537)
    have sq := Int.le_trans a b
    have scaled := Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left sq (by decide : (0:Int) ≤ 2)) (Int.natCast_nonneg (4*eightIncidence))
    simpa only [← Int.mul_assoc] using Int.add_le_add_left scaled (2*(eightIncidence:Int))
  have size : eightWorlds.length = hiddenSeedSpace^8 := by
    rw [eightWorlds,vector_count,List.length_finRange]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_right h (by decide))
  rw [Int.mul_right_comm _ (mass _ t.base),size]
  apply Int.mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_right factors (by decide))
  unfold eightIncidence hiddenSeedSpace
  decide +kernel

end Shrincs.Security.MultiKey
