import Statements.MultiKey
import Proofs.DigestSpace

namespace Shrincs.Security.MultiKey
open Quantum
set_option exponentiation.threshold 512
attribute [local irreducible] DigestSpace.domain

/-- Cartesian product of the supplied alphabet, one independent coordinate
    per key or per supported hash input. -/
def vectors (alphabet : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n+1 => alphabet.flatMap (fun x => (vectors alphabet n).map (fun xs => Fin.cases x xs))

private theorem sum_constant (xs : List α) (k : Nat) : (xs.map (fun _ => k)).sum = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem vector_count (alphabet : List α) (n) : (vectors alphabet n).length = alphabet.length^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [vectors,List.length_flatMap,sum_constant,ih,Nat.pow_succ,Nat.mul_comm]

structure World (users rows coins : Nat) where
  entropy : Fin users → Fin (2^384)
  entries : Fin rows → Digest
  privateCoin : Fin coins

def worlds (users rows coins : Nat) : List (World users rows coins) :=
  (vectors (List.finRange (2^384)) users).flatMap (fun e =>
    (vectors DigestSpace.domain rows).flatMap (fun h =>
      (List.finRange coins).map (fun r => ⟨e,h,r⟩)))

theorem world_count (users rows coins) :
    (worlds users rows coins).length = (2^384)^users * ((2^256)^rows * coins) := by
  simp [worlds,List.length_flatMap,sum_constant,vector_count]

/-- Uniform key, oracle and private tapes with one marked-key sum per world.
    Divide both sides by world_count times 2^rounds for the Born probabilities.
    A fixed extension is supplied outside the random-function support. -/
theorem finite_random_function (layout : Fin users → Layout) (b : Fin users → Budget)
    (support : List Bytes) (outside : Bytes → Digest) (coins work addr rounds calls : Nat)
    (A : Fin coins → (Fin users → Bytes) → Circuit users (work+256+addr)) :
    let joint := worlds users support.length coins
    let circuit := fun (w : World users support.length coins) =>
      letI := tableOracle support w.entries outside
      play layout b work addr rounds calls (A w.privateCoin) w.entropy
    let v := initial (work+256+addr)
    (joint.map (fun w => (value false (List.finRange users) (circuit w)).score v)).sum ≤
      ((2:Int)^addr)^calls * (joint.map (fun w =>
        ((List.finRange users).map (fun i => (value true [i] (circuit w)).score v)).sum)).sum := by
  intro joint circuit v
  apply sum_worlds
  intro w _
  letI := tableOracle support w.entries outside
  exact bitcoin_quantum_multi layout b work addr rounds calls (A w.privateCoin) w.entropy

end Shrincs.Security.MultiKey
