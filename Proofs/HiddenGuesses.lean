import Proofs.ConcreteBound

namespace Shrincs.Security.Concrete
open Grinding DigestSpace

/-- Equality-only access to a fixed set of hidden 128-bit operands. A strategy
    may depend on earlier replies and on arbitrary independent public data. -/
inductive Guesser where
  | stop
  | ask (value : Node) (next : Bool → Guesser)

def guessHit (secrets : List Node) : Nat → Guesser → Bool
  | 0,_ | _,.stop => false
  | n+1,.ask x next =>
    let answer := decide (x ∈ secrets)
    answer || guessHit secrets n (next answer)

def onMiss : Nat → Guesser → List Node
  | 0,_ | _,.stop => []
  | n+1,.ask x next => x :: onMiss n (next false)

private theorem guesses_length (q p) : (onMiss q p).length ≤ q := by
  induction q generalizing p with
  | zero => simp [onMiss]
  | succ n ih => cases p <;> simp [onMiss,ih]

private theorem guessed (hidden q p) : guessHit hidden q p = true ↔ ∃ x ∈ hidden, x ∈ onMiss q p := by
  induction q generalizing p with
  | zero => simp [guessHit,onMiss]
  | succ q ih =>
    cases p with
    | stop => simp [guessHit,onMiss]
    | ask v next =>
      by_cases mem : v ∈ hidden
      · simp only [guessHit,onMiss,mem,decide_true,Bool.true_or,true_iff]
        exact ⟨v,mem,List.mem_cons_self⟩
      · simp only [guessHit,onMiss,mem,decide_false,Bool.false_or,ih]
        exact ⟨fun ⟨x,h,m⟩ => ⟨x,h,List.mem_cons_of_mem _ m⟩,
          fun ⟨x,h,m⟩ => ⟨x,h,(List.mem_cons.mp m).resolve_left (fun eq => mem (eq ▸ h))⟩⟩

/-- Q equality guesses against T independent uniform hidden operands have
    success probability at most Q*T/2^128. The concrete SHA recovery game also
    exposes signing and hash information; its excess is explicit in mixed_bound. -/
theorem hidden_guesses (p : Guesser) (q T : Nat) :
    (draws domain T).countP (fun tape => guessHit (tape.map truncate16) q p) * 2^128 ≤
      domain.length^T * (q*T) := by
  have bound := fresh_targets (fun _ : Unit => onMiss q p) (fun _ _ => ()) () T q (fun _ => guesses_length ..)
  rw [Nat.mul_comm q T]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left ?_)) bound
  intro tape member hit
  obtain ⟨x,hx,seen⟩ := (guessed ..).mp hit
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  clear member hit
  induction tape with
  | nil => cases hd
  | cons a xs ih =>
    rcases List.mem_cons.mp hd with rfl | ht
    · simp [Probability.hits,seen]
    · exact Bool.or_eq_true_iff.mpr (Or.inr (ih ht (List.mem_map_of_mem ht)))

end Shrincs.Security.Concrete
