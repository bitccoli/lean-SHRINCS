import Proofs.NoHitRelease
import Statements.StoppedClassical

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxHeartbeats 1000000
attribute [local irreducible] bitcoinSchedule released game

/-- An eligible operand is first queried publicly before any prior invocation
    of that same raw input appears in the sampled trace. -/
def FreshPrequery (pk : StatefulPublicKey) (t : Transcript)
    (x : Triple) (tr : Trace) (last : Table) : Prop :=
  letI : HashSemantics := world last
  ∃ o a y before entry after, opening pk x = some o ∧
    y ∈ exposedTargets pk t ∧ Eligible pk t o a y ∧
    (∃ producer ∈ produces tr y, producer.input = a) ∧
    (∀ producer ∈ produces tr y, producer.input = a) ∧
    tr = before ++ entry::after ∧ truncate16 entry.output = y ∧
    ordinary entry.phase = true ∧
    entry.input = a ∧ a ∉ before.map Entry.input

/-- An eligible operand's first public query is after the current disclosure
    schedule made that raw input publicly replayable. -/
def ReleasedOperand (pk : StatefulPublicKey) (t : Transcript)
    (x : Triple) (tr : Trace) (last : Table) (release : Disclosure) : Prop :=
  letI : HashSemantics := world last
  ∃ o a y before entry after, opening pk x = some o ∧
    y ∈ exposedTargets pk t ∧ Eligible pk t o a y ∧
    (∃ producer ∈ produces tr y, producer.input = a) ∧
    tr = before ++ entry::after ∧ truncate16 entry.output = y ∧
    ordinary entry.phase = true ∧
    entry.input = a ∧ release before.reverse a = true

noncomputable def freshResidual (l : Layout) (b : Budget)
    (A : Adversary n) (w : Trial n) : Bool := by
  classical
  exact noHitOperand l b A w &&
    ((game l b A w.1 w.2.1).sample ⟨[],w.2.2⟩).any
      (fun (out,tr,last) => match out.2 with
        | some (t,x,true) => decide (FreshPrequery out.1 t x tr last)
        | _ => false)

noncomputable def releasedResidual (l : Layout) (b : Budget)
    (A : Adversary n) (w : Trial n) : Bool := by
  classical
  exact noHitOperand l b A w &&
    ((game l b A w.1 w.2.1).sample ⟨[],w.2.2⟩).any
      (fun (out,tr,last) => match out.2 with
        | some (t,x,true) =>
            letI : HashSemantics := world last
            decide (ReleasedOperand out.1 t x tr last
              (released out.1 (bitcoinSchedule l b A w.1 w.2.1)))
        | _ => false)

/-- Every no-hit operand match belongs to at least one of the two concrete
    first-public-use classes. -/
theorem no_hit_residual_split (l : Layout) (b : Budget)
    (A : Adversary n) (w : Trial n) :
    noHitOperand l b A w = true →
      freshResidual l b A w = true ∨ releasedResidual l b A w = true := by
  rcases w with ⟨e,r,ds⟩
  intro hit
  simp only [noHitOperand,Bool.and_eq_true] at hit
  have win : won l b A e r ds = true := hit.1.1
  have op : onTape (game l b A e r) operand ds = true :=
    hit.1.2
  have no : actualHit l b A e r ds = false := by
    cases h : actualHit l b A e r ds <;> simp [h] at hit ⊢
  cases run : (game l b A e r).sample ⟨[],ds⟩ with
  | none =>
      simp [onTape,run] at op
  | some result =>
      obtain ⟨⟨pk,out⟩,tr,last⟩ := result
      cases out with
      | none => simp [onTape,operand,run] at op
      | some triple =>
          obtain ⟨t,x,ok⟩ := triple
          cases ok with
          | false => simp [onTape,operand,run] at op
          | true =>
              have operandTrue : operand (pk,some (t,x,true)) tr last = true := by
                simpa only [onTape,run,Option.any_some] using op
              rcases no_hit_operand_origin run operandTrue no with
                ⟨o,a,y,before,entry,after,opened,target,eligible,producer,unique,split,outputMatch,role,eq,branch⟩
              rcases branch with fresh | released
              · left
                simp only [freshResidual,noHitOperand,win,op,no,Bool.not_false,
                  Bool.true_and,run,Option.any_some,
                  decide_eq_true_eq]
                exact ⟨o,a,y,before,entry,after,opened,target,eligible,
                  producer,unique,split,outputMatch,role,eq,fresh⟩
              · right
                letI : HashSemantics := world last
                have witness : ReleasedOperand pk t x tr last
                    (FirstHidden.released pk (bitcoinSchedule l b A e r)) := by
                  exact ⟨o,a,y,before,entry,after,opened,target,eligible,
                    producer,split,outputMatch,role,eq,released⟩
                simp only [releasedResidual,noHitOperand,win,op,no,Bool.not_false,
                  Bool.true_and,run,Option.any_some,
                  decide_eq_true_eq]
                exact witness

/-- The residual count is bounded by the separate released and fresh-prequery
    counts on any finite collection of actual game worlds. -/
theorem no_hit_residual_count (l : Layout) (b : Budget)
    (A : Adversary n) (worlds : List (Trial n)) :
    worlds.countP (noHitOperand l b A) ≤
      worlds.countP (freshResidual l b A) +
        worlds.countP (releasedResidual l b A) := by
  induction worlds with
  | nil => simp
  | cons w ws ih =>
      simp only [List.countP_cons]
      by_cases h : noHitOperand l b A w = true
      · rcases no_hit_residual_split l b A w h with fresh | released
        · simp [h,fresh]
          omega
        · simp [h,released]
          omega
      · have hf : noHitOperand l b A w = false := Bool.eq_false_iff.mpr h
        simp [hf]
        omega

end Shrincs.Security.ROM.FirstHidden
