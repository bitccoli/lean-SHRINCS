import Proofs.ReleasedReplayStop

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- The input was first introduced by an ordinary call. The trace is stored
    newest first, but order is immaterial while there has been no private use. -/
def publicBeforePrivate (past : Trace) (a : Bytes) : Bool :=
  past.any (fun e => ordinary e.phase && e.input == a) &&
  !past.any (fun e => !ordinary e.phase && e.input == a)

/-- Stop before a private call reuses an earlier public prequery. -/
def prequeryReuse (past : Trace) (role : Phase) (a : Bytes) : Bool :=
  !ordinary role && publicBeforePrivate past a

inductive JointOutcome (α : Type) where
  | done (value : α) (past : Trace)
  | exhausted (past : Trace)
  | hiddenHit (past : Trace) (role : Phase) (input : Bytes)
  | prequeryReuse (past : Trace) (role : Phase) (input : Bytes)

def JointOutcome.isStop : JointOutcome α → Bool
  | .hiddenHit .. | .prequeryReuse .. => true
  | _ => false

def JointOutcome.stopInput? : JointOutcome α → Option Bytes
  | .hiddenHit _ _ a | .prequeryReuse _ _ a => some a
  | _ => none

def jointStopped (release : Disclosure) : Query α → Table → Trace → JointOutcome α
  | .done x, _, past => .done x past
  | .ask role a next, s, past =>
    if hidden release past s role a then .hiddenHit past role a
    else if prequeryReuse past role a then .prequeryReuse past role a
    else
      match s.answer a with
      | none => .exhausted past
      | some (d,u) => jointStopped release (next d) u (⟨role,a,d⟩::past)

/-- Ordinary queries made after the supplied initial past, up to a joint
    stop. A reuse contributes no new query, because its input was queried
    earlier. -/
def jointPublicQueries (release : Disclosure) : Query α → Table → Trace → List Bytes
  | .done _, _, _ => []
  | .ask role a next, s, past =>
    if hidden release past s role a then [a]
    else if prequeryReuse past role a then []
    else
      match s.answer a with
      | none => []
      | some (d,u) =>
        let rest := jointPublicQueries release (next d) u (⟨role,a,d⟩::past)
        if ordinary role then a::rest else rest

/-- A first-hidden-query hit is caught by the joint stop, possibly earlier
    as a public-prequery reuse. -/
theorem stopped_hit_implies_joint_stop
    (release : Disclosure) (p : Query α) (s : Table) (past : Trace)
    (hit : isHit (stopped false release p s past) = true) :
    (jointStopped release p s past).isStop = true := by
  induction p generalizing s past with
  | done =>
      simp [stopped,isHit] at hit
  | ask role a next ih =>
      by_cases hh : hidden release past s role a = true
      · simp [jointStopped,JointOutcome.isStop,hh]
      by_cases reuse : prequeryReuse past role a = true
      · simp [jointStopped,JointOutcome.isStop,hh,reuse]
      cases answer : s.answer a with
      | none =>
          simp [stopped,isHit,hh,answer] at hit
      | some pair =>
          obtain ⟨d,u⟩ := pair
          have tailHit : isHit (stopped false release (next d) u
              (⟨role,a,d⟩::past)) = true := by
            simpa [stopped,hh,answer,isHit] using hit
          simpa [jointStopped,hh,reuse,answer] using
            ih d u (⟨role,a,d⟩::past) tailHit

/-- The stopping input is either in the new public-query list or in the
    public portion of the caller's initial past. -/
theorem joint_stop_input_seen
    (release : Disclosure) (p : Query α) (s : Table) (past : Trace)
    {a : Bytes}
    (stop : (jointStopped release p s past).stopInput? = some a) :
    a ∈ jointPublicQueries release p s past ∨
      a ∈ (past.filter fun e => ordinary e.phase).map Entry.input := by
  induction p generalizing s past with
  | done =>
      simp [jointStopped,JointOutcome.stopInput?] at stop
  | ask role b next ih =>
      by_cases hh : hidden release past s role b = true
      · simp [jointStopped,JointOutcome.stopInput?,hh] at stop
        left
        simpa [jointPublicQueries,hh] using stop.symm
      by_cases reuse : prequeryReuse past role b = true
      · simp [jointStopped,JointOutcome.stopInput?,hh,reuse] at stop
        right
        have decomp : ordinary role = false ∧
            (∃ entry ∈ past, ordinary entry.phase = true ∧ entry.input = b) ∧
            (∀ entry ∈ past, ordinary entry.phase = false → entry.input ≠ b) := by
          simpa [prequeryReuse,publicBeforePrivate] using reuse
        obtain ⟨_,⟨entry,mem,rolePub,inputEq⟩,_⟩ := decomp
        subst a
        exact List.mem_map.mpr ⟨entry,List.mem_filter.mpr ⟨mem,rolePub⟩,inputEq⟩
      cases answer : s.answer b with
      | none =>
          simp [jointStopped,JointOutcome.stopInput?,hh,reuse,answer] at stop
      | some pair =>
          obtain ⟨d,u⟩ := pair
          have tailStop : (jointStopped release (next d) u
              (⟨role,b,d⟩::past)).stopInput? = some a := by
            simpa [jointStopped,hh,reuse,answer] using stop
          rcases ih d u (⟨role,b,d⟩::past) tailStop with later | initial
          · left
            simp only [jointPublicQueries,hh,reuse,answer]
            cases hrole : ordinary role
            · exact later
            · exact List.mem_cons_of_mem _ later
          · cases hrole : ordinary role with
            | false =>
                right
                simpa [List.filter_cons,hrole] using initial
            | true =>
                simp [hrole] at initial
                rcases initial with rfl | old
                · left
                  simp [jointPublicQueries,hh,reuse,answer,hrole]
                · exact Or.inr (by simpa only [List.mem_map,List.mem_filter] using old)

/-- With an empty initial past, every joint stopping input is among the
    counted ordinary queries. -/
theorem joint_stop_mem_publicQueries
    (release : Disclosure) (p : Query α) (s : Table) {a : Bytes}
    (stop : (jointStopped release p s []).stopInput? = some a) :
    a ∈ jointPublicQueries release p s [] := by
  rcases joint_stop_input_seen release p s [] stop with hit | prior
  · exact hit
  · simp at prior

private def exampleDigest : Digest := ⟨List.replicate 32 0,by simp⟩
private def examplePast : Trace := [⟨.direct,[1],exampleDigest⟩]
private def exampleProgram : Query Unit := .ask .signing [1] fun _ => .done ()
private def noRelease : Disclosure := fun _ _ => false

/-- The advertised stop-input membership theorem is false for a nonempty
    initial past: the earlier public query may lie outside the returned list.
    State it for an empty initial past, or include past's public inputs. -/
theorem joint_reuse_nonempty_past_counterexample :
    jointStopped noRelease exampleProgram ⟨[],[]⟩ examplePast =
      .prequeryReuse examplePast .signing [1] ∧
    jointPublicQueries noRelease exampleProgram ⟨[],[]⟩ examplePast = [] := by
  constructor <;> rfl

end Shrincs.Security.ROM.FirstHidden
