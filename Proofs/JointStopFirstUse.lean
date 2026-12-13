import Proofs.JointStopChronology
import Proofs.CacheTraceExact

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

/-- A hidden hit names a key already in the cache, hence an earlier trace
    row when the cache and trace come from the same sampled execution. -/
theorem joint_hidden_prior_row (release : Disclosure)
    {p : Query α} {s : Table} {past stopPast : Trace}
    {role : Phase} {a : Bytes}
    (exact : CacheTraceExact s past)
    (hit : jointStopped release p s past = .hiddenHit stopPast role a) :
    ∃ earlier ∈ stopPast, earlier.input = a := by
  induction p generalizing s past with
  | done _ => simp [jointStopped] at hit
  | ask headRole headInput next ih =>
      by_cases hiddenHit : hidden release past s headRole headInput = true
      · have stopEq : stopPast = past ∧ role = headRole ∧ a = headInput := by
          simpa only [jointStopped,hiddenHit,ite_true,
            JointOutcome.hiddenHit.injEq] using hit.symm
        rcases stopEq with ⟨rfl,rfl,rfl⟩
        have cached : (s.answers.lookup a).isSome = true := by
          simp only [hidden,Bool.and_eq_true] at hiddenHit
          exact hiddenHit.2
        obtain ⟨earlier,member,input⟩ :=
          List.mem_map.mp (exact.cacheKeys a cached)
        exact ⟨earlier,member,input⟩
      by_cases reuse : prequeryReuse past headRole headInput = true
      · simp [jointStopped,hiddenHit,reuse] at hit
      · cases answer : s.answer headInput with
        | none => simp [jointStopped,hiddenHit,reuse,answer] at hit
        | some pair =>
            obtain ⟨d,u⟩ := pair
            have tailHit :
                jointStopped release (next d) u
                    (⟨headRole,headInput,d⟩::past) =
                  .hiddenHit stopPast role a := by
              simpa only [jointStopped,hiddenHit,reuse,
                Bool.false_eq_true,ite_false,answer] using hit
            exact ih d (exact.answer headRole answer) tailHit

/-- Public-prequery reuse has an earlier ordinary row with the exact input;
    the current private call is its first private use. -/
theorem prequery_reuse_prior_public
    {past : Trace} {role : Phase} {a : Bytes}
    (reuse : prequeryReuse past role a = true) :
    ordinary role = false ∧
    (∃ earlier ∈ past, ordinary earlier.phase = true ∧ earlier.input = a) ∧
    (∀ earlier ∈ past, earlier.input = a → ordinary earlier.phase = true) := by
  simp only [prequeryReuse,publicBeforePrivate,Bool.and_eq_true,
    Bool.not_eq_true',List.any_eq_true] at reuse
  rcases reuse with ⟨privateRole,seen,noPrivate⟩
  refine ⟨privateRole,?_,?_⟩
  · obtain ⟨earlier,member,found⟩ := seen
    simp only [beq_iff_eq] at found
    exact ⟨earlier,member,found.1,found.2⟩
  · intro earlier member same
    by_cases ord : ordinary earlier.phase = true
    · exact ord
    have impossible : (past.any fun e =>
        !ordinary e.phase && e.input == a) = true := by
      apply List.any_eq_true.mpr
      refine ⟨earlier,member,?_⟩
      simp [ord,same]
    simp [noPrivate] at impossible

/-- The prequery-reuse stopping constructor retains the public query in its
    accumulated history and has no earlier private call at that input. -/
theorem joint_prequery_prior_public (release : Disclosure)
    {p : Query α} {s : Table} {past stopPast : Trace}
    {role : Phase} {a : Bytes}
    (stop : jointStopped release p s past =
      .prequeryReuse stopPast role a) :
    ordinary role = false ∧
    (∃ earlier ∈ stopPast,
      ordinary earlier.phase = true ∧ earlier.input = a) ∧
    (∀ earlier ∈ stopPast,
      earlier.input = a → ordinary earlier.phase = true) := by
  induction p generalizing s past with
  | done _ => simp [jointStopped] at stop
  | ask headRole headInput next ih =>
      by_cases hiddenHit : hidden release past s headRole headInput = true
      · simp [jointStopped,hiddenHit] at stop
      by_cases reuse : prequeryReuse past headRole headInput = true
      · have stopEq : stopPast = past ∧ role = headRole ∧ a = headInput := by
          simpa only [jointStopped,hiddenHit,Bool.false_eq_true,ite_false,
            reuse,ite_true,JointOutcome.prequeryReuse.injEq] using stop.symm
        rcases stopEq with ⟨rfl,rfl,rfl⟩
        exact prequery_reuse_prior_public reuse
      · cases answer : s.answer headInput with
        | none => simp [jointStopped,hiddenHit,reuse,answer] at stop
        | some pair =>
            obtain ⟨d,u⟩ := pair
            have tailStop :
                jointStopped release (next d) u
                    (⟨headRole,headInput,d⟩::past) =
                  .prequeryReuse stopPast role a := by
              simpa only [jointStopped,hiddenHit,reuse,
                Bool.false_eq_true,ite_false,answer] using stop
            exact ih d tailStop

/-- A joint stop always concerns a raw input already seen earlier in the
    sampled chronology: privately for a hidden hit, publicly for reuse. -/
theorem joint_stop_prior_input (release : Disclosure)
    {p : Query α} {s : Table} {past stopPast : Trace}
    {role : Phase} {a : Bytes}
    (exact : CacheTraceExact s past)
    (stop : jointStopped release p s past = .hiddenHit stopPast role a ∨
      jointStopped release p s past = .prequeryReuse stopPast role a) :
    ∃ earlier ∈ stopPast, earlier.input = a := by
  rcases stop with hit | reuse
  · exact joint_hidden_prior_row release exact hit
  · obtain ⟨_,⟨earlier,member,_,input⟩,_⟩ :=
      joint_prequery_prior_public release reuse
    exact ⟨earlier,member,input⟩

/-- A completed sampled stop has a concrete earlier occurrence of the same
    raw input, strictly before the stopping row. -/
theorem joint_stop_sample_prior_row (release : Disclosure)
    {p : Query α} {s last : Table} {value : α}
    {tr past stopPast : Trace} {role : Phase} {a : Bytes}
    (exact : CacheTraceExact s past)
    (run : p.sample s = some (value,tr,last))
    (stop : jointStopped release p s past = .hiddenHit stopPast role a ∨
      jointStopped release p s past = .prequeryReuse stopPast role a) :
    ∃ before row after earlier,
      tr = before ++ row :: after ∧
      earlier ∈ past.reverse ++ before ∧
      earlier.input = a ∧ row.input = a := by
  obtain ⟨before,row,after,split,pastEq,_,rowInput⟩ :=
    joint_stop_sample_row release run stop
  obtain ⟨earlier,member,input⟩ :=
    joint_stop_prior_input release exact stop
  refine ⟨before,row,after,earlier,split,?_,input,rowInput⟩
  rw [pastEq] at member
  have reversed := List.mem_reverse.mpr member
  simpa only [List.reverse_append,List.reverse_reverse] using reversed

end Shrincs.Security.ROM.FirstHidden
