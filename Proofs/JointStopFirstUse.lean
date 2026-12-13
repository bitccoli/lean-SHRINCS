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
    ∃ earlier ∈ stopPast,
      earlier.input = a ∧ ordinary earlier.phase = false := by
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
        have invisible : visible release stopPast a = false := by
          simp only [hidden,Bool.and_eq_true] at hiddenHit
          simpa using hiddenHit.1.2
        have noPublic :
            (stopPast.any fun e => ordinary e.phase && e.input == a) = false :=
          (Bool.or_eq_false_iff.mp (by simpa only [visible] using invisible)).2
        have privateRole : ordinary earlier.phase = false := by
          by_cases ord : ordinary earlier.phase = true
          · have found : (stopPast.any fun e =>
                ordinary e.phase && e.input == a) = true := by
              apply List.any_eq_true.mpr
              refine ⟨earlier,member,?_⟩
              simp [ord,input]
            simp [noPublic] at found
          · exact Bool.eq_false_iff.mpr ord
        exact ⟨earlier,member,input,privateRole⟩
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

/-- Before a hidden-hit stop, this raw input has never been queried in an
    ordinary phase. Earlier cache uses, if any, were private. -/
theorem joint_hidden_no_prior_public (release : Disclosure)
    {p : Query α} {s : Table} {past stopPast : Trace}
    {role : Phase} {a : Bytes}
    (hit : jointStopped release p s past = .hiddenHit stopPast role a) :
    ordinary role = true ∧
    (stopPast.any fun e => ordinary e.phase && e.input == a) = false ∧
    release stopPast a = false := by
  induction p generalizing s past with
  | done _ => simp [jointStopped] at hit
  | ask headRole headInput next ih =>
      by_cases hiddenHit : hidden release past s headRole headInput = true
      · have stopEq : stopPast = past ∧ role = headRole ∧ a = headInput := by
          simpa only [jointStopped,hiddenHit,ite_true,
            JointOutcome.hiddenHit.injEq] using hit.symm
        rcases stopEq with ⟨rfl,rfl,rfl⟩
        have ordinaryRole : ordinary role = true := by
          simp only [hidden,Bool.and_eq_true] at hiddenHit
          exact hiddenHit.1.1
        have invisible : visible release stopPast a = false := by
          simp only [hidden,Bool.and_eq_true] at hiddenHit
          simpa using hiddenHit.1.2
        obtain ⟨notReleased,noPublic⟩ := Bool.or_eq_false_iff.mp
          (by simpa only [visible] using invisible)
        exact ⟨ordinaryRole,noPublic,notReleased⟩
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
            exact ih d tailHit

/-- The first ordinary query clock for a raw input, allowing earlier private
    cache entries. This is the clock relevant to both joint stopping modes. -/
def FirstPublicUse (tr : Trace) (a : Bytes) : Prop :=
  ∃ before entry after,
    tr = before ++ entry :: after ∧
    ordinary entry.phase = true ∧ entry.input = a ∧
    a ∉ ((before.filter fun e => ordinary e.phase).map Entry.input)

/-- A hidden stop's current row is its first ordinary use. -/
theorem joint_hidden_first_public_use (release : Disclosure)
    {p : Query α} {s last : Table} {value : α}
    {tr : Trace} {stopPast : Trace} {role : Phase} {a : Bytes}
    (run : p.sample s = some (value,tr,last))
    (hit : jointStopped release p s [] = .hiddenHit stopPast role a) :
    FirstPublicUse tr a := by
  obtain ⟨before,row,after,split,pastEq,rowRole,rowInput⟩ :=
    joint_stop_sample_row release run (Or.inl hit)
  obtain ⟨ord,unseen,_⟩ := joint_hidden_no_prior_public release hit
  rw [pastEq] at unseen
  simp only [List.append_nil] at unseen
  refine ⟨before,row,after,split,by simpa [rowRole] using ord,rowInput,?_⟩
  intro member
  obtain ⟨prior,priorMem,priorInput⟩ := List.mem_map.mp member
  obtain ⟨inBefore,priorOrd⟩ := List.mem_filter.mp priorMem
  have found : (before.reverse.any fun e =>
      ordinary e.phase && e.input == a) = true := by
    apply List.any_eq_true.mpr
    refine ⟨prior,by simpa only [List.mem_reverse] using inBefore,?_⟩
    simp [priorOrd,priorInput]
  rw [unseen] at found
  cases found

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
  · obtain ⟨earlier,member,input,_⟩ :=
      joint_hidden_prior_row release exact hit
    exact ⟨earlier,member,input⟩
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

/-- With an initially empty cache, a hidden stop points back to a private
    producer row earlier in the same sampled trace. -/
theorem joint_hidden_sample_prior_private (release : Disclosure)
    {p : Query α} {last : Table} {value : α}
    {ds : List Digest} {tr stopPast : Trace}
    {role : Phase} {a : Bytes}
    (run : p.sample ⟨[],ds⟩ = some (value,tr,last))
    (hit : jointStopped release p ⟨[],ds⟩ [] =
      .hiddenHit stopPast role a) :
    ∃ before row after earlier,
      tr = before ++ row :: after ∧
      earlier ∈ before ∧
      earlier.input = a ∧ ordinary earlier.phase = false ∧
      row.input = a ∧ ordinary row.phase = true := by
  obtain ⟨before,row,after,split,pastEq,rowRole,rowInput⟩ :=
    joint_stop_sample_row release run (Or.inl hit)
  obtain ⟨earlier,member,input,privateRole⟩ :=
    joint_hidden_prior_row release (cacheTraceExact_empty ds) hit
  obtain ⟨ord,_,_⟩ := joint_hidden_no_prior_public release hit
  refine ⟨before,row,after,earlier,split,?_,input,privateRole,
    rowInput,by simpa [rowRole] using ord⟩
  rw [pastEq] at member
  simpa only [List.append_nil,List.mem_reverse] using member

/-- An input that appears in a finite trace has a first occurrence. If all
    occurrences in that trace are ordinary, its first occurrence is ordinary. -/
private theorem first_ordinary_in_trace (xs : Trace) (a : Bytes)
    (existsRow : ∃ row ∈ xs, row.input = a)
    (allOrdinary : ∀ row ∈ xs,
      row.input = a → ordinary row.phase = true) :
    ∃ before row after,
      xs = before ++ row :: after ∧
      ordinary row.phase = true ∧ row.input = a ∧
      a ∉ before.map Entry.input := by
  induction xs with
  | nil =>
      obtain ⟨_,mem,_⟩ := existsRow
      cases mem
  | cons head tail ih =>
      by_cases same : head.input = a
      · exact ⟨[],head,tail,rfl,
          allOrdinary head List.mem_cons_self same,same,by simp⟩
      · have tailRow : ∃ row ∈ tail, row.input = a := by
          obtain ⟨row,mem,input⟩ := existsRow
          rcases List.mem_cons.mp mem with first | later
          · subst row
            exact False.elim (same input)
          · exact ⟨row,later,input⟩
        obtain ⟨before,row,after,split,ord,input,fresh⟩ :=
          ih tailRow (by
            intro item mem eq
            exact allOrdinary item (List.mem_cons_of_mem _ mem) eq)
        refine ⟨head::before,row,after,?_,ord,input,?_⟩
        · simpa only [List.cons_append] using congrArg (List.cons head) split
        · simp only [List.map_cons,List.mem_cons,not_or]
          exact ⟨Ne.symm same,by simpa only [List.mem_map] using fresh⟩

/-- A sampled private-prequery stop supplies the same first-ordinary-use
    witness used by the fresh-residual analysis. -/
theorem joint_prequery_first_ordinary (release : Disclosure)
    {p : Query α} {s last : Table} {value : α}
    {tr : Trace} {stopPast : Trace} {role : Phase} {a : Bytes}
    (run : p.sample s = some (value,tr,last))
    (stop : jointStopped release p s [] =
      .prequeryReuse stopPast role a) :
    FirstOrdinaryOperand tr a := by
  obtain ⟨before,row,after,split,pastEq,_,_⟩ :=
    joint_stop_sample_row release run (Or.inr stop)
  obtain ⟨_,⟨earlier,member,_,input⟩,allOrdinary⟩ :=
    joint_prequery_prior_public release stop
  have existsRow : ∃ prior ∈ before, prior.input = a := by
    rw [pastEq] at member
    simp only [List.append_nil] at member
    exact ⟨earlier,by simpa only [List.mem_reverse] using member,input⟩
  have allBefore : ∀ prior ∈ before,
      prior.input = a → ordinary prior.phase = true := by
    intro prior member same
    apply allOrdinary prior
    · rw [pastEq]
      simpa only [List.append_nil,List.mem_reverse] using member
    · exact same
  obtain ⟨prior,entry,tail,beforeSplit,ord,input,fresh⟩ :=
    first_ordinary_in_trace before a existsRow allBefore
  refine ⟨prior,entry,tail ++ row :: after,?_,ord,input,fresh⟩
  rw [split,beforeSplit]
  simp only [List.append_assoc,List.cons_append]

theorem first_ordinary_operand_public_use
    {tr : Trace} {a : Bytes}
    (first : FirstOrdinaryOperand tr a) :
    FirstPublicUse tr a := by
  obtain ⟨before,entry,after,split,ord,input,noPrior⟩ := first
  refine ⟨before,entry,after,split,ord,input,?_⟩
  intro member
  obtain ⟨row,rowMem,rowInput⟩ := List.mem_map.mp member
  have inBefore := (List.mem_filter.mp rowMem).1
  exact noPrior (List.mem_map.mpr ⟨row,inBefore,rowInput⟩)

/-- Both joint-stop constructors identify the first public-use clock in the
    sampled trace. The clock is the stopped row for a hidden hit and an
    earlier row for private prequery reuse. -/
theorem joint_stop_first_public_use (release : Disclosure)
    {p : Query α} {s last : Table} {value : α}
    {tr : Trace} {stopPast : Trace} {role : Phase} {a : Bytes}
    (run : p.sample s = some (value,tr,last))
    (stop : jointStopped release p s [] = .hiddenHit stopPast role a ∨
      jointStopped release p s [] = .prequeryReuse stopPast role a) :
    FirstPublicUse tr a := by
  rcases stop with hit | reuse
  · exact joint_hidden_first_public_use release run hit
  · exact first_ordinary_operand_public_use
      (joint_prequery_first_ordinary release run reuse)

end Shrincs.Security.ROM.FirstHidden
