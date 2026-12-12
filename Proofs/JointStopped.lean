import Proofs.ReleasedReplayStop
import Proofs.StoppedCoupling
import Proofs.PublicReplay

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

theorem OrdOnly.bind_head {p : Query α} {f : α → Query β}
    (h : OrdOnly (p >>= f)) : OrdOnly p := by
  induction p with
  | done x => exact .done x
  | ask role a next ih =>
      cases h with
      | ask ord rest => exact .ask ord (fun d => ih d (rest d))

theorem OrdOnly.bind_unit_tail {p : Query Unit} {q : Query β}
    (h : OrdOnly (p >>= fun _ => q)) : OrdOnly q := by
  induction p with
  | done x =>
      change OrdOnly q at h
      exact h
  | ask role a next ih =>
      cases h with
      | ask _ rest =>
          let d : Digest := ⟨List.replicate 32 0,by simp⟩
          exact ih d (rest d)

theorem OrdOnly.sample_ordinary {p : Query α} {s last : Table}
    {x : α} {tr : Trace} (h : OrdOnly p)
    (run : p.sample s = some (x,tr,last)) :
    ∀ entry ∈ tr, ordinary entry.phase = true := by
  induction h generalizing s last x tr with
  | done _ =>
      cases run
      simp
  | ask ord rest ih =>
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,answer,⟨v,es,finalTable⟩,sub,eq⟩ := run
      cases eq
      intro entry member
      rcases List.mem_cons.mp member with first | later
      · subst entry
        exact ord
      · exact ih d sub entry later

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

/-- A completed sampled prefix can be replaced by its continuation in the
    joint stopped execution when neither stopping condition occurs in it. -/
theorem joint_bind_done (release : Disclosure) (p : Query α)
    (f : α → Query β) (s mid : Table) (past tr1 : Trace) (x : α)
    (run : p.sample s = some (x,tr1,mid))
    (hPrefix : jointStopped release p s past =
      .done x (tr1.reverse ++ past)) :
    jointStopped release (p >>= f) s past =
      jointStopped release (f x) mid (tr1.reverse ++ past) := by
  induction p generalizing s mid past tr1 x with
  | done value =>
      cases run
      rfl
  | ask role a next ih =>
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,answer,⟨v,es,finalTable⟩,sub,eq⟩ := run
      cases eq
      have noHit : hidden release past s role a = false := by
        by_cases hit : hidden release past s role a = true
        · simp [jointStopped,hit] at hPrefix
        · exact Bool.eq_false_iff.mpr hit
      have noReuse : prequeryReuse past role a = false := by
        by_cases hit : prequeryReuse past role a = true
        · simp [jointStopped,noHit,hit] at hPrefix
        · exact Bool.eq_false_iff.mpr hit
      have tailPrefix : jointStopped release (next d) u (⟨role,a,d⟩::past) =
          .done v (es.reverse ++ ⟨role,a,d⟩::past) := by
        simpa only [jointStopped,noHit,noReuse,Bool.false_eq_true,ite_false,
          answer,List.reverse_cons,List.append_assoc,List.singleton_append]
          using hPrefix
      have tail := ih d u finalTable (⟨role,a,d⟩::past) es v sub tailPrefix
      change jointStopped release
        (Query.ask role a (fun d => next d >>= f)) s past = _
      simp only [jointStopped,noHit,noReuse,Bool.false_eq_true,ite_false,
        answer]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append]
        using tail

theorem jointPublicQueries_bind_done (release : Disclosure) (p : Query α)
    (f : α → Query β) (s mid : Table) (past tr1 : Trace) (x : α)
    (run : p.sample s = some (x,tr1,mid))
    (hPrefix : jointStopped release p s past =
      .done x (tr1.reverse ++ past)) :
    jointPublicQueries release (p >>= f) s past =
      (tr1.filter fun entry => ordinary entry.phase).map Entry.input ++
      jointPublicQueries release (f x) mid (tr1.reverse ++ past) := by
  induction p generalizing s mid past tr1 x with
  | done value =>
      cases run
      rfl
  | ask role a next ih =>
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,answer,⟨v,es,finalTable⟩,sub,eq⟩ := run
      cases eq
      have noHit : hidden release past s role a = false := by
        by_cases hit : hidden release past s role a = true
        · simp [jointStopped,hit] at hPrefix
        · exact Bool.eq_false_iff.mpr hit
      have noReuse : prequeryReuse past role a = false := by
        by_cases hit : prequeryReuse past role a = true
        · simp [jointStopped,noHit,hit] at hPrefix
        · exact Bool.eq_false_iff.mpr hit
      have tailPrefix : jointStopped release (next d) u (⟨role,a,d⟩::past) =
          .done v (es.reverse ++ ⟨role,a,d⟩::past) := by
        simpa only [jointStopped,noHit,noReuse,Bool.false_eq_true,ite_false,
          answer,List.reverse_cons,List.append_assoc,List.singleton_append]
          using hPrefix
      have tail := ih d u finalTable (⟨role,a,d⟩::past) es v sub tailPrefix
      change jointPublicQueries release
        (Query.ask role a (fun d => next d >>= f)) s past = _
      simp only [jointPublicQueries,noHit,noReuse,Bool.false_eq_true,
        ite_false,answer,List.filter_cons,
        List.reverse_cons,List.append_assoc,List.singleton_append]
      cases ordinary role <;> simp [tail]

theorem joint_sample_stop_or_done (release : Disclosure)
    {p : Query α} {s last : Table} {x : α} {tr : Trace}
    (run : p.sample s = some (x,tr,last)) (past : Trace) :
    (jointStopped release p s past).isStop = true ∨
      jointStopped release p s past =
        .done x (tr.reverse ++ past) := by
  induction p generalizing s last x tr past with
  | done value =>
      cases run
      exact Or.inr rfl
  | ask role a next ih =>
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,answer,⟨v,es,finalTable⟩,sub,eq⟩ := run
      cases eq
      by_cases hh : hidden release past s role a = true
      · exact Or.inl (by simp [jointStopped,JointOutcome.isStop,hh])
      by_cases reuse : prequeryReuse past role a = true
      · exact Or.inl (by simp [jointStopped,JointOutcome.isStop,hh,reuse])
      rcases ih d sub (⟨role,a,d⟩::past) with stop | done
      · exact Or.inl (by simpa [jointStopped,hh,reuse,answer]
          using stop)
      · exact Or.inr (by
          simp only [jointStopped,hh,reuse,Bool.false_eq_true,ite_false,
            answer]
          simpa only [List.reverse_cons,List.append_assoc,List.singleton_append]
            using done)

/-- If a successful bind stops, but its continuation is known to finish,
    the stop occurred inside the prefix. -/
theorem joint_bind_stop_in_prefix (release : Disclosure)
    (p : Query α) (f : α → Query β) (s mid : Table)
    (past tr1 : Trace) (x : α)
    (run : p.sample s = some (x,tr1,mid))
    (suffixDone : (jointStopped release (f x) mid
      (tr1.reverse ++ past)).isStop = false)
    (fullStop : (jointStopped release (p >>= f) s past).isStop = true) :
    (jointStopped release p s past).isStop = true := by
  rcases joint_sample_stop_or_done release run past with stop | done
  · exact stop
  · rw [joint_bind_done release p f s mid past tr1 x run done] at fullStop
    rw [suffixDone] at fullStop
    cases fullStop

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

/-- An all-ordinary sampled suffix whose inputs are already released cannot
    trigger either joint stop. Its public-query list is its sampled input list. -/
theorem joint_done_of_released_ordinary_trace
    (release : Disclosure) {p : Query α} {s last : Table}
    {x : α} {tr : Trace} (run : p.sample s = some (x,tr,last))
    (past : Trace)
    (released : ∀ a ∈ tr.map Entry.input, ∀ later : Trace,
      past.length ≤ later.length → release later a = true)
    (ordinaryTrace : ∀ entry ∈ tr, ordinary entry.phase = true) :
    jointStopped release p s past = .done x (tr.reverse ++ past) ∧
    jointPublicQueries release p s past = tr.map Entry.input := by
  induction p generalizing s last x tr past with
  | done _ =>
      cases run
      exact ⟨rfl,rfl⟩
  | ask role a next ih =>
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,answer,⟨v,es,finalTable⟩,sub,eq⟩ := run
      cases eq
      have ord : ordinary role = true := ordinaryTrace ⟨role,a,d⟩ (by simp)
      have rel : release past a = true :=
        released a (by simp) past (Nat.le_refl _)
      have noHit : hidden release past s role a = false := by
        simp [hidden,visible,rel]
      have noReuse : prequeryReuse past role a = false := by
        simp [prequeryReuse,ord]
      have tailRel : ∀ z ∈ es.map Entry.input, ∀ later : Trace,
          (⟨role,a,d⟩::past).length ≤ later.length → release later z = true := by
        intro z hz later hlater
        exact released z (by simp [hz]) later (by
          simp only [List.length_cons] at hlater
          omega)
      have tailOrd : ∀ entry ∈ es, ordinary entry.phase = true := by
        intro entry member
        exact ordinaryTrace entry (by simp [member])
      obtain ⟨tailDone,tailQueries⟩ := ih d sub
        (⟨role,a,d⟩::past) tailRel tailOrd
      constructor
      · simp only [jointStopped,noHit,Bool.false_eq_true,ite_false,
          noReuse,answer]
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append]
          using tailDone
      · simp only [jointPublicQueries,noHit,Bool.false_eq_true,ite_false,
          noReuse,answer,ord,ite_true,List.map_cons]
        exact congrArg (List.cons a) tailQueries

/-- A later ordinary pass over inputs already queried publicly cannot cause
    either joint stop, regardless of the release schedule. -/
theorem joint_done_of_seen_ordinary_trace
    (release : Disclosure) {p : Query α} {s last : Table}
    {x : α} {tr : Trace} (run : p.sample s = some (x,tr,last))
    (past : Trace)
    (seen : ∀ a ∈ tr.map Entry.input,
      a ∈ (past.filter fun entry => ordinary entry.phase).map Entry.input)
    (ordinaryTrace : ∀ entry ∈ tr, ordinary entry.phase = true) :
    jointStopped release p s past = .done x (tr.reverse ++ past) := by
  induction p generalizing s last x tr past with
  | done _ =>
      cases run
      rfl
  | ask role a next ih =>
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,answer,⟨v,es,finalTable⟩,sub,eq⟩ := run
      cases eq
      have ord : ordinary role = true := ordinaryTrace ⟨role,a,d⟩ (by simp)
      have aSeen := seen a (by simp)
      obtain ⟨entry,filtered,inputEq⟩ := List.mem_map.mp aSeen
      obtain ⟨inPast,entryOrd⟩ := List.mem_filter.mp filtered
      have pastAny : past.any (fun entry => ordinary entry.phase && entry.input == a) = true :=
        List.any_eq_true.mpr ⟨entry,inPast,by simp [entryOrd,inputEq]⟩
      have noHit : hidden release past s role a = false := by
        simp [hidden,visible,pastAny]
      have noReuse : prequeryReuse past role a = false := by
        simp [prequeryReuse,ord]
      have tailSeen : ∀ z ∈ es.map Entry.input,
          z ∈ ((⟨role,a,d⟩::past).filter fun entry =>
            ordinary entry.phase).map Entry.input := by
        intro z hz
        have old := seen z (by simp [hz])
        simpa [List.filter_cons,ord] using List.mem_cons_of_mem a old
      have tailOrd : ∀ entry ∈ es, ordinary entry.phase = true := by
        intro entry member
        exact ordinaryTrace entry (by simp [member])
      have tail := ih d sub (⟨role,a,d⟩::past) tailSeen tailOrd
      simp only [jointStopped,noHit,noReuse,Bool.false_eq_true,ite_false,
        answer]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append]
        using tail

theorem issued_replay_joint_done
    (pk : StatefulPublicKey) (events : Schedule) (xs : List Triple)
    (s : Table) (past : Trace) {tr : Trace} {last : Table}
    (run : (inspectAll pk xs).sample s = some ((),tr,last))
    (ord : OrdOnly (inspectAll pk xs))
    (issued : ∀ z ∈ xs, ∃ event ∈ events,
      event.1 ≤ past.length ∧ signed event = some z) :
    letI : HashSemantics := world last
    jointStopped (released pk events) (inspectAll pk xs) s past =
      .done () (tr.reverse ++ past) ∧
    jointPublicQueries (released pk events) (inspectAll pk xs) s past =
      tr.map Entry.input := by
  letI : HashSemantics := world last
  have audited := sampled_audit run
  have traceEq : inputs evalHash (inspectAll pk xs) = tr.map Entry.input :=
    congrArg (List.map Entry.input ∘ Prod.snd) audited
  apply joint_done_of_released_ordinary_trace (released pk events) run past
  · intro a member later hlater
    have memberInput : a ∈ inputs evalHash (inspectAll pk xs) := by
      rw [traceEq]
      exact member
    apply issued_replay_input_released pk events later xs
      (fun z hz => by
        obtain ⟨event,memEvent,clock,signedZ⟩ := issued z hz
        exact ⟨event,memEvent,by omega,signedZ⟩)
      memberInput
  · exact OrdOnly.sample_ordinary ord run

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
