import Proofs.HiddenMass

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

/-- A completed prefix of a bind can be replaced by its continuation in the
    stopped experiment, provided the prefix itself does not stop early. -/
theorem stopped_bind_done (release : Disclosure) (p : Query α)
    (f : α → Query β) (s mid : Table) (past tr1 : Trace) (x : α)
    (run : p.sample s = some (x,tr1,mid))
    (hPrefix : stopped true release p s past =
      .done x (tr1.reverse ++ past)) :
    stopped true release (p >>= f) s past =
      stopped true release (f x) mid (tr1.reverse ++ past) := by
  simp only [agreement] at hPrefix ⊢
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
        · simp [stopped,hit] at hPrefix
        · exact Bool.eq_false_iff.mpr hit
      have tailPrefix : stopped false release (next d) u (⟨role,a,d⟩::past) =
          .done v (es.reverse ++ ⟨role,a,d⟩::past) := by
        simpa only [stopped,noHit,Bool.false_and,Bool.false_eq_true,ite_false,answer,
          List.reverse_cons,List.append_assoc,List.singleton_append] using hPrefix
      have tail := ih d u finalTable (⟨role,a,d⟩::past) es v sub tailPrefix
      change stopped false release
        (Query.ask role a (fun d => next d >>= f)) s past = _
      simp only [stopped,noHit,Bool.false_and,Bool.false_eq_true,ite_false,answer]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using tail

/-- A sampled query whose inputs were already released at its starting clock
    completes without a first-hidden-query stop. The release hypothesis is
    phrased for every later trace length so it can cover a whole replay. -/
theorem stopped_done_of_released_trace
    (release : Disclosure) {p : Query α} {s last : Table}
    {x : α} {tr : Trace} (run : p.sample s = some (x,tr,last))
    (past : Trace)
    (released : ∀ a ∈ tr.map Entry.input, ∀ later : Trace,
      past.length ≤ later.length → release later a = true) :
    stopped true release p s past = .done x (tr.reverse ++ past) := by
  induction p generalizing s last x tr past with
  | done _ =>
      cases run
      rfl
  | ask role a next ih =>
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,answer,⟨v,es,finalTable⟩,sub,eq⟩ := run
      cases eq
      have rel : release past a = true :=
        released a (by simp) past (Nat.le_refl _)
      have noHit : hidden release past s role a = false := by
        simp [hidden,visible,rel]
      have tailRel : ∀ z ∈ es.map Entry.input, ∀ later : Trace,
          (⟨role,a,d⟩::past).length ≤ later.length → release later z = true := by
        intro z hz later hlater
        exact released z (by simp [hz]) later (by
          simp only [List.length_cons] at hlater
          omega)
      have tail := ih d sub (⟨role,a,d⟩::past) tailRel
      have same :
          (if ordinary role then prunedAnswer release past s a else s.answer a) =
            s.answer a := by
        cases ordinary role <;> simp [prunedAnswer,visible,rel]
      simp only [stopped,noHit,Bool.false_eq_true,ite_false,Bool.true_and]
      rw [same,answer]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using tail

/-- A signed schedule entry with a completed response clock releases every
    raw verifier input of that issued signature. -/
theorem issued_replay_input_released [HashSemantics]
    (pk : StatefulPublicKey) (events : Schedule) (past : Trace)
    (xs : List Triple)
    (issued : ∀ z ∈ xs, ∃ event ∈ events,
      event.1 ≤ past.length ∧ signed event = some z)
    {a : Bytes} (member : a ∈ inputs evalHash (inspectAll pk xs)) :
    released pk events past a = true := by
  induction xs with
  | nil =>
      have empty : inputs evalHash (inspectAll pk []) = [] := rfl
      rw [empty] at member
      cases member
  | cons z zs ih =>
      simp only [inspectAll,inputs_bind] at member
      rcases List.mem_append.mp member with first | rest
      · obtain ⟨event,memEvent,clock,signedZ⟩ := issued z List.mem_cons_self
        apply (released_iff pk events past a).2
        exact ⟨event,memEvent,clock,z,signedZ,Or.inl first⟩
      · apply ih (fun v hv => issued v (List.mem_cons_of_mem z hv)) rest

/-- Once all issued responses precede the replay clock, the entire issued
    verifier replay finishes without a hidden hit for any sampled table. -/
theorem issued_replay_stopped_done
    (pk : StatefulPublicKey) (events : Schedule) (xs : List Triple)
    (s : Table) (past : Trace) {tr : Trace} {last : Table}
    (run : (inspectAll pk xs).sample s = some ((),tr,last))
    (issued : ∀ z ∈ xs, ∃ event ∈ events,
      event.1 ≤ past.length ∧ signed event = some z) :
    letI : HashSemantics := world last
    stopped true (released pk events) (inspectAll pk xs) s past =
      .done () (tr.reverse ++ past) := by
  letI : HashSemantics := world last
  have audited := sampled_audit run
  have traceEq : inputs evalHash (inspectAll pk xs) = tr.map Entry.input := by
    exact congrArg (List.map Entry.input ∘ Prod.snd) audited
  apply stopped_done_of_released_trace (released pk events) run past
  intro a member later hlater
  have memberInput : a ∈ inputs evalHash (inspectAll pk xs) := by
    rw [traceEq]
    exact member
  apply issued_replay_input_released pk events later xs
    (fun z hz => by
      obtain ⟨event,memEvent,clock,signedZ⟩ := issued z hz
      exact ⟨event,memEvent,by omega,signedZ⟩)
    memberInput

end Shrincs.Security.ROM.FirstHidden
