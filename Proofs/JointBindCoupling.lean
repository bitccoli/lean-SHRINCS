import Proofs.GameJointCoupling

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

/-- A bind cannot add public queries after its first component has stopped
    at a hidden hit, a private prequery reuse, or tape exhaustion. -/
theorem jointPublicQueries_bind_not_done (release : Disclosure)
    (p : Query α) (f : α → Query β) (s : Table) (past : Trace)
    (notDone : ∀ value nextPast,
      jointStopped release p s past ≠ .done value nextPast) :
    jointPublicQueries release (p >>= f) s past =
      jointPublicQueries release p s past := by
  induction p generalizing s past with
  | done value =>
      exact False.elim (notDone value past rfl)
  | ask role a next ih =>
      change jointPublicQueries release
        (Query.ask role a (fun d => next d >>= f)) s past =
          jointPublicQueries release (Query.ask role a next) s past
      by_cases hit : hidden release past s role a = true
      · simp [jointPublicQueries,hit]
      by_cases reuse : prequeryReuse past role a = true
      · simp [jointPublicQueries,hit,reuse]
      cases answer : s.answer a with
      | none => simp [jointPublicQueries,hit,reuse,answer]
      | some row =>
          obtain ⟨d,u⟩ := row
          have tailNotDone : ∀ value nextPast,
              jointStopped release (next d) u (⟨role,a,d⟩::past) ≠
                .done value nextPast := by
            intro value nextPast done
            apply notDone value nextPast
            simp [jointStopped,hit,reuse,answer,done]
          have tail := ih d u (⟨role,a,d⟩::past) tailNotDone
          simp [jointPublicQueries,hit,reuse,answer,tail]

/-- A completed joint run records precisely its ordinary sampled queries. -/
theorem jointPublicQueries_done_eq_trace (release : Disclosure)
    (p : Query α) (s last : Table) (past tr : Trace) (value : α)
    (run : p.sample s = some (value,tr,last))
    (done : jointStopped release p s past =
      .done value (tr.reverse ++ past)) :
    jointPublicQueries release p s past =
      (tr.filter fun e => ordinary e.phase).map Entry.input := by
  induction p generalizing s last past tr value with
  | done result =>
      cases run
      rfl
  | ask role a next ih =>
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,answer,⟨v,es,finalTable⟩,sub,eq⟩ := run
      cases eq
      have noHit : hidden release past s role a = false := by
        by_cases hit : hidden release past s role a = true
        · simp [jointStopped,hit] at done
        · exact Bool.eq_false_iff.mpr hit
      have noReuse : prequeryReuse past role a = false := by
        by_cases hit : prequeryReuse past role a = true
        · simp [jointStopped,noHit,hit] at done
        · exact Bool.eq_false_iff.mpr hit
      have tailDone : jointStopped release (next d) u (⟨role,a,d⟩::past) =
          .done v (es.reverse ++ ⟨role,a,d⟩::past) := by
        simpa only [jointStopped,noHit,noReuse,Bool.false_eq_true,ite_false,
          answer,List.reverse_cons,List.append_assoc,List.singleton_append]
          using done
      have tail := ih d u finalTable (⟨role,a,d⟩::past) es v sub tailDone
      simp only [jointPublicQueries,noHit,noReuse,Bool.false_eq_true,
        ite_false,answer,List.filter_cons]
      cases ordinary role <;> simp [tail]

/-- The completed-prefix version of the bind equation in terms of the
    prefix's own public-query list. -/
theorem jointPublicQueries_bind_completed (release : Disclosure)
    (p : Query α) (f : α → Query β) (s mid : Table)
    (past tr : Trace) (value : α)
    (run : p.sample s = some (value,tr,mid))
    (done : jointStopped release p s past =
      .done value (tr.reverse ++ past)) :
    jointPublicQueries release (p >>= f) s past =
      jointPublicQueries release p s past ++
        jointPublicQueries release (f value) mid (tr.reverse ++ past) := by
  rw [jointPublicQueries_bind_done release p f s mid past tr value run done]
  rw [jointPublicQueries_done_eq_trace release p s mid past tr value run done]

/-- On an ordinary-only program, the joint stop's extra private-reuse check
    is always false, so its public-query list is the original stopped list. -/
theorem jointPublicQueries_eq_stopped_of_ordinary
    (release : Disclosure) {p : Query α} (ordinaryOnly : OrdOnly p)
    (s : Table) (past : Trace) :
    jointPublicQueries release p s past =
      stoppedPublicQueries release p s past := by
  induction ordinaryOnly generalizing s past with
  | done _ => rfl
  | @ask role a next ord rest ih =>
      have noReuse : prequeryReuse past role a = false := by
        simp [prequeryReuse,ord]
      by_cases hit : hidden release past s role a = true
      · simp [jointPublicQueries,stoppedPublicQueries,hit]
      cases answer : s.answer a with
      | none => simp [jointPublicQueries,stoppedPublicQueries,hit,noReuse,answer]
      | some row =>
          obtain ⟨d,u⟩ := row
          simp only [jointPublicQueries,stoppedPublicQueries,hit,
            noReuse,Bool.false_eq_true,ite_false,answer,ord,ite_true]
          exact congrArg (List.cons a) (ih d u (⟨role,a,d⟩::past))

/-- The existing stopped-execution coupling lifts unchanged to the joint
    hidden-hit/private-reuse stop for any ordinary-only program. -/
theorem joint_ordinary_prefix_comparable (forbidden : List Bytes)
    (releaseL releaseR : Disclosure) {p : Query α} (ordinaryOnly : OrdOnly p)
    {sL sR : Table} {pastL pastR : Trace}
    (away : TableAway forbidden sL sR)
    (samePastLen : pastL.length = pastR.length)
    (sameOrd : (pastL.filter (fun e => ordinary e.phase)).map Entry.input =
               (pastR.filter (fun e => ordinary e.phase)).map Entry.input)
    (forbCached : ∀ a ∈ forbidden,
      (sL.answers.lookup a).isSome = true ∨ (sR.answers.lookup a).isSome = true)
    (forbUnseen : ∀ a ∈ forbidden,
      a ∉ (pastL.filter (fun e => ordinary e.phase)).map Entry.input)
    (forbUnreleasedL : ∀ pL a, a ∈ forbidden → releaseL pL a = false)
    (forbUnreleasedR : ∀ pR a, a ∈ forbidden → releaseR pR a = false)
    (relAgree : ∀ pL pR a, pL.length = pR.length →
      a ∉ forbidden → releaseL pL a = releaseR pR a) :
    jointPublicQueries releaseL p sL pastL <+:
      jointPublicQueries releaseR p sR pastR ∨
    jointPublicQueries releaseR p sR pastR <+:
      jointPublicQueries releaseL p sL pastL := by
  rw [jointPublicQueries_eq_stopped_of_ordinary releaseL ordinaryOnly sL pastL,
    jointPublicQueries_eq_stopped_of_ordinary releaseR ordinaryOnly sR pastR]
  exact stopped_ordinary_prefix_comparable forbidden releaseL releaseR
    ordinaryOnly away samePastLen sameOrd forbCached forbUnseen
    forbUnreleasedL forbUnreleasedR relAgree

/-- A private-only program contributes no ordinary query, even if its first
    interruption is a private prequery reuse. -/
theorem jointPublicQueries_priv_nil (release : Disclosure)
    {p : Query α} (privateOnly : PrivOnly p) (s : Table) (past : Trace) :
    jointPublicQueries release p s past = [] := by
  induction privateOnly generalizing s past with
  | done _ => rfl
  | @ask role a next priv rest ih =>
      have noHit : hidden release past s role a = false := by
        simp [hidden,priv]
      by_cases reuse : prequeryReuse past role a = true
      · simp [jointPublicQueries,noHit,reuse]
      cases answer : s.answer a with
      | none => simp [jointPublicQueries,noHit,reuse,answer]
      | some row =>
          obtain ⟨d,u⟩ := row
          simp only [jointPublicQueries,noHit,reuse,Bool.false_eq_true,
            ite_false,answer,priv]
          exact ih d u (⟨role,a,d⟩::past)

/-- A completed private prefix can be skipped when counting the public
    queries of its continuation. -/
theorem jointPublicQueries_priv_bind_completed (release : Disclosure)
    {p : Query α} (privateOnly : PrivOnly p) (f : α → Query β)
    (s mid : Table) (past tr : Trace) (value : α)
    (run : p.sample s = some (value,tr,mid))
    (done : jointStopped release p s past =
      .done value (tr.reverse ++ past)) :
    jointPublicQueries release (p >>= f) s past =
      jointPublicQueries release (f value) mid (tr.reverse ++ past) := by
  rw [jointPublicQueries_bind_completed release p f s mid past tr value run done,
    jointPublicQueries_priv_nil release privateOnly s past,List.nil_append]

/-- If a private prefix stops or exhausts, its continuation contributes no
    public queries to the joint execution. -/
theorem jointPublicQueries_priv_bind_not_done (release : Disclosure)
    {p : Query α} (privateOnly : PrivOnly p) (f : α → Query β)
    (s : Table) (past : Trace)
    (notDone : ∀ value nextPast,
      jointStopped release p s past ≠ .done value nextPast) :
    jointPublicQueries release (p >>= f) s past = [] := by
  rw [jointPublicQueries_bind_not_done release p f s past notDone]
  exact jointPublicQueries_priv_nil release privateOnly s past

end Shrincs.Security.ROM.FirstHidden
