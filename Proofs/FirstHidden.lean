import Proofs.SampledReduction

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- The prefix is newest first. A disclosure rule may release an honest row
    once its input is publicly reconstructible. Public queries always release
    their own input, even if the signer uses the input at a later time. -/
abbrev Disclosure := Trace → Bytes → Bool

def ordinary : Phase → Bool
  | .direct | .verification => true
  | .keygen | .signing => false

def visible (release : Disclosure) (past : Trace) (a : Bytes) :=
  release past a || past.any (fun e => ordinary e.phase && e.input == a)

inductive Outcome (α : Type) where
  | done (value : α) (past : Trace)
  | exhausted (past : Trace)
  | hit (past : Trace) (role : Phase) (input : Bytes)

/-- The public side sees only released cache rows. A miss uses the same
    independent draw as the shared-table experiment. -/
def prunedAnswer (release : Disclosure) (past : Trace) (s : Table) (a : Bytes) :=
  if visible release past a then s.answer a
  else match s.fresh with
    | [] => none
    | d::ds => some (d,⟨(a,d)::s.answers,ds⟩)

def hidden (release : Disclosure) (past : Trace) (s : Table) (role : Phase) (a : Bytes) :=
  ordinary role && !visible release past a && (s.answers.lookup a).isSome

/-- Stop before answering the first ordinary query to a still-hidden row. -/
def stopped (prune : Bool) (release : Disclosure) : Query α → Table → Trace → Outcome α
  | .done x, _, past => .done x past
  | .ask role a next, s, past =>
    if hidden release past s role a then .hit past role a
    else
      let reply := if prune && ordinary role then prunedAnswer release past s a else s.answer a
      match reply with
      | none => .exhausted past
      | some (d,u) => stopped prune release (next d) u (⟨role,a,d⟩::past)

theorem agreement (release : Disclosure) (p : Query α) (s : Table) (past : Trace) :
    stopped true release p s past = stopped false release p s past := by
  induction p generalizing s past with
  | done => rfl
  | ask role a next ih =>
    simp only [stopped,Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_false]
    by_cases hit : hidden release past s role a = true
    · simp [hit]
    simp only [hit]
    have same : (if ordinary role then prunedAnswer release past s a else s.answer a) = s.answer a := by
      cases hr : ordinary role <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      cases hv : visible release past a
      · cases he : s.answers.lookup a with
        | none => simp only [prunedAnswer,hv,Bool.false_eq_true,ite_false,Table.answer,he] <;> cases s.fresh <;> rfl
        | some d => exact False.elim (hit (by simp [hidden,hr,hv,he]))
      · simp [prunedAnswer,hv]
    rw [same]
    cases rep : s.answer a with
    | none => rfl
    | some v => exact ih v.1 v.2 _

/-- A successful shared-table sample either finishes with the identical value
    and trace or encounters the named ordinary query immediately after the
    identical prefix, before either experiment answers it. -/
theorem sample_prefix {p : Query α} {s x tr last} (run : p.sample s = some (x,tr,last))
    (release : Disclosure) (past : Trace) :
    stopped true release p s past = .done x (tr.reverse ++ past) ∨
    ∃ before role a d after, tr = before ++ ⟨role,a,d⟩::after ∧
      stopped true release p s past = .hit (before.reverse ++ past) role a := by
  rw [agreement]
  induction p generalizing s x tr last past with
  | done => cases run; exact Or.inl rfl
  | ask role a next ih =>
    simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨⟨d,u⟩,ans,⟨v,es,finalTable⟩,sub,eq⟩ := run
    cases eq
    by_cases hit : hidden release past s role a = true
    · exact Or.inr ⟨[],role,a,d,es,rfl,by simp [stopped,hit]⟩
    simp only [stopped,hit,ite_false,Bool.false_and,Bool.false_eq_true,ans]
    rcases ih d sub (⟨role,a,d⟩::past) with ok | ⟨bs,r,b,y,tail,eq,stop⟩
    · exact Or.inl (by simpa using ok)
    · exact Or.inr ⟨⟨role,a,d⟩::bs,r,b,y,tail,congrArg (_ :: ·) eq,by simpa using stop⟩

/-- For every adaptive program and every finite tape ensemble, the discrepancy
    in an observable event is bounded by the number of first hits. The event
    receives the result and chronological trace of a completed execution. -/
theorem until_hidden_bound (p : Query α) (release : Disclosure) (event : α → Trace → Bool)
    (tapes : List (List Digest)) :
    tapes.countP (fun ds => (p.sample ⟨[],ds⟩).any fun res => event res.1 res.2.1) ≤
      tapes.countP (fun ds => match stopped true release p ⟨[],ds⟩ [] with
        | .done x past => event x past.reverse | _ => false) +
      tapes.countP (fun ds => match stopped true release p ⟨[],ds⟩ [] with
        | .hit .. => true | _ => false) := by
  induction tapes with
  | nil => simp
  | cons ds ts ih =>
    simp only [List.countP_cons]
    cases run : p.sample ⟨[],ds⟩ with
    | none => simp only [Option.any_none,Bool.false_eq_true,ite_false]; omega
    | some result =>
      obtain ⟨x,tr,last⟩ := result
      rcases sample_prefix run release [] with done | ⟨_,_,_,_,_,_,hit⟩
      · simp only [done,List.append_nil,List.reverse_reverse,Option.any_some,Bool.false_eq_true,ite_false]
        split <;> omega
      · simp only [hit,Option.any_some,Bool.false_eq_true,ite_false,ite_true]
        split <;> omega

theorem bitcoin_agreement (release : Disclosure) (l b) (A : Adversary n) (e r ds) :
    stopped true release (game l b A e r) ⟨[],ds⟩ [] =
    stopped false release (game l b A e r) ⟨[],ds⟩ [] := agreement ..

end Shrincs.Security.ROM.FirstHidden
