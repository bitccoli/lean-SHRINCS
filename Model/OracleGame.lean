import Scheme.Oracle
import Model.SufCma

namespace Shrincs.Security.Shared

inductive Phase where | keygen | signing | direct | verification
  deriving DecidableEq, Repr

/-- A callback receives only the response or the public signing result. It has no
    handle to the sampled table, key-generation trace or signing trace. -/
inductive Query (α : Type) where
  | done (x : α)
  | ask (phase : Phase) (input : Bytes) (next : Digest → Query α)

def Query.bind (p : Query α) (f : α → Query β) : Query β :=
  match p with
  | .done x => f x
  | .ask role bs next => .ask role bs fun d => (next d).bind f

instance : Monad Query where
  pure := .done
  bind := Query.bind

instance : LawfulMonad Query := LawfulMonad.mk' Query
  (by
    intro α p
    induction p with
    | done => rfl
    | ask role bs next ih =>
      change Query.ask role bs (fun d => id <$> next d) = _
      exact congrArg (Query.ask role bs) (funext ih))
  (by intros; rfl)
  (by
    intro α β γ p f g
    induction p with
    | done => rfl
    | ask role bs next ih =>
      exact congrArg (Query.ask role bs) (funext ih))

def query (role : Phase) : Hash Query := fun bs => .ask role bs .done

structure Entry where
  phase : Phase
  input : Bytes
  output : Digest

abbrev Trace := List Entry

def charge (role : Phase) (trace : Trace) : Nat :=
  ((trace.filter fun e => decide (e.phase = role)).map fun e => Cost.blocks e.input.length).sum

def Query.audit (hash : Bytes → Digest) : Query α → α × Trace
  | .done x => (x,[])
  | .ask role bs next =>
    let d := hash bs
    let (x,rest) := (next d).audit hash
    (x,⟨role,bs,d⟩ :: rest)

private def Query.auditRev (hash : Bytes → Digest) : Query α → Trace → α × Trace
  | .done x,past => (x,past.reverse)
  | .ask role bs next,past =>
    let d := hash bs
    (next d).auditRev hash (⟨role,bs,d⟩::past)

private theorem audit_rev (hash : Bytes → Digest) (p : Query α) (past : Trace) :
    p.auditRev hash past = ((p.audit hash).1,past.reverse ++ (p.audit hash).2) := by
  induction p generalizing past with
  | done v => simp [Query.audit,Query.auditRev]
  | ask role bs next ih => simp [Query.audit,Query.auditRev,ih,List.append_assoc]

private def Query.auditTail (hash : Bytes → Digest) (p : Query α) := p.auditRev hash []

@[csimp] private theorem audit_tail : @Query.audit = @Query.auditTail := by
  funext α hash p
  simp [Query.auditTail,audit_rev]

theorem audit_consistent (hash : Bytes → Digest) (p : Query α) :
    ∀ e ∈ (p.audit hash).2, e.output = hash e.input := by
  induction p with
  | done _ => simp [Query.audit]
  | ask role bs next ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact ih _ _ he

def interact (k : StatefulSecretKey) (b : Budget) : Nat → Transcript → Program →
    Query (Option (Transcript × Triple × Bool))
  | 0, _, _ => pure none
  | _+1, t, .finish x => do
    let ok ← Oracle.verify (query .verification) x.message x.signature x.context k.publicKey.bytes
    return some (t,x,ok)
  | n+1, t, .hash bs next => do
    let used := t.direct + Cost.blocks bs.length
    if used > b.hash then return none
    let d ← query .direct bs
    interact k b n {t with direct := used} (next d)
  | n+1, t, .sign req next => do
    let res := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)
    let sf := t.stateful + res.2.isSome.toNat
    let sl := t.stateless + res.2.isNone.toNat
    if sf > b.stateful || sl > b.stateless then return none
    let answer ← Oracle.sign (query .signing) req.message req.context k (res.2.map (·.counter)) req.randomness
    let issued := match answer with
      | .error _ => t.issued
      | .ok sig => ⟨req.context,req.message,sig⟩ :: t.issued
    interact k b n {t with wallet := res.1, issued, stateful := sf, stateless := sl} (next answer)

def experiment (layout : Layout) (budget : Budget) (adv : Adversary coins)
    (entropy : Fin (2^384)) (coin : Fin coins) := do
  let node := fun n => (⟨beBytes 16 n,beBytes_length ..⟩ : Node)
  let k ← Oracle.generateKey (query .keygen) (node (entropy.val/2^256)) (node (entropy.val/2^128))
    (node entropy.val) layout
  interact k budget (budget.stateful+budget.stateless+budget.hash+1) {} (adv coin k.publicKey.bytes)

def verdict (b : Budget) (out : Option (Transcript × Triple × Bool)) (trace : Trace) : Bool :=
  match out with
  | none => false
  | some (t,x,ok) => ok && t.fresh x && t.stateful ≤ b.stateful && t.stateless ≤ b.stateless &&
      charge .direct trace + charge .verification trace ≤ b.hash

theorem winning_budget {b out trace} (win : verdict b out trace = true) :
    charge .direct trace + charge .verification trace ≤ b.hash := by
  cases out <;> simp_all [verdict]

/-- Lazy sampling consumes one independent digest for each distinct input. Cache
    hits keep the first response, even across roles. Every call is still charged. -/
structure Table where
  answers : List (Bytes × Digest) := []
  fresh : List Digest

def Table.answer (s : Table) (input : Bytes) : Option (Digest × Table) :=
  match s.answers.lookup input with
  | some d => some (d,s)
  | none => match s.fresh with
    | [] => none
    | d::ds => some (d,⟨(input,d)::s.answers,ds⟩)

def Query.sample : Query α → Table → Option (α × Trace × Table)
  | .done x, t => some (x,[],t)
  | .ask role bs next, t => do
    let (d,t') ← t.answer bs
    let (x,es,last) ← (next d).sample t'
    return (x,⟨role,bs,d⟩::es,last)

theorem answer_cached {t : Table} {input d} (h : t.answers.lookup input = some d) :
    t.answer input = some (d,t) := by simp [Table.answer,h]

end Shrincs.Security.Shared
