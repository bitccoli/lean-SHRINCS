import Model.MultiKey

namespace Shrincs.Security.MultiKey

inductive ClassicalProgram (users : Nat) where
  | finish (key : Fin users) (x : Triple)
  | hash (a : Bytes) (next : Digest → ClassicalProgram users)
  | sign (key : Fin users) (req : Request) (next : Except Error Bytes → ClassicalProgram users)

/-- SHA compression budget shared across keys. Every ledger carries the same
    cumulative direct cost so the existing final-verifier charging rule applies. -/
def classicalRun [HashSemantics] (keys : Fin users → StatefulSecretKey) (b : Fin users → Budget)
    (hashLimit : Nat) : Nat → Nat → (Fin users → Transcript) → ClassicalProgram users →
    Option (Fin users × Transcript × Triple)
  | 0,_,_,_ => none
  | _+1,_,ts,.finish i x => some (i,ts i,x)
  | n+1,spent,ts,.hash a next =>
    let used := spent + Cost.blocks a.length
    if used ≤ hashLimit then classicalRun keys b hashLimit n used (fun j => {ts j with direct := used})
      (next (evalHash a)) else none
  | n+1,spent,ts,.sign i req next => do
    let (u,ans) ← signStep (keys i) (b i) (ts i) req
    classicalRun keys b hashLimit n spent (fun j => if j = i then u else ts j) (next ans)

def atKey (i : Fin users) : Program → ClassicalProgram users
  | .finish x => .finish i x
  | .hash a next => .hash a (fun d => atKey i (next d))
  | .sign req next => .sign i req (fun ans => atKey i (next ans))

private theorem direct_kept [HashSemantics] {k b t req u ans}
    (h : signStep k b t req = some (u,ans)) : u.direct = t.direct := by
  simp only [signStep] at h
  split at h <;> (try dsimp only at h) <;> split at h <;> cases h <;> rfl

/-- Concentrating all calls on one key recovers the complete original wire
    game, including errors, cached calls, exhaustion and the signing ledger. -/
theorem classical_refines [HashSemantics] (keys : Fin users → _) (b) (i : Fin users)
    (fuel) (ts : Fin users → Transcript) (p : Program) :
    classicalRun keys b (b i).hash fuel (ts i).direct ts (atKey i p) =
      (run (keys i) (b i) fuel (ts i) p).map (fun (t,x) => (i,t,x)) := by
  induction fuel generalizing ts p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | finish => rfl
    | hash a next =>
      simp only [atKey,classicalRun,run]
      split <;> first | exact ih (fun j => {ts j with direct := (ts i).direct + Cost.blocks a.length}) _ | rfl
    | sign req next =>
      rw [sign_refines]
      simp only [atKey,classicalRun]
      cases h : signStep (keys i) (b i) (ts i) req with
      | none => rfl
      | some res =>
        obtain ⟨u,ans⟩ := res
        simp only [bind,Option.bind]
        have step := ih (fun j => if j = i then u else ts j) (next ans)
        simpa only [ite_true,direct_kept h] using step

/-- The winning key is chosen by the adversary after all public responses.
    Key entropy is indexed independently, with a common hash interpretation. -/
def classicalWinner [HashSemantics] (layouts : Fin users → Layout) (b : Fin users → Budget)
    (limit fuel : Nat) (A : (Fin users → Bytes) → ClassicalProgram users) (tapes : Fin users → Fin (2^384)) := do
  let keys := fun i => keyFromTape (layouts i) (tapes i)
  let (i,t,x) ← classicalRun keys b limit fuel 0 (fun _ => {}) (A (fun j => (keys j).publicKey.bytes))
  if wins {b i with hash := limit} (keys i).publicKey t x then some i else none

/-- On a joint sample, total wins equal the sum over all target keys. -/
theorem classical_targets (worlds : List α) (win : α → Option (Fin users)) :
    worlds.countP (fun w => (win w).isSome) =
      ((List.finRange users).map (fun i => worlds.countP (fun w => win w == some i))).sum := by
  have subset (xs : List (Fin users)) (unique : xs.Nodup) :
      worlds.countP (fun w => (win w).any xs.contains) =
      (xs.map (fun i => worlds.countP (fun w => win w == some i))).sum := by
    induction xs with
    | nil =>
      have empty (w) : (win w).any ([] : List (Fin users)).contains = false := by cases win w <;> rfl
      simp [empty]
    | cons i xs ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
      simp only [List.map_cons,List.sum_cons,← ih tail]
      clear ih
      induction worlds with
      | nil => rfl
      | cons w ws step =>
        cases h : win w with
        | none => simp [h,step]
        | some j =>
          by_cases eq : j = i
          · subst j; simp [h,fresh] at *; omega
          · by_cases mem : j ∈ xs <;> simp [h,eq,mem] <;> omega
  have allKeys (w) : (win w).isSome = (win w).any (List.finRange users).contains := by
    cases win w <;> simp [List.mem_finRange]
  simpa only [allKeys] using subset (List.finRange users) (List.nodup_finRange ..)

end Shrincs.Security.MultiKey
