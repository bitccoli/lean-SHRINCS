import Proofs.PrimitiveReduction
import Proofs.AuditedGame

namespace Shrincs.Security.Replay
open Shared

def inputs (H : Bytes → Digest) (p : Query α) := (p.audit H).2.map Entry.input

theorem audit_bind (H : Bytes → Digest) (p : Query α) (f : α → Query β) :
    ((p >>= f).audit H).2 = (p.audit H).2 ++ ((f (p.read H)).audit H).2 := by
  induction p with
  | done => rfl
  | ask r bs next ih => exact congrArg (List.cons ⟨r,bs,H bs⟩) (ih _)

@[simp] theorem inputs_bind (H : Bytes → Digest) (p : Query α) (f : α → Query β) :
    inputs H (p >>= f) = inputs H p ++ inputs H (f (p.read H)) := by simp [inputs,audit_bind]

@[simp] theorem inputs_map (H : Bytes → Digest) (p : Query α) (f : α → β) :
    inputs H (f <$> p) = inputs H p := by
  change inputs H (p >>= fun v => pure (f v)) = _
  rw [inputs_bind]; exact List.append_nil _

def walk (seed : Node) (k : WotsKey) (c j : Nat) (x : Node) : Nat → Query Node
  | 0 => pure x
  | n+1 => do
    let d ← query .verification (stepInput seed k c j x)
    walk seed k c (j+1) (truncate16 d) n

def tips (seed : Node) (k : WotsKey) (c : Nat) : List Nat → List Node → Query (List Node)
  | d::ds,x::xs => do
    let t ← walk seed k c d x (WotsC.remaining d)
    return t :: (← tips seed k (c+1) ds xs)
  | _,_ => pure []

def makeBlock (seed : Node) : Call → Query Block
  | .raw r => pure ⟨r.address.val,r.payload⟩
  | .chains k w xs => do return ⟨k.address, (← tips seed k 0 (k.digits w) xs)⟩

def gate (seed : Node) (c : Call) : Query Node := do
  let b ← makeBlock seed c
  return truncate16 (← query .verification (b.bytes seed))

mutual
  def tree (seed : Node) : Tree Node → Query Node
    | .input x => pure x
    | .gate op xs => do gate seed (op.call (← forest seed xs))
  def forest (seed : Node) : Forest Node → Query (List Node)
    | .nil => pure []
    | .cons x xs => do return (← tree seed x) :: (← forest seed xs)
end

def inspect (pk : StatefulPublicKey) (x : Triple) : Query Unit := do
  match decodeSignature x.signature with
  | none => return ()
  | some (.stateful s) =>
    let .ok f := boundMessage x.context pk.slRoot x.message | return ()
    let pre := s.randomizer.val ++ pk.seed.val
    let inner ← query .verification (pre ++ pk.sfRoot.val ++ s.position.bytes ++ f)
    let outer ← query .verification (pre ++ inner.val ++ s.position.bytes)
    let w := truncate16 (← query .verification (grindInput pk.seed s.position outer s.counter))
    let some ds := wotsDigits w | return ()
    if s.chains.length == ds.length then
      let _ ← tree pk.seed (sfPath s.position (chainTree (.sf s.position) (.input w) s.chains) s.path)
    return ()
  | some (.stateless s) =>
    let .ok f := boundMessage x.context pk.sfRoot x.message | return ()
    let inner ← query .verification (ForestCoverage.inner pk s.r f)
    let d ← query .verification (s.r.val ++ pk.seed.val ++ inner.val ++ [0,0,0,0])
    let _ ← tree pk.seed (slTree (Stateless.selectDigest d) s.fors.val s.ht.val)
    return ()

def inspectAll (pk : StatefulPublicKey) : List Triple → Query Unit
  | [] => pure ()
  | x::xs => do inspect pk x; inspectAll pk xs

variable [HashSemantics]

@[simp] private theorem query_inputs (r bs) : inputs evalHash (query r bs) = [bs] := rfl
@[simp] private theorem pure_inputs (a : α) : inputs evalHash (pure a : Query α) = [] := rfl

private theorem walk_read (seed k c j x n) : (walk seed k c j x n).read evalHash =
    WotsC.walk (k.step seed c) j x n := by
  induction n generalizing j x with
  | zero => rfl
  | succ n ih => simp only [walk,shrincs_audit,WotsC.walk,ih,step_hash]

private theorem walk_inputs (seed k c j x n) : inputs evalHash (walk seed k c j x n) = walkInputs seed k c j x n := by
  induction n generalizing j x with
  | zero => rfl
  | succ n ih => simp only [walk,inputs_bind,query_inputs,shrincs_audit,ih,walkInputs,step_hash]; rfl

private theorem tips_read (seed k c ds xs) : (tips seed k c ds xs).read evalHash =
    WotsC.endpoints (k.step seed) c ds xs := by
  induction ds generalizing c xs with
  | nil => rfl
  | cons d ds ih => cases xs <;> simp only [tips,WotsC.endpoints,shrincs_audit,walk_read,ih]

private theorem tips_inputs (seed k c ds xs) : inputs evalHash (tips seed k c ds xs) = chainInputs seed k c ds xs := by
  induction ds generalizing c xs with
  | nil => rfl
  | cons d ds ih => cases xs <;> simp [tips,chainInputs,walk_inputs,ih]

private theorem gate_read (seed c) : (gate seed c).read evalHash = c.output seed := by
  cases c <;> simp only [gate,makeBlock,shrincs_audit,tips_read] <;> rfl

private theorem gate_inputs (seed c) : c.rawInputs seed ⊆ inputs evalHash (gate seed c) := by
  cases c <;> simp [gate,makeBlock,Call.rawInputs,Call.block,shrincs_audit,tips_inputs,tips_read,List.subset_def]
  exact fun _ h => Or.inl h

mutual
  theorem tree_read (seed) : ∀ t, (tree seed t).read evalHash = (t.eval seed).value
    | .input _ => rfl
    | .gate op xs => by simp only [tree,shrincs_audit,forest_read,gate_read,Tree.eval]
  theorem forest_read (seed) : ∀ ts, (forest seed ts).read evalHash = (ts.eval seed).1
    | .nil => rfl
    | .cons t ts => by simp only [forest,shrincs_audit,tree_read,forest_read,Forest.eval]
end

mutual
  theorem tree_capture (seed) : ∀ t, ∀ c ∈ (t.eval seed).calls, c.rawInputs seed ⊆ inputs evalHash (tree seed t)
    | .input _,_,hc => by cases hc
    | .gate op xs,c,hc => by
      simp only [tree,inputs_bind,forest_read]
      rcases List.mem_cons.mp hc with rfl | mem
      · exact List.Subset.trans (gate_inputs ..) (List.subset_append_right ..)
      · exact List.Subset.trans (forest_capture seed xs c mem) (List.subset_append_left ..)
  theorem forest_capture (seed) : ∀ ts, ∀ c ∈ (ts.eval seed).2, c.rawInputs seed ⊆ inputs evalHash (forest seed ts)
    | .nil,_,hc => by cases hc
    | .cons t ts,c,hc => by
      simp only [forest,inputs_bind,pure_inputs,List.append_nil]
      rcases List.mem_append.mp hc with mem | mem
      · exact List.Subset.trans (tree_capture seed t c mem) (List.subset_append_left ..)
      · exact List.Subset.trans (forest_capture seed ts c mem) (List.subset_append_right ..)
end

theorem inspect_capture {pk x o} (op : opening pk x = some o) :
    descriptorInputs pk x o ⊆ inputs evalHash (inspect pk x) ∧
    ∀ c ∈ (o.tree.eval pk.seed).calls, c.rawInputs pk.seed ⊆ inputs evalHash (inspect pk x) := by
  cases dec : decodeSignature x.signature with
  | none => simp [opening,dec] at op
  | some sig =>
    cases sig with
    | stateful s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at op
      obtain ⟨f,hf,ds,hd,_,guardEq,eq⟩ := op
      cases eq
      have fr : boundMessage x.context pk.slRoot x.message = .ok f := by
        cases h : boundMessage x.context pk.slRoot x.message <;> simp_all [Except.toOption]
      have sizes : (s.chains.length == ds.length) = true := by
        by_cases h : s.chains.length == ds.length <;> simp_all [guard]
      simp only [inspect,dec,fr,inputs_bind,shrincs_audit,query_inputs]
      simp only [messageHash,grindHash,Shared.id_bind,Shared.id_map] at hd
      simp only [hd,sizes,ite_true,inputs_bind,pure_inputs,List.append_nil,List.cons_append,List.nil_append]
      constructor
      · simp [descriptorInputs,fr,Binding.digestInputs,List.subset_def]
      · intro c hc v hv
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (tree_capture _ _ c hc hv)))
    | stateless s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at op
      obtain ⟨f,hf,eq⟩ := op
      cases eq
      have fr : boundMessage x.context pk.sfRoot x.message = .ok f := by
        cases h : boundMessage x.context pk.sfRoot x.message <;> simp_all [Except.toOption]
      simp only [inspect,dec,fr,inputs_bind,shrincs_audit,query_inputs,pure_inputs,List.append_nil,List.cons_append,List.nil_append]
      constructor
      · simp [descriptorInputs,fr,ForestCoverage.outer,List.subset_def]
      · intro c hc v hv; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (tree_capture _ _ c hc hv))

private theorem gate_size (seed c) :
    (inputs evalHash (gate seed c)).length = (c.rawInputs seed).length := by
  cases c <;> simp [gate,makeBlock,shrincs_audit,Call.rawInputs,tips_inputs,List.length_append,Nat.add_comm]

mutual
  theorem tree_size (seed) : ∀ t, (inputs evalHash (tree seed t)).length =
      ((t.eval seed).calls.flatMap (Call.rawInputs seed)).length
    | .input _ => rfl
    | .gate op xs => by
      simp only [tree,inputs_bind,List.length_append,forest_read,gate_size,forest_size,Tree.eval,
        List.flatMap_cons,List.length_append,Nat.add_comm]
  theorem forest_size (seed) : ∀ ts, (inputs evalHash (forest seed ts)).length =
      ((ts.eval seed).2.flatMap (Call.rawInputs seed)).length
    | .nil => rfl
    | .cons t ts => by
      simp only [forest,inputs_bind,pure_inputs,List.append_nil,List.length_append,tree_size,forest_size,
        Forest.eval,List.flatMap_append,List.length_append]
end

private theorem opening_size {pk x o} (op : opening pk x = some o) :
    (inputs evalHash (tree pk.seed o.tree)).length ≤ 134656 := by
  rw [tree_size]
  have g := opening_gates op
  have lim : (o.tree.eval pk.seed).calls.length ≤ 256 := by split at g <;> omega
  let cs := (o.tree.eval pk.seed).calls
  have flat (xs : List Call) (h : ∀ c ∈ xs, (c.rawInputs pk.seed).length ≤ 526) :
      (xs.flatMap (Call.rawInputs pk.seed)).length ≤ xs.length*526 := by
    induction xs with
    | nil => simp
    | cons c xs ih =>
      have := h c List.mem_cons_self
      have := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega
  exact Nat.le_trans (flat cs (fun c hc => raw_width (opening_sources op c hc) _)) (Nat.mul_le_mul_right 526 lim)

theorem inspect_size (pk x) : (inputs evalHash (inspect pk x)).length ≤ 134659 := by
  cases dec : decodeSignature x.signature with
  | none => simp [inspect,dec]
  | some sig =>
    cases sig with
    | stateful s =>
      cases fr : boundMessage x.context pk.slRoot x.message with
      | error => simp [inspect,dec,fr]
      | ok f =>
        let w := grindHash evalHash pk.seed s.position (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f) s.counter
        cases dig : wotsDigits w with
        | none =>
          simp only [inspect,dec,fr,inputs_bind,query_inputs,shrincs_audit]
          simp only [w,messageHash,grindHash,Shared.id_bind,Shared.id_map] at dig
          simp only [dig,pure_inputs,List.length_append,List.length_cons,List.length_nil]; decide
        | some ds =>
          by_cases len : s.chains.length == ds.length
          · let o : Opening := ⟨.sf s.position s.randomizer s.counter,
                sfPath s.position (chainTree (.sf s.position) (.input w) s.chains) s.path,.inl w⟩
            have op : opening pk x = some o := by
              dsimp only [w] at dig
              simp only [opening,dec,fr,Except.toOption,Option.bind_eq_bind,Option.bind_some,dig,len,guard,ite_true,pure,o,w]
            have sz := opening_size op
            simp only [inspect,dec,fr,inputs_bind,query_inputs,shrincs_audit]
            simp only [w,messageHash,grindHash,Shared.id_bind,Shared.id_map] at dig
            simp only [dig,len,ite_true,inputs_bind,pure_inputs,List.append_nil,List.length_append,List.length_cons,List.length_nil]
            simpa only [o,w,messageHash,grindHash,Shared.id_bind,Shared.id_map] using (show 1+(1+(1+(inputs evalHash (tree pk.seed o.tree)).length)) ≤ 134659 by omega)
          · simp only [inspect,dec,fr,inputs_bind,query_inputs,shrincs_audit]
            simp only [w,messageHash,grindHash,Shared.id_bind,Shared.id_map] at dig
            simp only [dig,len,Bool.false_eq_true,ite_false,pure_inputs,List.length_append,List.length_cons,List.length_nil]; decide
    | stateless s =>
      cases fr : boundMessage x.context pk.sfRoot x.message with
      | error => simp [inspect,dec,fr]
      | ok f =>
        let sel := Stateless.select pk s.r f
        let o : Opening := ⟨.sl s.r,slTree sel s.fors.val s.ht.val,.inr (sel.indices.map (forsAddress sel.bottom 0))⟩
        have op : opening pk x = some o := by simp [opening,dec,fr,Except.toOption,o,sel]
        have sz := opening_size op
        simp only [inspect,dec,fr,inputs_bind,query_inputs,shrincs_audit,pure_inputs,List.append_nil,List.length_append,List.length_cons,List.length_nil]
        exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_trans sz (Nat.le_succ _)) 1) 1

theorem all_size (pk xs) : (inputs evalHash (inspectAll pk xs)).length ≤ xs.length*134659 := by
  induction xs with
  | nil => simp [inspectAll]
  | cons x xs ih =>
    simp only [inspectAll,inputs_bind,List.length_append,List.length_cons,Nat.succ_mul]
    have := inspect_size pk x; omega

theorem inspect_mem (pk) {x xs} (mem : x ∈ xs) : inputs evalHash (inspect pk x) ⊆ inputs evalHash (inspectAll pk xs) := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rw [inspectAll,inputs_bind]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact List.subset_append_left ..
    · exact List.Subset.trans (ih mem) (List.subset_append_right ..)

theorem public_capture {pk t x o} (op : opening pk x = some o) :
    publicInputs pk t x o ⊆ inputs evalHash (inspectAll pk (x::t.issued)) := by
  have cand := List.Subset.trans (inspect_capture op).1 (inspect_mem pk List.mem_cons_self (xs := x::t.issued))
  have prior {r} (hr : r ∈ records pk t) : opening pk r.triple = some r.opening ∧
      inputs evalHash (inspect pk r.triple) ⊆ inputs evalHash (inspectAll pk (x::t.issued)) := by
    obtain ⟨u,hu,h⟩ := List.mem_filterMap.mp hr
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨(Option.filter_eq_some_iff.mp ho).1,inspect_mem pk (List.mem_cons_of_mem _ hu)⟩
  intro a ha
  rcases List.mem_append.mp ha with head | gates
  · rcases List.mem_append.mp head with here | old
    · exact cand here
    · obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp old
      exact (prior hr).2 ((inspect_capture (prior hr).1).1 ha)
  · obtain ⟨c,hc,ha⟩ := List.mem_flatMap.mp gates
    rcases List.mem_append.mp hc with here | old
    · exact inspect_mem pk List.mem_cons_self ((inspect_capture op).2 _ here ha)
    · obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp old
      exact (prior hr).2 ((inspect_capture (prior hr).1).2 _ mem ha)

end Shrincs.Security.Replay
