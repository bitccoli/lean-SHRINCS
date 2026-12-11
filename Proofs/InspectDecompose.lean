import Proofs.PublicReplay

namespace Shrincs.Security.Replay
open Shared

variable [HashSemantics]

@[simp] private theorem pure_inputs_exact (x : α) :
    inputs evalHash (pure x : Query α) = [] := rfl

@[simp] private theorem query_inputs_exact (role : Phase) (a : Bytes) :
    inputs evalHash (query role a) = [a] := rfl

private theorem tips_read_exact (seed : Node) (k : WotsKey) (c : Nat)
    (ds : List Nat) (vs : List Node) :
    (tips seed k c ds vs).read evalHash =
      WotsC.endpoints (k.step seed) c ds vs := by
  induction ds generalizing c vs with
  | nil => rfl
  | cons d ds ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
          simp only [tips, shrincs_audit, ih, WotsC.endpoints]
          induction WotsC.remaining d generalizing d v with
          | zero => rfl
          | succ n walkIH =>
              simp only [walk, shrincs_audit, WotsC.walk, walkIH, step_hash]

/-- A verifier gate queries exactly the WOTS suffix and compression inputs
    recorded by `Call.rawInputs`, regardless of their list order. -/
theorem gate_inputs_exact (seed : Node) (c : Call) (a : Bytes) :
    a ∈ inputs evalHash (gate seed c) ↔ a ∈ c.rawInputs seed := by
  cases c with
  | raw b =>
      simp [gate, makeBlock, Call.rawInputs, Call.block]
  | chains k w vs =>
      simp only [gate, inputs_bind, makeBlock, inputs_bind, tips_inputs,
        shrincs_audit, tips_read_exact, Call.rawInputs, Call.block]
      simp [List.mem_append, List.mem_cons, or_comm]

mutual
  /-- Every public tree query belongs to an evaluated call, and conversely. -/
  theorem tree_inputs_exact (seed : Node) : ∀ (t : Tree Node) (a : Bytes),
      a ∈ inputs evalHash (tree seed t) ↔
        ∃ c ∈ (t.eval seed).calls, a ∈ c.rawInputs seed
    | .input _, _ => by simp [tree, Tree.eval]
    | .gate op xs, a => by
        simp only [tree, inputs_bind, forest_read, Tree.eval,
          List.mem_append, List.mem_cons]
        rw [forest_inputs_exact seed xs a,
          gate_inputs_exact seed (op.call (Forest.eval seed xs).1) a]
        simp [or_comm]

  theorem forest_inputs_exact (seed : Node) : ∀ (ts : Forest Node) (a : Bytes),
      a ∈ inputs evalHash (forest seed ts) ↔
        ∃ c ∈ (ts.eval seed).2, a ∈ c.rawInputs seed
    | .nil, _ => by simp [forest, Forest.eval]
    | .cons t ts, a => by
        simp only [forest, inputs_bind, Forest.eval, List.mem_append]
        rw [tree_inputs_exact seed t a, forest_inputs_exact seed ts a]
        simp [exists_or, or_and_right]
end

/-- The converse of `inspect_capture`: every public replay query comes from
    the opening descriptor or from one of its evaluated tree calls. -/
theorem inspect_input_source {pk : StatefulPublicKey} {x : Triple} {o : Opening}
    (op : opening pk x = some o) {a : Bytes}
    (ha : a ∈ inputs evalHash (inspect pk x)) :
    a ∈ descriptorInputs pk x o ∨
      ∃ c ∈ (o.tree.eval pk.seed).calls, a ∈ c.rawInputs pk.seed := by
  cases dec : decodeSignature x.signature with
  | none => simp [opening, dec] at op
  | some sig =>
      cases sig with
      | stateful s =>
          simp only [opening, dec, Option.bind_eq_bind,
            Option.bind_some, Option.bind_eq_some_iff] at op
          obtain ⟨f,hf,ds,hd,_,guardEq,eq⟩ := op
          cases eq
          have fr : boundMessage x.context pk.slRoot x.message = .ok f := by
            cases h : boundMessage x.context pk.slRoot x.message <;>
              simp_all [Except.toOption]
          have sizes : (s.chains.length == ds.length) = true := by
            by_cases h : s.chains.length == ds.length <;>
              simp_all [guard]
          simp only [inspect, dec, fr, inputs_bind, shrincs_audit,
            query_inputs_exact] at ha
          simp only [messageHash, grindHash, Shared.id_bind, Shared.id_map] at hd
          simp only [hd, sizes, ite_true, inputs_bind,
            pure_inputs_exact, List.append_nil, List.cons_append,
            List.nil_append] at ha
          rcases List.mem_cons.mp ha with first | rest
          · left; subst a; simp [descriptorInputs, fr, Binding.digestInputs]
          rcases List.mem_cons.mp rest with second | rest
          · left; subst a; simp [descriptorInputs, fr, Binding.digestInputs]
          rcases List.mem_cons.mp rest with third | treeMem
          · left; subst a; simp [descriptorInputs, fr, Binding.digestInputs]
          · right
            exact (tree_inputs_exact pk.seed _ a).mp treeMem
      | stateless s =>
          simp only [opening, dec, Option.bind_eq_bind,
            Option.bind_some, Option.bind_eq_some_iff] at op
          obtain ⟨f,hf,eq⟩ := op
          cases eq
          have fr : boundMessage x.context pk.sfRoot x.message = .ok f := by
            cases h : boundMessage x.context pk.sfRoot x.message <;>
              simp_all [Except.toOption]
          simp only [inspect, dec, fr, inputs_bind, shrincs_audit,
            query_inputs_exact, pure_inputs_exact,
            List.append_nil, List.cons_append, List.nil_append] at ha
          rcases List.mem_cons.mp ha with first | rest
          · left; subst a; simp [descriptorInputs, fr, ForestCoverage.inner]
          rcases List.mem_cons.mp rest with second | treeMem
          · left; subst a; simp [descriptorInputs, fr, ForestCoverage.outer]
          · right
            exact (tree_inputs_exact pk.seed _ a).mp treeMem

end Shrincs.Security.Replay
