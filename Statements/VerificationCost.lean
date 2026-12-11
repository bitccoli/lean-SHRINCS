import Proofs.StatefulCost
import Proofs.StatelessCost

namespace Shrincs.Cost

variable [HashSemantics]
attribute [local irreducible] evalHash

/-- Classification of every execution, including rejected encodings and root mismatches. -/
inductive Outcome (mode : SeedMode) (framed : Nat) : Bool → Bool → Nat → Prop where
  | malformed (sl) : Outcome mode framed sl false 0
  | grind : Outcome mode framed false false (sfMsg framed + (1+mode.extra))
  | fxmss (depth : Nat) (lo : 1 ≤ depth) (hi : depth ≤ 255) (result) :
      Outcome mode framed false result (sfFull mode framed depth)
  | slh (steps : Nat) (lo : 225 ≤ steps) (hi : steps ≤ 2550) (result) :
      Outcome mode framed true result (slWork mode framed steps)

omit [HashSemantics] in
private theorem frame_length {ctx root msg framed} (h : boundMessage ctx root msg = .ok framed) :
    framed.length = 18+ctx.length+msg.length := by
  unfold boundMessage at h
  split at h <;> try contradiction
  split at h <;> cases h
  simp [root.property]; omega

private theorem sf_wire (mode msg sig ctx key) :
    let run := statefulWire mode msg sig ctx key 0
    run.1 = verifyStateful msg sig ctx key ∧ Outcome mode (18+ctx.length+msg.length) false run.1 run.2 := by
  simp only [statefulWire, verifyStateful, verifyStatefulWith]
  by_cases h : ctx.length > 255
  · simp only [h, ↓reduceIte]; exact ⟨rfl, .malformed _⟩
  simp only [h, ↓reduceIte]
  cases pk : StatefulPublicKey.parse key with
  | none => exact ⟨rfl, .malformed _⟩
  | some k =>
    dsimp only
    cases ps : parseStateful sig with
    | none => exact ⟨rfl, .malformed _⟩
    | some s =>
      dsimp only
      cases fr : boundMessage ctx k.slRoot msg with
      | error e => exact ⟨rfl, .malformed _⟩
      | ok framed =>
        have wf : s.WellFormed := by cases sig with
          | nil => cases ps
          | cons _ _ => exact (stateful_bytes_parsed ps).1
        change (stateful mode k s framed 0).1 = sfResult k s framed ∧
          Outcome mode _ false (stateful mode k s framed 0).1 (stateful mode k s framed 0).2
        rw [stateful_run _ _ _ _ _ wf.2.2.1]
        simp only [Nat.zero_add, true_and]
        rw [← frame_length fr]
        split
        · exact .fxmss _ (by rw [wf.2.2.2]; exact wf.1)
            (by rw [wf.2.2.2]; exact Nat.sub_le ..) _
        · rename_i bad
          have none : sfDigits k s framed = none := by simpa using bad
          unfold sfDigits WotsC.digitsAt at none
          have reject : sfResult k s framed = false := by
            simp [sfResult, WotsC.recover, bind, pure, none, Id.run]
          rw [reject]
          exact .grind

theorem verify_cost (mode msg sig ctx key) :
    let run := verify mode msg sig ctx key
    run.1 = Shrincs.verify msg sig ctx key ∧
      Outcome mode (18+ctx.length+msg.length) (sig.head? == some 255) run.1 run.2 := by
  unfold verify Shrincs.verify
  split
  · rename_i body
    change (statelessWire mode msg body ctx key 0).1 = _ ∧ Outcome _ _ true _ _
    unfold statelessWire
    cases pk : StatefulPublicKey.parse key with
    | none => exact ⟨rfl, .malformed _⟩
    | some k =>
      dsimp only
      cases fr : boundMessage ctx k.sfRoot msg with
      | error e => exact ⟨rfl, .malformed _⟩
      | ok framed =>
        dsimp only
        cases ps : parseStatelessBody body with
        | none => simp only [ps, Id.run]; exact ⟨rfl, .malformed _⟩
        | some s =>
          obtain ⟨lo,hi,work⟩ := stateless_run mode k s framed 0
          simp only [ps, work, Id.run, Nat.zero_add, pure, true_and]
          rw [← frame_length fr]
          exact .slh _ lo hi _
  · rename_i noTag
    have tag : (sig.head? == some 255) = false := by
      cases sig with
      | nil => rfl
      | cons x xs =>
        have h : x ≠ 255 := by intro eq; subst x; exact noTag xs rfl
        simpa using h
    rw [tag]
    split
    · contradiction
    · exact sf_wire mode msg sig ctx key

theorem erase_cost (mode msg sig ctx key) :
    (verify mode msg sig ctx key).1 = Shrincs.verify msg sig ctx key :=
  (verify_cost ..).1

/-- Full verification has the published bounds. Rejections also include zero-work
    parsing failures and a five-compression stateful grind rejection. -/
theorem bip_ranges {msg sig ctx key : Bytes} (m : msg.length = 32) (c : ctx.length = 0) :
    let run := verify .cached msg sig ctx key
    let sl := sig.head? == some 255
    (run.2 ≤ if sl then 2792 else 509) ∧
    (run.1 = true → (if sl then 467 else 255) ≤ run.2) := by
  have h := (verify_cost .cached msg sig ctx key).2
  rw [m,c] at h
  generalize ht : (sig.head? == some 255) = tag at *
  generalize hv : (verify .cached msg sig ctx key) = run at *
  cases run with | mk ok count =>
    change Outcome _ _ tag ok count at h
    cases h <;> simp [sfFull, slWork, sfMsg, slMsg, blocks, SeedMode.extra] <;> omega

theorem cold_ranges {msg sig ctx key : Bytes} (m : msg.length = 32) (c : ctx.length = 0) :
    let run := verify .cold msg sig ctx key
    let sl := sig.head? == some 255
    (run.2 ≤ if sl then 5533 else 1006) ∧
    (run.1 = true → (if sl then 883 else 498) ≤ run.2) := by
  have h := (verify_cost .cold msg sig ctx key).2
  rw [m,c] at h
  generalize ht : (sig.head? == some 255) = tag at *
  generalize hv : (verify .cold msg sig ctx key) = run at *
  cases run with | mk ok count =>
    change Outcome _ _ tag ok count at h
    cases h <;> simp [sfFull, slWork, sfMsg, slMsg, blocks, SeedMode.extra] <;> omega

end Shrincs.Cost
