import Proofs.ResidualReleased
import Proofs.CostPrimitives

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

variable [HashSemantics]
set_option exponentiation.threshold 512

omit [HashSemantics] in
private theorem nodes_bytes_length (xs : List Node) :
    (xs.flatMap Subtype.val).length = 16 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        ih, x.property, Nat.mul_succ]
      omega

omit [HashSemantics] in
/-- Addressed verifier blocks have lengths 86 + 16n, so cannot be a
    116-byte rejected grinding input. -/
theorem block_bytes_length (seed : Node) (b : Block) :
    (b.bytes seed).length = 86 + 16 * b.payload.length := by
  simp only [Block.bytes, List.length_append, Cost.padded_length,
    b.address.property, nodes_bytes_length]

omit [HashSemantics] in
theorem step_input_length (seed : Node) (k : WotsKey)
    (c j : Nat) (v : Node) :
    (stepInput seed k c j v).length = 102 := by
  cases k <;> simp only [stepInput, Binding.chainInput, List.length_append,
    Cost.padded_length, Cost.address_length, Cost.sl_address_length,
    v.property] <;> omega

omit [HashSemantics] in
theorem grind_input_length (seed : Node) (p : Position)
    (d : Digest) (counter : UInt16) :
    (grindInput seed p d counter).length = 116 := by
  simp only [grindInput, List.length_append, List.length_take,
    Cost.padded_length, Cost.address_length, d.property,
    List.length_replicate, List.length_cons, List.length_nil]
  omega

/-- Either eligible operand form has a length incompatible with H_grind. -/
theorem eligible_not_grind_length {pk : StatefulPublicKey}
    {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible pk t o a y) : a.length ≠ 116 := by
  rcases eligible with ⟨c,_,eq,_⟩ |
    ⟨k,w,vs,z,ws,_,_,_,_,i,j,v,_,_,eq⟩
  · rw [← eq, block_bytes_length]
    omega
  · rw [eq, step_input_length]
    omega

omit [HashSemantics] in
private theorem padded_prefix16 (seed : Node) (tail : Bytes) :
    ((paddedSeed seed ++ tail).drop 16).take 16 =
      List.replicate 16 0 := by
  have drop : (paddedSeed seed ++ tail).drop 16 =
      List.replicate 48 0 ++ tail := by
    unfold paddedSeed
    rw [List.append_assoc, List.drop_append]
    simp [seed.property]
  rw [drop, List.take_append]
  simp

omit [HashSemantics] in
private theorem seed_prefix16 (randomizer seed : Node) (tail : Bytes) :
    ((randomizer.val ++ seed.val ++ tail).drop 16).take 16 =
      seed.val := by
  have drop : (randomizer.val ++ seed.val ++ tail).drop 16 =
      seed.val ++ tail := by
    rw [List.append_assoc, List.drop_left' randomizer.property]
  rw [drop, List.take_append]
  simp only [seed.property, Nat.sub_self, List.take_zero, List.append_nil]
  show seed.val.take 16 = seed.val
  exact List.take_of_length_le (Nat.le_of_eq seed.property)

theorem eligible_padded_prefix16 {pk : StatefulPublicKey}
    {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible pk t o a y) :
    (a.drop 16).take 16 = List.replicate 16 0 := by
  rcases eligible with ⟨c,_,eq,_⟩ |
    ⟨k,w,vs,z,ws,_,_,_,_,i,j,v,_,_,eq⟩
  · rw [← eq]
    simpa only [Block.bytes, List.append_assoc] using
      padded_prefix16 pk.seed
        ((c.block pk.seed).address.val ++
          (c.block pk.seed).payload.flatMap Subtype.val)
  · rw [eq]
    cases k <;>
      simpa only [stepInput, Binding.chainInput, List.append_assoc] using
        padded_prefix16 pk.seed _

theorem eligible_length_ge_86 {pk : StatefulPublicKey}
    {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible pk t o a y) : 86 ≤ a.length := by
  rcases eligible with ⟨c,_,eq,_⟩ |
    ⟨k,w,vs,z,ws,_,_,_,_,i,j,v,_,_,eq⟩
  · rw [← eq, block_bytes_length]
    omega
  · rw [eq, step_input_length]
    omega

theorem eligible_ne_seed_inner {pk : StatefulPublicKey}
    {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible pk t o a y)
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    (r : Node) (tail : Bytes) :
    a ≠ r.val ++ pk.seed.val ++ tail := by
  intro eq
  have padded := eligible_padded_prefix16 eligible
  rw [eq, seed_prefix16] at padded
  exact nonzero padded

theorem eligible_ne_short {pk : StatefulPublicKey}
    {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible pk t o a y)
    {v : Bytes} (short : v.length < 86) : a ≠ v := by
  intro eq
  rw [eq] at eligible
  have long := eligible_length_ge_86 eligible
  omega

omit [HashSemantics] in
private theorem stateful_outer_length (r seed : Node) (inner : Digest)
    (p : Position) :
    (r.val ++ seed.val ++ inner.val ++ p.bytes).length = 73 := by
  simp only [List.length_append, r.property, seed.property,
    inner.property, Cost.position_length]

omit [HashSemantics] in
private theorem stateless_outer_length (r seed : Node) (inner : Digest) :
    (r.val ++ seed.val ++ inner.val ++ [0,0,0,0]).length = 68 := by
  simp only [List.length_append, r.property, seed.property,
    inner.property, List.length_cons, List.length_nil]

/-- With a nonzero public seed, no eligible gate or predecessor input can be
    one of an issued signature's message descriptor queries. -/
theorem eligible_not_descriptor {pk : StatefulPublicKey}
    {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible pk t o a y)
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    (z : Triple) (oz : Opening) :
    a ∉ descriptorInputs pk z oz := by
  intro member
  rcases oz with ⟨header,tree,challenge⟩
  cases header with
  | sf p r counter =>
      cases frame : boundMessage z.context pk.slRoot z.message with
      | error err => simp [descriptorInputs,frame] at member
      | ok f =>
          simp [descriptorInputs,frame,Binding.digestInputs] at member
          rcases member with inner | outer | grind
          · exact (eligible_ne_seed_inner eligible nonzero r
              (pk.sfRoot.val ++ p.bytes ++ f))
                (by simpa only [List.append_assoc] using inner)
          · have small : (r.val ++ pk.seed.val ++
                (evalHash (r.val ++ pk.seed.val ++ pk.sfRoot.val ++
                  p.bytes ++ f)).val ++ p.bytes).length < 86 := by
              rw [stateful_outer_length]
              omega
            exact (eligible_ne_short eligible small)
              (by simpa only [List.append_assoc] using outer)
          · have len : a.length = 116 := by
              rw [grind]
              exact grind_input_length ..
            exact (eligible_not_grind_length eligible)
              len
  | sl r =>
      cases frame : boundMessage z.context pk.sfRoot z.message with
      | error err => simp [descriptorInputs,frame] at member
      | ok f =>
          simp [descriptorInputs,frame] at member
          rcases member with inner | outer
          · exact (eligible_ne_seed_inner eligible nonzero r
              (pk.slRoot.val ++ f))
                (by simpa only [ForestCoverage.inner,List.append_assoc] using inner)
          · have small : (ForestCoverage.outer pk r f).length < 86 := by
              unfold ForestCoverage.outer
              rw [stateless_outer_length]
              omega
            exact (eligible_ne_short eligible small) outer

theorem publicGrind_length {pk : StatefulPublicKey} {z : Triple}
    {a : Bytes} (published : publicGrind pk z a = true) :
    a.length = 116 := by
  unfold publicGrind at published
  cases decoded : decodeSignature z.signature with
  | none => simp [decoded] at published
  | some sig =>
      cases sig with
      | stateless s => simp [decoded] at published
      | stateful s =>
          cases framed : boundMessage z.context pk.slRoot z.message with
          | error err => simp [decoded,framed] at published
          | ok f =>
              simp only [decoded,framed,Id.run] at published
              change (List.range s.counter.toNat).any (fun j =>
                a == grindInput pk.seed s.position
                  (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
                  j.toUInt16) = true at published
              obtain ⟨j,_,equal⟩ := List.any_eq_true.mp published
              rw [beq_iff_eq.mp equal]
              exact grind_input_length ..

/-- Rejected grinding inputs cannot release either kind of eligible operand,
    with no public-seed exception. -/
theorem eligible_not_publicGrind {pk : StatefulPublicKey}
    {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible pk t o a y) (z : Triple) :
    publicGrind pk z a = false := by
  by_cases h : publicGrind pk z a = true
  · exact False.elim ((eligible_not_grind_length eligible) (publicGrind_length h))
  · exact Bool.eq_false_iff.mpr h

omit [HashSemantics] in
/-- The rejected-grind alternative is impossible for every released eligible
    operand, including candidate WOTS predecessor inputs. -/
theorem released_operand_issued_replay_cases
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (residual : letI : HashSemantics := world last
      ReleasedOperand pk t x tr last
        (released pk (bitcoinSchedule l b A e r))) :
    letI : HashSemantics := world last
    ∃ o a y, opening pk x = some o ∧
      y ∈ exposedTargets pk t ∧ Eligible pk t o a y ∧
      ∃ z ∈ t.issued, ∃ oz, checked pk z = some oz ∧
        (a ∈ descriptorInputs pk z oz ∨
          ∃ c ∈ book pk t, a ∈ c.rawInputs pk.seed) := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,opened,target,eligible,z,issued,origin⟩ :=
    released_operand_issued_cases run residual
  refine ⟨o,a,y,opened,target,eligible,z,issued,?_⟩
  rcases origin with grind | replay
  · have impossible := eligible_not_publicGrind eligible z
    rw [impossible] at grind
    cases grind
  · exact replay

omit [HashSemantics] in
/-- Once the public seed is nonzero, a released eligible operand can only
    coincide with a raw input of an already logged verifier-tree call. -/
theorem released_operand_book_input
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (residual : letI : HashSemantics := world last
      ReleasedOperand pk t x tr last
        (released pk (bitcoinSchedule l b A e r)))
    (nonzero : pk.seed.val ≠ List.replicate 16 0) :
    letI : HashSemantics := world last
    ∃ o a y, opening pk x = some o ∧
      y ∈ exposedTargets pk t ∧ Eligible pk t o a y ∧
      ∃ c ∈ book pk t, a ∈ c.rawInputs pk.seed := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,opened,target,eligible,z,issued,oz,checkedZ,source⟩ :=
    released_operand_issued_replay_cases run residual
  rcases source with descriptor | ⟨c,logged,raw⟩
  · exact False.elim ((eligible_not_descriptor eligible nonzero z oz)
      descriptor)
  · exact ⟨o,a,y,opened,target,eligible,c,logged,raw⟩

/-- For the `Eligible` fresh-gate alternative, overlap with a logged raw
    input cannot be the logged gate input itself. It must be a WOTS suffix
    step inside a logged chain call. -/
theorem eligible_new_gate_book_suffix
    {pk : StatefulPublicKey} {t : Transcript} {o : Opening}
    {a : Bytes}
    (freshGate : ∃ c ∈ (o.tree.eval pk.seed).calls,
      (c.block pk.seed).bytes pk.seed = a ∧
      ∀ r ∈ book pk t, a ≠ (r.block pk.seed).bytes pk.seed)
    {logged : Call} (member : logged ∈ book pk t)
    (raw : a ∈ logged.rawInputs pk.seed) :
    ∃ k w vs, logged = .chains k w vs ∧
      a ∈ chainInputs pk.seed k 0 (k.digits w) vs := by
  obtain ⟨_,_,_,newInput⟩ := freshGate
  cases logged with
  | raw block =>
      have equal : a = (Call.block pk.seed (.raw block)).bytes pk.seed := by
        simpa only [Call.rawInputs, List.mem_singleton] using raw
      exact False.elim ((newInput _ member) equal)
  | chains k w vs =>
      rcases List.mem_cons.mp raw with equal | suffix
      · exact False.elim ((newInput _ member) equal)
      · exact ⟨k,w,vs,rfl,suffix⟩

end Shrincs.Security.ROM.FirstHidden
