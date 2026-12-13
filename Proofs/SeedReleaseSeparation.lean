import Proofs.SeedInteractCoupling
import Proofs.DisclosureSchedule

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000

/-- A self-swap relation fixes each raw query in the executable audit. -/
theorem Query.SwapRel.self_fixed
    (swap : Bytes → Bytes) (p : Query α) (H : Bytes → Digest)
    (rel : Query.SwapRel swap Eq p p) :
    ∀ a ∈ inputs H p, swap a = a := by
  have aligned := rel.audit_inputs H H rfl
  change (p.audit H).2.map Entry.input =
    ((p.audit H).2.map Entry.input).map swap at aligned
  have all (xs : List Bytes) (eq : xs = xs.map swap) :
      ∀ a ∈ xs, swap a = a := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons,List.cons.injEq] at eq
        obtain ⟨head,tail⟩ := eq
        intro a member
        rcases List.mem_cons.mp member with rfl | prior
        · exact head.symm
        · exact ih tail a prior
  exact all _ aligned

/-- The publicly reconstructible earlier grinding inputs have the dedicated
    grind address and cannot be mistaken for a private seed-bearing input. -/
theorem publicGrind_not_seed_bearing [HashSemantics]
    (pk : StatefulPublicKey) (x : Triple) (a : Bytes)
    (bearing : IsSeedBearing a) :
    publicGrind pk x a = false := by
  by_cases hit : publicGrind pk x a = true
  · unfold publicGrind at hit
    cases decoded : decodeSignature x.signature with
    | none => simp [decoded] at hit
    | some sig =>
        cases sig with
        | stateless s => simp [decoded] at hit
        | stateful s =>
            cases frame : boundMessage x.context pk.slRoot x.message with
            | error e => simp [decoded,frame] at hit
            | ok f =>
                have hits : (List.range s.counter.toNat).any (fun j =>
                    a == grindInput pk.seed s.position
                      (messageHash evalHash s.randomizer pk.seed pk.sfRoot
                        s.position f) j.toUInt16) = true := by
                  simp only [decoded,frame,Id.run] at hit
                  change (List.range s.counter.toNat).any (fun j =>
                    a == grindInput pk.seed s.position
                      (messageHash evalHash s.randomizer pk.seed pk.sfRoot
                        s.position f) j.toUInt16) = true at hit
                  exact hit
                obtain ⟨j,_,eq⟩ := List.any_eq_true.mp hits
                have same : a = grindInput pk.seed s.position
                    (messageHash evalHash s.randomizer pk.seed pk.sfRoot
                      s.position f) j.toUInt16 := by
                  exact beq_iff_eq.mp eq
                exact False.elim (grind_not_seed_bearing pk.seed s.position
                  _ _ (same ▸ bearing))
  · exact Bool.eq_false_iff.mpr hit

/-- Once issued inspections are classified as non-seed-bearing, the entire
    release schedule is disjoint from every private-seed cache key. -/
theorem released_not_seed_bearing [HashSemantics]
    (pk : StatefulPublicKey) (events : Schedule)
    (inspectSafe : ∀ ev ∈ events, ∀ x,
      signed ev = some x →
      ∀ a ∈ inputs evalHash (inspect pk x), ¬ IsSeedBearing a)
    (a : Bytes) (bearing : IsSeedBearing a) (past : Trace) :
    released pk events past a = false := by
  by_cases hit : released pk events past a = true
  · obtain ⟨ev,member,_,x,issued,raw | grind⟩ :=
      (released_iff pk events past a).mp hit
    · exact False.elim (inspectSafe ev member x issued a raw bearing)
    · have absent := publicGrind_not_seed_bearing pk x a bearing
      rw [absent] at grind
      cases grind
  · exact Bool.eq_false_iff.mpr hit

end Shrincs.Security.ROM.FirstHidden
