import Proofs.SeedStatefulSwap
import Proofs.SeedSignInvariant

namespace Shrincs.Security.ROM.FirstHidden
open Shared

set_option maxHeartbeats 1000000

/-- Outcome of running two private programs whose raw inputs differ only by
    a private-seed swap. The interrupted case includes prequery reuse; an
    exhausted shared tape exhausts both runs. -/
def SeedPrivateCoupled
    (skL skR prfL prfR : Node)
    (releaseL releaseR : Disclosure)
    (_forbidden : List Bytes) (_pairs : List (Bytes × Bytes))
    (pL pR : Query α) (sL sR : Table) (pastL pastR : Trace) : Prop :=
  (∃ (value : α) (trL trR : Trace) (nextL nextR : Table)
      (forbidden' : List Bytes) (pairs' : List (Bytes × Bytes)),
    pL.sample sL = some (value,trL,nextL) ∧
    pR.sample sR = some (value,trR,nextR) ∧
    jointStopped releaseL pL sL pastL =
      .done value (trL.reverse ++ pastL) ∧
    jointStopped releaseR pR sR pastR =
      .done value (trR.reverse ++ pastR) ∧
    SeedSignInv skL skR prfL prfR forbidden' pairs'
      nextL nextR (trL.reverse ++ pastL) (trR.reverse ++ pastR)) ∨
  (jointStopped releaseL pL sL pastL).isStop = true ∨
  (jointStopped releaseR pR sR pastR).isStop = true ∨
  (∃ endL endR,
    jointStopped releaseL pL sL pastL = .exhausted endL ∧
    jointStopped releaseR pR sR pastR = .exhausted endR)

/-- Run a private syntactic swap pair against the actual paired tables.
    Every completed query uses the same digest; the only early divergence is
    caught by the joint stop before a private call reuses a public prequery. -/
theorem SeedSignInv.private_program
    {skL skR prfL prfR : Node}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {pL pR : Query α} {sL sR : Table} {pastL pastR : Trace}
    (inv : SeedSignInv skL skR prfL prfR forbidden pairs
      sL sR pastL pastR)
    (forward : Query.SwapRel (swapSecret skR prfR) Eq pL pR)
    (backward : Query.SwapRel (swapSecret skL prfL) Eq pR pL)
    (privateOnly : PrivOnly pL)
    (releaseL releaseR : Disclosure) :
    SeedPrivateCoupled skL skR prfL prfR releaseL releaseR
      forbidden pairs pL pR sL sR pastL pastR := by
  induction forward generalizing forbidden pairs sL sR pastL pastR with
  | done left right same =>
      cases backward
      subst right
      left
      exact ⟨left,[],[],sL,sR,forbidden,pairs,rfl,rfl,rfl,rfl,inv⟩
  | @ask role aL aR name nextL nextR next ih =>
      cases backward with
      | ask _ _ _ reverse _ _ backNext =>
          cases privateOnly with
          | ask priv rest =>
              have noHitL : hidden releaseL pastL sL role aL = false := by
                simp [hidden,priv]
              have noHitR : hidden releaseR pastR sR role aR = false := by
                simp [hidden,priv]
              by_cases reuseL : prequeryReuse pastL role aL = true
              · exact Or.inr (Or.inl (by
                  simp [jointStopped,JointOutcome.isStop,noHitL,reuseL]))
              by_cases reuseR : prequeryReuse pastR role aR = true
              · exact Or.inr (Or.inr (Or.inl (by
                  simp [jointStopped,JointOutcome.isStop,noHitR,reuseR])))
              have noReuseL : prequeryReuse pastL role aL = false :=
                Bool.eq_false_iff.mpr reuseL
              have noReuseR : prequeryReuse pastR role aR = false :=
                Bool.eq_false_iff.mpr reuseR
              have step :
                  (sL.answer aL = none ∧ sR.answer aR = none) ∨
                  ∃ d nextTableL nextTableR forbidden' pairs',
                    sL.answer aL = some (d,nextTableL) ∧
                    sR.answer aR = some (d,nextTableR) ∧
                    SeedSignInv skL skR prfL prfR forbidden' pairs'
                      nextTableL nextTableR
                      (⟨role,aL,d⟩::pastL) (⟨role,aR,d⟩::pastR) := by
                by_cases bearingL : IsSeedBearing aL
                · have bearingR : IsSeedBearing aR := by
                    by_cases bearingR : IsSeedBearing aR
                    · exact bearingR
                    · have fixed := swapSecret_of_not_seed_bearing skL prfL aR bearingR
                      have eq : aL = aR := reverse.trans fixed
                      exact False.elim (bearingR (eq ▸ bearingL))
                  rcases inv.seed_private_step role priv aL aR bearingL bearingR
                      name.symm reverse.symm noReuseL noReuseR with empty | paired
                  · exact Or.inl empty
                  · obtain ⟨d,uL,uR,hL,hR,newInv⟩ := paired
                    exact Or.inr ⟨d,uL,uR,_,_,hL,hR,newInv⟩
                · have fixed := swapSecret_of_not_seed_bearing skR prfR aL bearingL
                  have same : aR = aL := name.trans fixed
                  rcases inv.common_private_step role priv aL bearingL with
                    empty | paired
                  · exact Or.inl (by simpa only [same] using empty)
                  · obtain ⟨d,uL,uR,hL,hR,newInv⟩ := paired
                    exact Or.inr ⟨d,uL,uR,_,_,hL,
                      by simpa only [same] using hR,
                      by simpa only [same] using newInv⟩
              rcases step with empty | paired
              · obtain ⟨emptyL,emptyR⟩ := empty
                exact Or.inr (Or.inr (Or.inr ⟨pastL,pastR,
                  by simp [jointStopped,noHitL,noReuseL,emptyL],
                  by simp [jointStopped,noHitR,noReuseR,emptyR]⟩))
              · obtain ⟨d,uL,uR,newForbidden,newPairs,ansL,ansR,newInv⟩ := paired
                rcases ih d newInv (backNext d) (rest d) with
                  complete | stopL | stopR | exhausted
                · obtain ⟨value,trL,trR,finalL,finalR,finForbidden,
                    finPairs,runL,runR,doneL,doneR,finInv⟩ := complete
                  left
                  refine ⟨value,⟨role,aL,d⟩::trL,⟨role,aR,d⟩::trR,
                    finalL,finalR,finForbidden,finPairs,?_,?_,?_,?_,?_⟩
                  · simp [Query.sample,ansL,runL]
                  · simp [Query.sample,ansR,runR]
                  · simpa [jointStopped,noHitL,noReuseL,ansL,
                      List.reverse_cons,List.append_assoc] using doneL
                  · simpa [jointStopped,noHitR,noReuseR,ansR,
                      List.reverse_cons,List.append_assoc] using doneR
                  · simpa [List.reverse_cons,List.append_assoc] using finInv
                · exact Or.inr (Or.inl (by
                    simpa [jointStopped,noHitL,noReuseL,ansL] using stopL))
                · exact Or.inr (Or.inr (Or.inl (by
                    simpa [jointStopped,noHitR,noReuseR,ansR] using stopR)))
                · obtain ⟨endL,endR,haltL,haltR⟩ := exhausted
                  exact Or.inr (Or.inr (Or.inr ⟨endL,endR,
                    by simpa [jointStopped,noHitL,noReuseL,ansL] using haltL,
                    by simpa [jointStopped,noHitR,noReuseR,ansR] using haltR⟩))

/-- The actual depth-eight stateful signers either complete with identical
    wire output and a preserved cache invariant, jointly exhaust, or stop at
    the first public prequery reuse. -/
theorem SeedSignInv.sfSign_coupled
    (kL kR : StatefulSecretKey) (counter : Nat) (loc : Location)
    (framed : Bytes)
    (samePk : kL.publicKey = kR.publicKey)
    (sameLayout : kL.layout = kR.layout)
    (depth : kL.layout.depth ≤ 8)
    (selected : kL.layout.select counter = some loc)
    (nonzero : kL.publicKey.seed.val ≠ List.replicate 16 0)
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : SeedSignInv kL.skSeed kR.skSeed kL.skPrf kR.skPrf
      forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure) :
    SeedPrivateCoupled kL.skSeed kR.skSeed kL.skPrf kR.skPrf
      releaseL releaseR forbidden pairs
      (Oracle.sfSign (query .signing) kL loc framed)
      (Oracle.sfSign (query .signing) kR loc framed)
      sL sR pastL pastR := by
  obtain ⟨forward,backward⟩ := Query.SwapRel.sfSign_pair
    kL kR counter loc framed samePk sameLayout depth selected nonzero
  exact inv.private_program forward backward
    (privOnly_sfSign kL loc framed) releaseL releaseR

/-- Identical ordinary programs can be interpreted against the two tables
    while the first hidden hit has not occurred. -/
theorem SeedSignInv.ordinary_program
    {skL skR prfL prfR : Node}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {p : Query α} {sL sR : Table} {pastL pastR : Trace}
    (inv : SeedSignInv skL skR prfL prfR forbidden pairs
      sL sR pastL pastR)
    (ordinaryOnly : OrdOnly p)
    (releaseL releaseR : Disclosure)
    (forbCached : ∀ a ∈ forbidden,
      (sL.answers.lookup a).isSome = true ∨
      (sR.answers.lookup a).isSome = true)
    (unreleasedL : ∀ past a, a ∈ forbidden → releaseL past a = false)
    (unreleasedR : ∀ past a, a ∈ forbidden → releaseR past a = false) :
    SeedPrivateCoupled skL skR prfL prfR releaseL releaseR
      forbidden pairs p p sL sR pastL pastR := by
  induction ordinaryOnly generalizing forbidden pairs sL sR pastL pastR with
  | done value =>
      exact Or.inl ⟨value,[],[],sL,sR,forbidden,pairs,
        rfl,rfl,rfl,rfl,inv⟩
  | @ask role a next ord rest ih =>
      by_cases hitL : hidden releaseL pastL sL role a = true
      · exact Or.inr (Or.inl (by
          simp [jointStopped,JointOutcome.isStop,hitL]))
      by_cases hitR : hidden releaseR pastR sR role a = true
      · exact Or.inr (Or.inr (Or.inl (by
          simp [jointStopped,JointOutcome.isStop,hitR])))
      have noHitL : hidden releaseL pastL sL role a = false :=
        Bool.eq_false_iff.mpr hitL
      have noHitR : hidden releaseR pastR sR role a = false :=
        Bool.eq_false_iff.mpr hitR
      have noReuseL : prequeryReuse pastL role a = false := by
        simp [prequeryReuse,ord]
      have noReuseR : prequeryReuse pastR role a = false := by
        simp [prequeryReuse,ord]
      by_cases outside : a ∉ forbidden
      · rcases inv.ordinary_step role ord a outside with empty | paired
        · obtain ⟨emptyL,emptyR⟩ := empty
          exact Or.inr (Or.inr (Or.inr ⟨pastL,pastR,
            by simp [jointStopped,noHitL,noReuseL,emptyL],
            by simp [jointStopped,noHitR,noReuseR,emptyR]⟩))
        · obtain ⟨d,uL,uR,ansL,ansR,newInv⟩ := paired
          have keepL := (answer_keeps_lookup ansL).2
          have keepR := (answer_keeps_lookup ansR).2
          have nextCached : ∀ b ∈ forbidden,
              (uL.answers.lookup b).isSome = true ∨
              (uR.answers.lookup b).isSome = true := by
            intro b member
            rcases forbCached b member with hL | hR
            · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hL
              exact Or.inl (Option.isSome_iff_exists.mpr ⟨v,keepL b v hv⟩)
            · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hR
              exact Or.inr (Option.isSome_iff_exists.mpr ⟨v,keepR b v hv⟩)
          rcases ih d newInv nextCached unreleasedL unreleasedR with
            complete | stopL | stopR | exhausted
          · obtain ⟨value,trL,trR,finalL,finalR,finForbidden,
              finPairs,runL,runR,doneL,doneR,finInv⟩ := complete
            exact Or.inl ⟨value,⟨role,a,d⟩::trL,⟨role,a,d⟩::trR,
              finalL,finalR,finForbidden,finPairs,
              by simp [Query.sample,ansL,runL],
              by simp [Query.sample,ansR,runR],
              by simpa [jointStopped,noHitL,noReuseL,ansL,
                List.reverse_cons,List.append_assoc] using doneL,
              by simpa [jointStopped,noHitR,noReuseR,ansR,
                List.reverse_cons,List.append_assoc] using doneR,
              by simpa [List.reverse_cons,List.append_assoc] using finInv⟩
          · exact Or.inr (Or.inl (by
              simpa [jointStopped,noHitL,noReuseL,ansL] using stopL))
          · exact Or.inr (Or.inr (Or.inl (by
              simpa [jointStopped,noHitR,noReuseR,ansR] using stopR)))
          · obtain ⟨endL,endR,haltL,haltR⟩ := exhausted
            exact Or.inr (Or.inr (Or.inr ⟨endL,endR,
              by simpa [jointStopped,noHitL,noReuseL,ansL] using haltL,
              by simpa [jointStopped,noHitR,noReuseR,ansR] using haltR⟩))
      · have cached : a ∈ forbidden := by
          exact Classical.not_not.mp outside
        have unseenL := inv.rel.forbiddenUnseenL a cached
        have unseenR := inv.rel.forbiddenUnseenR a cached
        have noPublicL : pastL.any (fun e =>
            ordinary e.phase && e.input == a) = false := by
          by_cases seen : pastL.any (fun e =>
              ordinary e.phase && e.input == a) = true
          · obtain ⟨e,member,condition⟩ := List.any_eq_true.mp seen
            obtain ⟨ord,eq⟩ := Bool.and_eq_true_iff.mp condition
            exact False.elim (unseenL (List.mem_map.mpr
              ⟨e,List.mem_filter.mpr ⟨member,ord⟩,
                by simpa using eq⟩))
          · exact Bool.eq_false_iff.mpr seen
        have noPublicR : pastR.any (fun e =>
            ordinary e.phase && e.input == a) = false := by
          by_cases seen : pastR.any (fun e =>
              ordinary e.phase && e.input == a) = true
          · obtain ⟨e,member,condition⟩ := List.any_eq_true.mp seen
            obtain ⟨ord,eq⟩ := Bool.and_eq_true_iff.mp condition
            exact False.elim (unseenR (List.mem_map.mpr
              ⟨e,List.mem_filter.mpr ⟨member,ord⟩,
                by simpa using eq⟩))
          · exact Bool.eq_false_iff.mpr seen
        have invisL : visible releaseL pastL a = false := by
          simp [visible,unreleasedL pastL a cached,noPublicL]
        have invisR : visible releaseR pastR a = false := by
          simp [visible,unreleasedR pastR a cached,noPublicR]
        rcases forbCached a cached with presentL | presentR
        · exact Or.inr (Or.inl (by
            simp [jointStopped,JointOutcome.isStop,hidden,ord,
              invisL,presentL]))
        · exact Or.inr (Or.inr (Or.inl (by
            simp [jointStopped,JointOutcome.isStop,hidden,ord,
              invisR,presentR])))

end Shrincs.Security.ROM.FirstHidden
