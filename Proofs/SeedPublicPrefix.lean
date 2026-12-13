import Proofs.SeedScheduleSafety

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000

private theorem public_any_false_of_unseen
    (past : Trace) (a : Bytes)
    (unseen : a ∉ (past.filter fun e => ordinary e.phase).map Entry.input) :
    past.any (fun e => ordinary e.phase && e.input == a) = false := by
  by_cases seen : past.any (fun e => ordinary e.phase && e.input == a) = true
  · obtain ⟨e,member,condition⟩ := List.any_eq_true.mp seen
    obtain ⟨ord,eq⟩ := Bool.and_eq_true_iff.mp condition
    exact False.elim (unseen (List.mem_map.mpr
      ⟨e,List.mem_filter.mpr ⟨member,ord⟩,by simpa using eq⟩))
  · exact Bool.eq_false_iff.mpr seen

/-- No release agreement is needed for an ordinary query that stops in one
    world: both programs ask the same raw input at that point. -/
theorem ordinary_prefix_of_left_hit
    (releaseL releaseR : Disclosure) (role : Phase) (a : Bytes)
    (ord : ordinary role = true) (sL sR : Table) (pastL pastR : Trace)
    (nextL nextR : Digest → Query α)
    (hitL : hidden releaseL pastL sL role a = true) :
    jointPublicQueries releaseL (Query.ask role a nextL) sL pastL <+:
      jointPublicQueries releaseR (Query.ask role a nextR) sR pastR ∨
    jointPublicQueries releaseR (Query.ask role a nextR) sR pastR <+:
      jointPublicQueries releaseL (Query.ask role a nextL) sL pastL := by
  simp only [jointPublicQueries,hitL,ite_true]
  by_cases hitR : hidden releaseR pastR sR role a = true
  · simp [hitR]
  have noReuse : prequeryReuse pastR role a = false := by
    simp [prequeryReuse,ord]
  cases answer : sR.answer a with
  | none =>
      simp [hitR,noReuse]
  | some row =>
      obtain ⟨d,u⟩ := row
      simp only [hitR,noReuse,Bool.false_eq_true,ite_false,ord,ite_true]
      exact Or.inl ⟨_,rfl⟩

theorem SeedSignInv.outside_of_no_hidden
    {skL skR prfL prfR : Node}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : SeedSignInv skL skR prfL prfR forbidden pairs
      sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (unreleasedL : ∀ past a, a ∈ forbidden → releaseL past a = false)
    (unreleasedR : ∀ past a, a ∈ forbidden → releaseR past a = false)
    (role : Phase) (ord : ordinary role = true) (a : Bytes)
    (noHitL : hidden releaseL pastL sL role a = false)
    (noHitR : hidden releaseR pastR sR role a = false) :
    a ∉ forbidden := by
  intro member
  have absentL := public_any_false_of_unseen pastL a
    (inv.rel.forbiddenUnseenL a member)
  have absentR := public_any_false_of_unseen pastR a
    (inv.rel.forbiddenUnseenR a member)
  have invisL : visible releaseL pastL a = false := by
    simp [visible,unreleasedL pastL a member,absentL]
  have invisR : visible releaseR pastR a = false := by
    simp [visible,unreleasedR pastR a member,absentR]
  rcases inv.forbCached a member with cachedL | cachedR
  · have contradiction : hidden releaseL pastL sL role a = true := by
      simp [hidden,ord,invisL,cachedL]
    exact Bool.false_ne_true (noHitL.symm.trans contradiction)
  · have contradiction : hidden releaseR pastR sR role a = true := by
      simp [hidden,ord,invisR,cachedR]
    exact Bool.false_ne_true (noHitR.symm.trans contradiction)

theorem SeedSignInv.ordinary_prefix
    {skL skR prfL prfR : Node}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {p : Query α} {sL sR : Table} {pastL pastR : Trace}
    (inv : SeedSignInv skL skR prfL prfR forbidden pairs
      sL sR pastL pastR)
    (ordinaryOnly : OrdOnly p)
    (releaseL releaseR : Disclosure)
    (unreleasedL : ∀ past a, a ∈ forbidden → releaseL past a = false)
    (unreleasedR : ∀ past a, a ∈ forbidden → releaseR past a = false) :
    jointPublicQueries releaseL p sL pastL <+:
      jointPublicQueries releaseR p sR pastR ∨
    jointPublicQueries releaseR p sR pastR <+:
      jointPublicQueries releaseL p sL pastL := by
  induction ordinaryOnly generalizing forbidden pairs sL sR pastL pastR with
  | done value => exact Or.inl (List.prefix_refl [])
  | @ask role a next ord rest ih =>
      by_cases hitL : hidden releaseL pastL sL role a = true
      · exact ordinary_prefix_of_left_hit releaseL releaseR role a ord
          sL sR pastL pastR next next hitL
      by_cases hitR : hidden releaseR pastR sR role a = true
      · have swapped := ordinary_prefix_of_left_hit releaseR releaseL role a ord
          sR sL pastR pastL next next hitR
        exact swapped.symm
      have noHitL := Bool.eq_false_iff.mpr hitL
      have noHitR := Bool.eq_false_iff.mpr hitR
      have noReuseL : prequeryReuse pastL role a = false := by
        simp [prequeryReuse,ord]
      have noReuseR : prequeryReuse pastR role a = false := by
        simp [prequeryReuse,ord]
      have outside := inv.outside_of_no_hidden releaseL releaseR
        unreleasedL unreleasedR role ord a noHitL noHitR
      rcases inv.ordinary_step role ord a outside with empty | paired
      · obtain ⟨emptyL,emptyR⟩ := empty
        simp [jointPublicQueries,noHitL,noHitR,noReuseL,noReuseR,
          emptyL,emptyR]
      · obtain ⟨d,uL,uR,ansL,ansR,newInv⟩ := paired
        have tail := ih d newInv unreleasedL unreleasedR
        simp only [jointPublicQueries,noHitL,noHitR,noReuseL,noReuseR,
          Bool.false_eq_true,ite_false,ansL,ansR,ord,ite_true]
        rcases tail with left | right
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl,left⟩)
        · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl,right⟩)

private theorem joint_not_done_of_stop (release : Disclosure)
    (p : Query α) (s : Table) (past : Trace)
    (stop : (jointStopped release p s past).isStop = true) :
    ∀ value nextPast,
      jointStopped release p s past ≠ .done value nextPast := by
  intro value nextPast done
  rw [done] at stop
  cases stop

private theorem joint_not_done_of_exhausted (release : Disclosure)
    (p : Query α) (s : Table) (past endPast : Trace)
    (halt : jointStopped release p s past = .exhausted endPast) :
    ∀ value nextPast,
      jointStopped release p s past ≠ .done value nextPast := by
  intro value nextPast done
  rw [done] at halt
  cases halt

/-- Actual adaptive interaction, followed by candidate and issued replay,
    has prefix-comparable public queries under paired private-seed sampling. -/
theorem SeedSignInv.interact_finish_prefix
    (kL kR : StatefulSecretKey)
    (samePk : kL.publicKey = kR.publicKey)
    (sameLayout : kL.layout = kR.layout)
    (depth : kL.layout.depth ≤ 8)
    (nonzero : kL.publicKey.seed.val ≠ List.replicate 16 0)
    (b : Budget) (fuel : Nat) (t : Transcript) (prog : Program)
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : SeedSignInv kL.skSeed kR.skSeed kL.skPrf kR.skPrf
      forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (neverL : ∀ a, IsSeedBearing a → ∀ past, releaseL past a = false)
    (neverR : ∀ a, IsSeedBearing a → ∀ past, releaseR past a = false) :
    jointPublicQueries releaseL
      (interact kL b fuel t prog >>= finish kL.publicKey) sL pastL <+:
      jointPublicQueries releaseR
        (interact kR b fuel t prog >>= finish kR.publicKey) sR pastR ∨
    jointPublicQueries releaseR
      (interact kR b fuel t prog >>= finish kR.publicKey) sR pastR <+:
      jointPublicQueries releaseL
        (interact kL b fuel t prog >>= finish kL.publicKey) sL pastL := by
  induction fuel generalizing t prog forbidden pairs sL sR pastL pastR with
  | zero =>
      simpa only [interact,pure_bind,← samePk] using
        inv.ordinary_prefix (ordOnly_finish kL.publicKey none)
          releaseL releaseR
          (fun past a mem => neverL a (inv.forbSeed a mem) past)
          (fun past a mem => neverR a (inv.forbSeed a mem) past)
  | succ n ih =>
      have unrelL : ∀ past a, a ∈ forbidden → releaseL past a = false :=
        fun past a mem => neverL a (inv.forbSeed a mem) past
      have unrelR : ∀ past a, a ∈ forbidden → releaseR past a = false :=
        fun past a mem => neverR a (inv.forbSeed a mem) past
      cases prog with
      | finish x =>
          have ord : OrdOnly
              (interact kL b (n+1) t (.finish x) >>= finish kL.publicKey) := by
            simp only [interact,bind_assoc,pure_bind]
            exact (ordOnly_verify x.message x.signature x.context
              kL.publicKey.bytes).bind
              (fun ok => ordOnly_finish kL.publicKey (some (t,x,ok)))
          simpa only [interact,← samePk] using
            inv.ordinary_prefix ord releaseL releaseR unrelL unrelR
      | hash bs next =>
          let used := t.direct + Cost.blocks bs.length
          by_cases over : used > b.hash
          · simp only [interact,used,over,ite_true,pure_bind,← samePk]
            exact inv.ordinary_prefix (ordOnly_finish kL.publicKey none)
              releaseL releaseR unrelL unrelR
          · let contL := fun d =>
              interact kL b n {t with direct := used} (next d) >>=
                finish kL.publicKey
            let contR := fun d =>
              interact kR b n {t with direct := used} (next d) >>=
                finish kR.publicKey
            simp only [interact,used,over,ite_false,bind_assoc,query]
            change jointPublicQueries releaseL
                (Query.ask .direct bs contL) sL pastL <+:
              jointPublicQueries releaseR
                (Query.ask .direct bs contR) sR pastR ∨
              jointPublicQueries releaseR
                (Query.ask .direct bs contR) sR pastR <+:
              jointPublicQueries releaseL
                (Query.ask .direct bs contL) sL pastL
            by_cases hitL : hidden releaseL pastL sL .direct bs = true
            · exact ordinary_prefix_of_left_hit releaseL releaseR
                .direct bs rfl sL sR pastL pastR contL contR hitL
            by_cases hitR : hidden releaseR pastR sR .direct bs = true
            · exact (ordinary_prefix_of_left_hit releaseR releaseL
                .direct bs rfl sR sL pastR pastL contR contL hitR).symm
            have noHitL := Bool.eq_false_iff.mpr hitL
            have noHitR := Bool.eq_false_iff.mpr hitR
            have outside := inv.outside_of_no_hidden releaseL releaseR
              unrelL unrelR .direct rfl bs noHitL noHitR
            rcases inv.ordinary_step .direct rfl bs outside with
              empty | paired
            · obtain ⟨emptyL,emptyR⟩ := empty
              simp [jointPublicQueries,noHitL,noHitR,emptyL,emptyR,
                prequeryReuse]
            · obtain ⟨d,uL,uR,ansL,ansR,newInv⟩ := paired
              have tail := ih {t with direct := used} (next d) newInv
              simp only [jointPublicQueries,noHitL,noHitR,
                Bool.false_eq_true,ite_false,ansL,ansR,prequeryReuse]
              rcases tail with left | right
              · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl,left⟩)
              · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl,right⟩)
      | sign req next =>
          let res := if req.reserve then Wallet.reserve kL.layout t.wallet
            else (t.wallet,none)
          let sf := t.stateful + res.2.isSome.toNat
          let sl := t.stateless + res.2.isNone.toNat
          by_cases over : sf > b.stateful || sl > b.stateless
          · simp only [interact,← sameLayout,res,sf,sl,over,ite_true,
              pure_bind,← samePk]
            exact inv.ordinary_prefix (ordOnly_finish kL.publicKey none)
              releaseL releaseR unrelL unrelR
          · let pL := Oracle.sign (query .signing) req.message req.context
              kL (res.2.map (·.counter)) req.randomness
            let pR := Oracle.sign (query .signing) req.message req.context
              kR (res.2.map (·.counter)) req.randomness
            let updated : Except Error Bytes → Transcript := fun answer =>
              let issued := match answer with
                | .error _ => t.issued
                | .ok sig => ⟨req.context,req.message,sig⟩::t.issued
              ⟨issued,res.1,sf,sl,t.direct⟩
            let fL := fun answer => interact kL b n (updated answer)
              (next answer) >>= finish kL.publicKey
            let fR := fun answer => interact kR b n (updated answer)
              (next answer) >>= finish kR.publicKey
            have privL := privOnly_sign req.message req.context kL
              (res.2.map (·.counter)) req.randomness
            have privR := privOnly_sign req.message req.context kR
              (res.2.map (·.counter)) req.randomness
            have first := inv.sign_coupled kL kR req.message req.context
              (res.2.map (·.counter)) req.randomness samePk sameLayout
              depth nonzero releaseL releaseR
            simp only [interact,← sameLayout,res,sf,sl,over,
              Bool.false_eq_true,ite_false,bind_assoc]
            change jointPublicQueries releaseL (pL >>= fL) sL pastL <+:
              jointPublicQueries releaseR (pR >>= fR) sR pastR ∨
              jointPublicQueries releaseR (pR >>= fR) sR pastR <+:
              jointPublicQueries releaseL (pL >>= fL) sL pastL
            rcases first with complete | stopL | stopR | exhausted
            · obtain ⟨answer,trL,trR,uL,uR,forbidden',pairs',
                runL,runR,doneL,doneR,newInv⟩ := complete
              rw [jointPublicQueries_priv_bind_completed releaseL privL
                  fL sL uL pastL trL answer runL doneL,
                jointPublicQueries_priv_bind_completed releaseR privR
                  fR sR uR pastR trR answer runR doneR]
              exact ih (updated answer) (next answer) newInv
            · rw [jointPublicQueries_priv_bind_not_done releaseL privL
                fL sL pastL
                  (joint_not_done_of_stop releaseL pL sL pastL stopL)]
              exact Or.inl List.nil_prefix
            · rw [jointPublicQueries_priv_bind_not_done releaseR privR
                fR sR pastR
                  (joint_not_done_of_stop releaseR pR sR pastR stopR)]
              exact Or.inr List.nil_prefix
            · obtain ⟨endL,endR,haltL,haltR⟩ := exhausted
              rw [jointPublicQueries_priv_bind_not_done releaseL privL
                  fL sL pastL
                    (joint_not_done_of_exhausted releaseL pL sL pastL endL haltL),
                jointPublicQueries_priv_bind_not_done releaseR privR
                  fR sR pastR
                    (joint_not_done_of_exhausted releaseR pR sR pastR endR haltR)]
              exact Or.inl (List.prefix_refl [])

end Shrincs.Security.ROM.FirstHidden
