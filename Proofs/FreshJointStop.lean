import Proofs.FreshSegmentChronology
import Statements.ZeroSeedProfile

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay DigestSpace
set_option exponentiation.threshold 512
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- If the joint execution finishes, no sampled row reused an earlier
    ordinary query as its first private invocation of that raw input. -/
theorem joint_done_no_prequery_reuse
    (release : Disclosure) {p : Query α} {s last : Table}
    {value : α} {tr past : Trace}
    (run : p.sample s = some (value,tr,last))
    (done : jointStopped release p s past =
      .done value (tr.reverse ++ past)) :
    ∀ before row after,
      tr = before ++ row :: after →
      prequeryReuse (before.reverse ++ past) row.phase row.input = false := by
  induction p generalizing s last value tr past with
  | done x =>
      cases run
      intro before row after split
      cases before <;> simp at split
  | ask role a next ih =>
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,answer,⟨v,es,finalTable⟩,sub,eq⟩ := run
      cases eq
      have noHit : hidden release past s role a = false := by
        by_cases hit : hidden release past s role a = true
        · simp [jointStopped,hit] at done
        · exact Bool.eq_false_iff.mpr hit
      have noReuse : prequeryReuse past role a = false := by
        by_cases hit : prequeryReuse past role a = true
        · simp [jointStopped,noHit,hit] at done
        · exact Bool.eq_false_iff.mpr hit
      have tailDone : jointStopped release (next d) u (⟨role,a,d⟩::past) =
          .done v (es.reverse ++ ⟨role,a,d⟩::past) := by
        simpa only [jointStopped,noHit,noReuse,Bool.false_eq_true,ite_false,
          answer,List.reverse_cons,List.append_assoc,List.singleton_append]
          using done
      intro before row after split
      cases before with
      | nil =>
          have head : row = ⟨role,a,d⟩ := (List.cons.inj split).1.symm
          subst row
          simpa using noReuse
      | cons first rest =>
          have head : first = ⟨role,a,d⟩ := (List.cons.inj split).1.symm
          have tailSplit : es = rest ++ row :: after := (List.cons.inj split).2
          subst first
          have subNoReuse := ih d sub tailDone rest row after tailSplit
          simpa only [List.reverse_cons,List.append_assoc,List.singleton_append]
            using subNoReuse

/-- A trace in which every private reuse check is false cannot first query
    an input ordinarily and then invoke that input privately. -/
theorem no_reuse_trace_no_private_after_public
    (tr : Trace) (a : Bytes)
    (noReuse : ∀ before row after,
      tr = before ++ row :: after →
      prequeryReuse before.reverse row.phase row.input = false) :
    ∀ (pre suffix : Trace), tr = pre ++ suffix →
      (∃ seen ∈ pre, ordinary seen.phase = true ∧ seen.input = a) →
      (∀ row ∈ pre, row.input = a → ordinary row.phase = true) →
      (∃ row ∈ suffix, ordinary row.phase = false ∧ row.input = a) → False := by
  intro pre suffix
  induction suffix generalizing pre with
  | nil => intro _ _ _ later; obtain ⟨_,mem,_⟩ := later; cases mem
  | cons head rest ih =>
      intro split seen noPrivate later
      by_cases firstPrivate : ordinary head.phase = false ∧ head.input = a
      · have publicAny : (pre.reverse.any fun row =>
            ordinary row.phase && row.input == a) = true := by
          obtain ⟨row,mem,ord,input⟩ := seen
          apply List.any_eq_true.mpr
          refine ⟨row,List.mem_reverse.mpr mem,?_⟩
          simp [ord,input]
        have privateAny : (pre.reverse.any fun row =>
            !ordinary row.phase && row.input == a) = false := by
          apply List.any_eq_false.mpr
          intro row mem
          have good := noPrivate row (List.mem_reverse.mp mem)
          by_cases same : row.input = a
          · simp [good same]
          · simp [same]
        have reuse : prequeryReuse pre.reverse head.phase head.input = true := by
          simp [prequeryReuse,publicBeforePrivate,firstPrivate.1,
            firstPrivate.2,publicAny,privateAny]
        have checked := noReuse pre head rest split
        rw [reuse] at checked
        cases checked
      · have splitTail : tr = (pre ++ [head]) ++ rest := by
          simpa only [List.append_assoc,List.singleton_append] using split
        have seenTail : ∃ row ∈ pre ++ [head],
            ordinary row.phase = true ∧ row.input = a := by
          obtain ⟨row,mem,ord,input⟩ := seen
          exact ⟨row,List.mem_append_left _ mem,ord,input⟩
        have noPrivateTail : ∀ row ∈ pre ++ [head],
            row.input = a → ordinary row.phase = true := by
          intro row mem same
          rcases List.mem_append.mp mem with old | new
          · exact noPrivate row old same
          · have eq : row = head := by simpa using new
            subst row
            cases h : ordinary head.phase with
            | true => rfl
            | false => exact False.elim (firstPrivate ⟨h,same⟩)
        have laterTail : ∃ row ∈ rest,
            ordinary row.phase = false ∧ row.input = a := by
          obtain ⟨row,mem,ord,input⟩ := later
          rcases List.mem_cons.mp mem with eq | tail
          · subst row
            exact False.elim (firstPrivate ⟨ord,input⟩)
          · exact ⟨row,tail,ord,input⟩
        exact ih (pre ++ [head]) splitTail seenTail noPrivateTail laterTail

/-- Any row in a segment that starts after a given ordinary trace row lies
    in the suffix following that ordinary row. -/
theorem later_segment_row_in_suffix
    (tr before after preSeg segRows suffix : Trace) (entry row : Entry)
    (split : tr = before ++ entry :: after)
    (embedded : tr = preSeg ++ segRows ++ suffix)
    (earlier : before.length < preSeg.length)
    (member : row ∈ segRows) : row ∈ after := by
  obtain ⟨j,hj,rowEq⟩ := List.mem_iff_getElem.mp member
  have rowAt : tr[preSeg.length+j]? = some row := by
    rw [embedded]
    rw [List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_append_right (by omega)]
    simpa [List.getElem?_eq_getElem hj] using congrArg some rowEq
  rw [split,List.getElem?_append_right (by omega)] at rowAt
  have offset : preSeg.length+j-before.length =
      (preSeg.length+j-before.length-1)+1 := by omega
  rw [offset,List.getElem?_cons_succ] at rowAt
  exact List.mem_iff_getElem?.mpr ⟨_,rowAt⟩

/-- Every actual stateless fresh residual is caught by the combined joint
    stop, possibly earlier than the reused signer input itself. -/
theorem fresh_prequery_implies_joint_stop
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (depth : l.depth = 8)
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    (fresh : FreshPrequery pk t x tr last)
    (release : Disclosure) :
    (jointStopped release (game l b A e r) ⟨[],ds⟩ []).isStop = true := by
  rcases joint_sample_stop_or_done release run [] with stop | done
  · exact stop
  · have noReuse := joint_done_no_prequery_reuse release run done
    letI : HashSemantics := world last
    obtain ⟨a,segment,rows,before,rowsEq,selected,inSeg,privateRows,earlier,
      suffix,entry,after,embedded,split,pub,input,first⟩ :=
        fresh_prequery_before_actual_signer run depth nonzero fresh
    obtain ⟨row,rowMem,rowInput⟩ := List.mem_map.mp inSeg
    have rowAfter : row ∈ after :=
      later_segment_row_in_suffix tr before after segment.1 segment.2
        suffix entry row split embedded earlier rowMem
    have privateAfter : ∃ row ∈ after,
        ordinary row.phase = false ∧ row.input = a :=
      ⟨row,rowAfter,privateRows row rowMem,rowInput⟩
    have seen : ∃ row ∈ before ++ [entry],
        ordinary row.phase = true ∧ row.input = a := by
      exact ⟨entry,List.mem_append_right _ (List.mem_singleton_self entry),pub,input⟩
    have noPrivate : ∀ row ∈ before ++ [entry],
        row.input = a → ordinary row.phase = true := by
      intro row mem same
      rcases List.mem_append.mp mem with old | last
      · exact False.elim (first (List.mem_map.mpr ⟨row,old,same⟩))
      · have eq : row = entry := by simpa using last
        subst row
        exact pub
    have traceSplit : tr = (before ++ [entry]) ++ after := by
      simpa only [List.append_assoc,List.singleton_append] using split
    have noReuse' : ∀ pre row post,
        tr = pre ++ row :: post →
          prequeryReuse pre.reverse row.phase row.input = false := by
      intro pre row post splitRow
      simpa only [List.append_nil] using noReuse pre row post splitRow
    exact False.elim (no_reuse_trace_no_private_after_public tr a noReuse'
      (before ++ [entry]) after traceSplit seen noPrivate privateAfter)

/-- The combined joint stop event of the sampled Bitcoin game, including
    hidden public hits and private reuse of an earlier public prequery. -/
noncomputable def jointStopWorld (l : Layout) (b : Budget)
    (A : Adversary n) (w : Trial n) : Bool := by
  classical
  exact ((game l b A w.1 w.2.1).sample ⟨[],w.2.2⟩).any
    (fun (out,_,last) =>
      letI : HashSemantics := world last
      (jointStopped (released out.1 (bitcoinSchedule l b A w.1 w.2.1))
        (game l b A w.1 w.2.1) ⟨[],w.2.2⟩ []).isStop)

/-- The event charged by the classical bound retains the adversary's
    admitted winning budget. -/
noncomputable def winningJointStopWorld (l : Layout) (b : Budget)
    (A : Adversary n) (w : Trial n) : Bool :=
  won l b A w.1 w.2.1 w.2.2 && jointStopWorld l b A w

theorem fresh_residual_winning
    (l : Layout) (b : Budget) (A : Adversary n)
    (w : Trial n) (fresh : freshResidual l b A w = true) :
    won l b A w.1 w.2.1 w.2.2 = true := by
  simp only [freshResidual,Bool.and_eq_true,noHitOperand] at fresh
  exact fresh.1.1.1

/-- A fresh residual at nonzero public seed is contained in the same joint
    stop event that the first-hidden-query proof must bound. -/
theorem fresh_residual_zero_or_joint_stop
    (l : Layout) (b : Budget) (A : Adversary n)
    (w : Trial n) (depth : l.depth = 8)
    (fresh : freshResidual l b A w = true) :
    (keyFromTape l w.1).publicKey.seed.val = List.replicate 16 0 ∨
      jointStopWorld l b A w = true := by
  classical
  have sampled : ((game l b A w.1 w.2.1).sample ⟨[],w.2.2⟩).any
      (fun (out,tr,last) => match out.2 with
        | some (t,x,true) => decide (FreshPrequery out.1 t x tr last)
        | _ => false) = true := by
    simp only [freshResidual,Bool.and_eq_true] at fresh
    exact fresh.2
  cases run : (game l b A w.1 w.2.1).sample ⟨[],w.2.2⟩ with
  | none => simp only [run,Option.any_none] at sampled; cases sampled
  | some result =>
      obtain ⟨out,tr,last⟩ := result
      obtain ⟨pk,result⟩ := out
      cases result with
      | none => simp only [run,Option.any_some] at sampled; cases sampled
      | some tx =>
          obtain ⟨t,x,ok⟩ := tx
          cases ok with
          | false => simp only [run,Option.any_some] at sampled; cases sampled
          | true =>
              have witness : FreshPrequery pk t x tr last := by
                simpa only [run,Option.any_some,decide_eq_true_eq] using sampled
              have runEq : (game l b A w.1 w.2.1).sample ⟨[],w.2.2⟩ =
                  some ((pk,some (t,x,true)),tr,last) := run
              by_cases zero : pk.seed.val = List.replicate 16 0
              · left
                letI : HashSemantics := world last
                have pkEq : pk = (keyFromTape l w.1).publicKey :=
                  sampled_game_public_key runEq
                rwa [pkEq] at zero
              · right
                letI : HashSemantics := world last
                have stop := fresh_prequery_implies_joint_stop runEq depth
                  zero witness (released pk (bitcoinSchedule l b A w.1 w.2.1))
                simpa only [jointStopWorld,run,Option.any_some] using stop

/-- The entire fresh-residual numerator is charged to the exceptional
    all-zero public seed plus the combined joint-stop numerator. -/
theorem fresh_residual_joint_stop_bound [HashSemantics]
    (l : Layout) (b : Budget) (A : Adversary n) (q : Nat)
    (depth : l.depth = 8) :
    (jointWorlds n q).countP (freshResidual l b A) * domain.length ≤
      total n q * 2^128 +
        (jointWorlds n q).countP (winningJointStopWorld l b A) * domain.length := by
  let zero : Trial n → Bool := fun w =>
    decide ((keyFromTape l w.1).publicKey.seed.val = List.replicate 16 0)
  have pointwise (w : Trial n) (h : freshResidual l b A w = true) :
      zero w = true ∨ winningJointStopWorld l b A w = true := by
    rcases fresh_residual_zero_or_joint_stop l b A w depth h with z | stop
    · exact Or.inl (decide_eq_true z)
    · exact Or.inr ((Bool.and_eq_true_iff).mpr
        ⟨fresh_residual_winning l b A w h,stop⟩)
  have count (xs : List (Trial n)) : xs.countP (freshResidual l b A) ≤
      xs.countP zero + xs.countP (winningJointStopWorld l b A) := by
    induction xs with
    | nil => simp
    | cons w ws ih =>
        simp only [List.countP_cons]
        cases h : freshResidual l b A w with
        | false => simp; omega
        | true =>
            rcases pointwise w h with z | stop
            · simp [z]; omega
            · simp [stop]; omega
  have seedBound : (jointWorlds n q).countP zero * domain.length ≤
      total n q * 2^128 := by
    apply event_residual_of_zero_seed l n q zero
    intro w _ h
    exact decide_eq_true_eq.mp h
  calc
    (jointWorlds n q).countP (freshResidual l b A) * domain.length ≤
        ((jointWorlds n q).countP zero +
          (jointWorlds n q).countP (winningJointStopWorld l b A)) * domain.length :=
      Nat.mul_le_mul_right _ (count _)
    _ = (jointWorlds n q).countP zero * domain.length +
          (jointWorlds n q).countP (winningJointStopWorld l b A) * domain.length := by
      rw [Nat.add_mul]
    _ ≤ total n q * 2^128 +
          (jointWorlds n q).countP (winningJointStopWorld l b A) * domain.length :=
      Nat.add_le_add_right seedBound _

end Shrincs.Security.ROM.FirstHidden
