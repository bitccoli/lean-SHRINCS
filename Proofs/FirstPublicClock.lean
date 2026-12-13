import Proofs.JointStopFirstUse
import Proofs.CausalDisclosure

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512

/-- A first-public-use witness gives the exact sampled trace clock at which
    release, rather than an earlier public cache query, controls visibility. -/
theorem FirstPublicUse.release_clock [HashSemantics]
    (pk : StatefulPublicKey) (events : Schedule)
    {tr : Trace} {a : Bytes} (first : FirstPublicUse tr a) :
    ∃ clock row,
      tr[clock]? = some row ∧
      ordinary row.phase = true ∧ row.input = a ∧
      visible (released pk events) (tr.take clock).reverse a =
        released pk events (tr.take clock).reverse a := by
  obtain ⟨before,row,after,split,ordinaryRow,input,noPrior⟩ := first
  refine ⟨before.length,row,?_,ordinaryRow,input,?_⟩
  · rw [split,List.getElem?_append_right (by omega)]
    simp
  · have takeBefore : tr.take before.length = before := by
      rw [split]
      simp
    apply visible_at_first_public_use pk events tr before.length a
    intro prior member ord same
    rw [takeBefore] at member
    apply noPrior
    apply List.mem_map.mpr
    exact ⟨prior,List.mem_filter.mpr ⟨member,ord⟩,same⟩

/-- Both hidden-hit and private-prequery-reuse stops use the same release
    predicate at the first ordinary query, even though their stop clocks
    differ. -/
theorem joint_stop_release_clock [HashSemantics]
    (pk : StatefulPublicKey) (events : Schedule)
    {p : Query α} {s last : Table} {value : α} {tr : Trace}
    {stopPast : Trace} {role : Phase} {a : Bytes}
    (run : p.sample s = some (value,tr,last))
    (stop : jointStopped (released pk events) p s [] =
        .hiddenHit stopPast role a ∨
      jointStopped (released pk events) p s [] =
        .prequeryReuse stopPast role a) :
    ∃ clock row,
      tr[clock]? = some row ∧
      ordinary row.phase = true ∧ row.input = a ∧
      visible (released pk events) (tr.take clock).reverse a =
        released pk events (tr.take clock).reverse a :=
  (joint_stop_first_public_use (released pk events) run stop).release_clock
    pk events

/-- A hidden-hit stop is an unreleased ordinary query at its own first
    public-use clock. Private prequery reuse needs the earlier query clock
    and does not satisfy this statement by definition. -/
theorem joint_hidden_first_public_unreleased
    (release : Disclosure)
    {p : Query α} {s last : Table} {value : α}
    {tr stopPast : Trace} {role : Phase} {a : Bytes}
    (run : p.sample s = some (value,tr,last))
    (hit : jointStopped release p s [] = .hiddenHit stopPast role a) :
    ∃ clock row,
      tr[clock]? = some row ∧
      ordinary row.phase = true ∧ row.input = a ∧
      release (tr.take clock).reverse a = false := by
  obtain ⟨before,row,after,split,pastEq,rowRole,rowInput⟩ :=
    joint_stop_sample_row release run (Or.inl hit)
  obtain ⟨ordinaryRole,_,unreleased⟩ :=
    joint_hidden_no_prior_public release hit
  refine ⟨before.length,row,?_,by simpa [rowRole] using ordinaryRole,
    rowInput,?_⟩
  · rw [split,List.getElem?_append_right (by omega)]
    simp
  · have taken : tr.take before.length = before := by
      rw [split]
      simp
    rw [taken]
    rw [pastEq] at unreleased
    simpa only [List.append_nil] using unreleased

end Shrincs.Security.ROM.FirstHidden
