import Proofs.JointStopPredecessor
import Proofs.StopChunks

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
attribute [local irreducible] domain

/-- All descriptor and addressed 16-byte candidate chunks extracted from the
    deduplicated ordinary inputs of a trace prefix. -/
def traceStopChunks (pref : Trace) : List Node :=
  alignedStopChunks ((pref.filter fun e => ordinary e.phase).map Entry.input)

theorem mem_traceStopChunks_of_ordinary {pref : Trace} {row : Entry} {node : Node}
    (member : row ∈ pref) (pub : ordinary row.phase = true)
    (inChunks : node ∈ stopChunks row.input) :
    node ∈ traceStopChunks pref := by
  unfold traceStopChunks alignedStopChunks
  apply List.mem_flatMap.mpr
  refine ⟨row.input,?_,inChunks⟩
  apply List.mem_eraseDups.mpr
  exact List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨member,pub⟩,rfl⟩

/-- For a fixed trace prefix whose deduplicated ordinary inputs cost at most `B`
    cold SHA-256 compressions, at most `4 * B * 2^128` digests in `domain`
    match any descriptor or addressed chunk of `pref`. -/
theorem traceStopChunks_fiber_le_blocks (pref : Trace) (B : Nat)
    (costLe :
      (((pref.filter fun e => ordinary e.phase).map Entry.input).eraseDups.map
        fun a => Cost.blocks a.length).sum ≤ B) :
    domain.countP (fun d => decide (truncate16 d ∈ traceStopChunks pref)) ≤
      4 * B * 2^128 := by
  let targets := traceStopChunks pref
  have h := Probability.target_count domain truncate16 targets (2^128) prefix_fiber
  have h' : domain.countP (fun d => decide (truncate16 d ∈ targets)) ≤
      targets.length * 2^128 := by
    calc
      _ = _ := by
        apply List.countP_congr
        intro d _
        by_cases member : truncate16 d ∈ targets <;> simp [member]
      _ ≤ _ := h
  have lenLe : targets.length ≤ 4 * B :=
    Nat.le_trans (alignedStopChunks_le_four_blocks _) (Nat.mul_le_mul_left 4 costLe)
  exact Nat.le_trans h' (Nat.mul_le_mul_right _ lenLe)

/-- Finite-tape future-draw fiber bound over `traceStopChunks`: varying tape
    coordinate `idx` preserves `beforeFreshDraw p ⟨[], ds.set idx d⟩ idx`, so
    whenever the prefix's deduplicated ordinary cost is at most `B`, at most
    `4 * B * 2^128` digests trigger a future-draw match at coordinate `idx`. -/
theorem beforeFreshDraw_stopChunks_fiber_le_blocks
    (p : Query α) (ds : List Digest) (idx B : Nat)
    (within : idx < ds.length)
    (costLe : ∀ pref, beforeFreshDraw p ⟨[],ds⟩ idx = some pref →
      (((pref.trace.filter fun e => ordinary e.phase).map Entry.input).eraseDups.map
        fun a => Cost.blocks a.length).sum ≤ B) :
    domain.countP (fun d =>
      (beforeFreshDraw p ⟨[],ds.set idx d⟩ idx).any fun pref =>
        decide (truncate16 d ∈ traceStopChunks pref.trace)) ≤
      4 * B * 2^128 := by
  cases hstop : beforeFreshDraw p ⟨[],ds⟩ idx with
  | none =>
      have zero : domain.countP (fun d =>
          (beforeFreshDraw p ⟨[],ds.set idx d⟩ idx).any fun pref =>
            decide (truncate16 d ∈ traceStopChunks pref.trace)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro d _
        rw [← beforeFreshDraw_set p [] ds idx d within,hstop]
        simp
      rw [zero]
      exact Nat.zero_le _
  | some pref =>
      have eqCount :
          domain.countP (fun d =>
            (beforeFreshDraw p ⟨[],ds.set idx d⟩ idx).any fun z =>
              decide (truncate16 d ∈ traceStopChunks z.trace)) =
          domain.countP (fun d => decide (truncate16 d ∈ traceStopChunks pref.trace)) := by
        apply List.countP_congr
        intro d _
        rw [← beforeFreshDraw_set p [] ds idx d within,hstop]
        rfl
      rw [eqCount]
      exact traceStopChunks_fiber_le_blocks pref.trace B (costLe pref hstop)

/-- **Joint-stop future-vs-prior chunk split:**
    Given any joint stop at `stopPast`, its first public query `pubEntry` at
    `pubBefore.length`, and an earlier private predecessor `parent < stopPast.length`
    whose 16-byte output lies in `stopChunks pubEntry.input`:
    - **Future branch (`pubBefore.length < firstIdx`):** triggers the exact
      `beforeFreshDraw` / `traceStopChunks` future-draw event at coordinate `idx`
      (bounded by `beforeFreshDraw_stopChunks_fiber_le_blocks` with zero coupling).
    - **Prior branch (`firstIdx < pubBefore.length`):** yields a private fresh draw
      at `firstIdx < pubBefore.length` and exact tape coordinate `idx` whose
      16-byte output `truncate16 (ds[idx])` lies in `stopChunks pubEntry.input`. -/
theorem joint_stop_future_or_prior_stopChunk
    (release : Disclosure) {p : Query α} {ds : List Digest}
    {val : α} {tr : Trace} {last : Table}
    {stopPast : Trace} {stopRole : Phase} {stopInput : Bytes}
    (run : p.sample ⟨[],ds⟩ = some (val,tr,last))
    (stop : jointStopped release p ⟨[],ds⟩ [] = .hiddenHit stopPast stopRole stopInput ∨
            jointStopped release p ⟨[],ds⟩ [] = .prequeryReuse stopPast stopRole stopInput)
    {pubBefore pubAfter : Trace} {pubEntry : Entry}
    (pubSplit : tr = pubBefore ++ pubEntry :: pubAfter)
    (pubOrd : ordinary pubEntry.phase = true)
    {parent : Nat} {parentRow : Entry}
    (parentLt : parent < stopPast.length)
    (parentAt : tr[parent]? = some parentRow)
    (parentPriv : ordinary parentRow.phase = false)
    (inChunk : truncate16 parentRow.output ∈ stopChunks pubEntry.input) :
    (∃ (idx : Nat) (within : idx < ds.length),
      (beforeFreshDraw p ⟨[],ds⟩ idx).any (fun pref =>
        decide (truncate16 (ds[idx]'within) ∈ traceStopChunks pref.trace)) = true) ∨
    (∃ (firstIdx idx : Nat) (within : idx < ds.length) (pref : DrawPrefix)
       (firstRow : Entry) (beforeDraw afterDraw : Trace),
      firstIdx < pubBefore.length ∧
      tr = beforeDraw ++ firstRow :: afterDraw ∧
      beforeDraw.length = firstIdx ∧
      ordinary firstRow.phase = false ∧
      beforeFreshDraw p ⟨[],ds⟩ idx = some pref ∧
      pref.trace = beforeDraw ∧
      truncate16 (ds[idx]'within) ∈ stopChunks pubEntry.input) := by
  obtain ⟨firstIdx,firstRow,beforeDraw,afterDraw,_,hsplit,hlen,_,houtEq,hpriv,
    ⟨idx,within,pref,hbfd,hprefTr,hdsEq⟩,htiming⟩ :=
    joint_stop_predecessor_timing release run stop pubSplit pubOrd
      parentLt parentAt parentPriv
  have chunkDs : truncate16 (ds[idx]'within) ∈ stopChunks pubEntry.input := by
    rw [← hdsEq,houtEq]
    exact inChunk
  rcases htiming with hfuture | hprior
  · left
    refine ⟨idx,within,?_⟩
    have hmemTake : pubEntry ∈ tr.take firstIdx :=
      first_public_row_before_draw tr pubBefore pubAfter pubEntry firstIdx pubSplit hfuture
    have htakeEq : tr.take firstIdx = beforeDraw := by
      rw [hsplit,← hlen,List.take_append_length]
    rw [htakeEq,← hprefTr] at hmemTake
    have hchunk := mem_traceStopChunks_of_ordinary hmemTake pubOrd chunkDs
    simp only [hbfd,Option.any_some,decide_eq_true_eq]
    exact hchunk
  · right
    exact ⟨firstIdx,idx,within,pref,firstRow,beforeDraw,afterDraw,
      hprior,hsplit,hlen,hpriv,hbfd,hprefTr,chunkDs⟩

end Shrincs.Security.ROM.FirstHidden
