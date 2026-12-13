import Proofs.ChunkCostBound

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace

set_option exponentiation.threshold 512
set_option maxRecDepth 4096

/-- A fixed public prefix has at most four 16-byte target chunks per charged
    SHA-256 compression, including arbitrary-length public inputs. -/
theorem alignedPayloadChunks_fiber_cost (pref : Trace) :
    domain.countP (fun d => decide (truncate16 d ∈ alignedPayloadChunks pref)) ≤
      4 * (((pref.filter fun e => ordinary e.phase).map Entry.input).eraseDups.map
        (fun a => Cost.blocks a.length)).sum * 2^128 := by
  let targets := alignedPayloadChunks pref
  have h := Probability.target_count domain truncate16 targets (2^128) prefix_fiber
  have h' : domain.countP (fun d => decide (truncate16 d ∈ targets)) ≤
      targets.length * 2^128 := by
    calc
      _ = _ := by
        apply List.countP_congr
        intro d _
        by_cases member : truncate16 d ∈ targets <;> simp [member]
      _ ≤ _ := h
  exact Nat.le_trans h'
    (Nat.mul_le_mul_right _ (alignedPayloadChunks_le_four_blocks pref))

/-- Replacing the pending draw leaves the entire public prefix fixed, so the
    aligned-chunk cost of that one prefix bounds its 128-bit prefix fiber. -/
theorem beforeFreshDraw_aligned_fiber_cost (p : Query α)
    (ds : List Digest) (idx : Nat) (within : idx < ds.length) :
    domain.countP (fun d =>
      (beforeFreshDraw p ⟨[],ds.set idx d⟩ idx).any fun pref =>
        decide (truncate16 d ∈ alignedPayloadChunks pref.trace)) ≤
      match beforeFreshDraw p ⟨[],ds⟩ idx with
      | none => 0
      | some pref =>
          4 * (((pref.trace.filter fun e => ordinary e.phase).map Entry.input).eraseDups.map
            (fun a => Cost.blocks a.length)).sum * 2^128 := by
  have invariant (d : Digest) := beforeFreshDraw_set p [] ds idx d within
  cases h : beforeFreshDraw p ⟨[],ds⟩ idx with
  | none =>
      simp only [h] at invariant ⊢
      simp [← invariant]
  | some pref =>
      simp only [h] at invariant ⊢
      have eq : (fun d =>
          (beforeFreshDraw p ⟨[],ds.set idx d⟩ idx).any fun z =>
            decide (truncate16 d ∈ alignedPayloadChunks z.trace)) =
          (fun d => decide (truncate16 d ∈ alignedPayloadChunks pref.trace)) := by
        funext d
        rw [← invariant d]
        rfl
      rw [eq]
      exact alignedPayloadChunks_fiber_cost pref.trace

/-- The numerical future-draw bound follows from a charge certificate for
    the exact prefix before the private draw. -/
theorem beforeFreshDraw_fiber_le_hash_budget (p : Query α)
    (ds : List Digest) (idx hashBudget : Nat)
    (within : idx < ds.length)
    (charged : ∀ pref,
      beforeFreshDraw p ⟨[],ds⟩ idx = some pref →
      (((pref.trace.filter fun e => ordinary e.phase).map Entry.input).eraseDups.map
        (fun a => Cost.blocks a.length)).sum ≤ hashBudget) :
    domain.countP (fun d =>
      (beforeFreshDraw p ⟨[],ds.set idx d⟩ idx).any fun pref =>
        decide (truncate16 d ∈ alignedPayloadChunks pref.trace)) ≤
      4 * hashBudget * 2^128 := by
  have fiber := beforeFreshDraw_aligned_fiber_cost p ds idx within
  cases h : beforeFreshDraw p ⟨[],ds⟩ idx with
  | none =>
      simp only [h] at fiber
      exact Nat.le_trans fiber (Nat.zero_le _)
  | some pref =>
      have cost := charged pref h
      exact Nat.le_trans (by simpa only [h] using fiber)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 cost))

end Shrincs.Security.ROM.FirstHidden
