import Proofs.JointStopped
import Proofs.TableAwayCoupling

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Paired private cache misses may name different raw inputs. They consume
    the same next tape entry, and the new caches still agree away from those
    two inputs and the previous divergence set. -/
theorem TableAway.private_fresh_pair
    (forbidden : List Bytes) {left right : Table}
    (related : TableAway forbidden left right)
    (aL aR : Bytes) (d : Digest) (rest : List Digest)
    (missL : left.answers.lookup aL = none)
    (missR : right.answers.lookup aR = none)
    (freshL : left.fresh = d :: rest) :
    ∃ nextL nextR,
      left.answer aL = some (d,nextL) ∧
      right.answer aR = some (d,nextR) ∧
      TableAway (aL :: aR :: forbidden) nextL nextR := by
  have freshR : right.fresh = d :: rest := related.fresh.symm.trans freshL
  refine ⟨⟨(aL,d)::left.answers,rest⟩,
    ⟨(aR,d)::right.answers,rest⟩, ?_, ?_, ?_⟩
  · simp [Table.answer,missL,freshL]
  · simp [Table.answer,missR,freshR]
  · refine ⟨rfl,?_⟩
    intro input outside
    have neL : input ≠ aL := by
      intro eq
      apply outside
      simp [eq]
    have neR : input ≠ aR := by
      intro eq
      apply outside
      simp [eq]
    have oldAway : input ∉ forbidden := by
      intro member
      apply outside
      simp [member]
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr neL,
      beq_eq_false_iff_ne.mpr neR,related.lookup input oldAway]

/-- Corresponding private cache replays need not have equal raw keys. If the
    cached values agree, neither replay consumes the tape or changes the
    cross-table relation. -/
theorem TableAway.private_cached_pair
    (forbidden : List Bytes) {left right : Table}
    (related : TableAway forbidden left right)
    (aL aR : Bytes) (d : Digest)
    (cachedL : left.answers.lookup aL = some d)
    (cachedR : right.answers.lookup aR = some d) :
    left.answer aL = some (d,left) ∧
    right.answer aR = some (d,right) ∧
    TableAway forbidden left right := by
  exact ⟨by simp [Table.answer,cachedL],
    by simp [Table.answer,cachedR],related⟩

end Shrincs.Security.ROM.FirstHidden
