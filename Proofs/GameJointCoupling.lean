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

/-- An ordinary query with the same raw input takes the same joint-stop
    table step on both sides, provided neither side has reached its hidden
    stop. Ordinary calls cannot trigger private prequery reuse. -/
theorem joint_ordinary_query_pair
    (forbidden : List Bytes) {left right : Table}
    (related : TableAway forbidden left right)
    (releaseL releaseR : Disclosure) (pastL pastR : Trace)
    (role : Phase) (a : Bytes)
    (ord : ordinary role = true)
    (away : a ∉ forbidden)
    (visibleL : hidden releaseL pastL left role a = false)
    (visibleR : hidden releaseR pastR right role a = false) :
    (jointStopped releaseL (query role a) left pastL = .exhausted pastL ∧
      jointStopped releaseR (query role a) right pastR = .exhausted pastR) ∨
    ∃ d nextL nextR,
      left.answer a = some (d,nextL) ∧
      right.answer a = some (d,nextR) ∧
      TableAway forbidden nextL nextR ∧
      jointStopped releaseL (query role a) left pastL =
        .done d (⟨role,a,d⟩::pastL) ∧
      jointStopped releaseR (query role a) right pastR =
        .done d (⟨role,a,d⟩::pastR) := by
  have noReuseL : prequeryReuse pastL role a = false := by
    simp [prequeryReuse,ord]
  have noReuseR : prequeryReuse pastR role a = false := by
    simp [prequeryReuse,ord]
  rcases TableAway.answer forbidden related a away with exhausted | answered
  · exact Or.inl ⟨by simp [query,jointStopped,visibleL,noReuseL,exhausted.1],
      by simp [query,jointStopped,visibleR,noReuseR,exhausted.2]⟩
  · obtain ⟨d,nextL,nextR,ansL,ansR,rel⟩ := answered
    exact Or.inr ⟨d,nextL,nextR,ansL,ansR,rel,
      by simp [query,jointStopped,visibleL,noReuseL,ansL],
      by simp [query,jointStopped,visibleR,noReuseR,ansR]⟩

/-- Before either stop condition fires, paired private misses with different
    inputs return the same fresh digest and retain a widened table relation. -/
theorem joint_private_fresh_query_pair
    (forbidden : List Bytes) {left right : Table}
    (related : TableAway forbidden left right)
    (releaseL releaseR : Disclosure) (pastL pastR : Trace)
    (role : Phase) (aL aR : Bytes) (d : Digest) (rest : List Digest)
    (missL : left.answers.lookup aL = none)
    (missR : right.answers.lookup aR = none)
    (freshL : left.fresh = d :: rest)
    (visibleL : hidden releaseL pastL left role aL = false)
    (visibleR : hidden releaseR pastR right role aR = false)
    (reuseL : prequeryReuse pastL role aL = false)
    (reuseR : prequeryReuse pastR role aR = false) :
    ∃ nextL nextR,
      TableAway (aL :: aR :: forbidden) nextL nextR ∧
      jointStopped releaseL (query role aL) left pastL =
        .done d (⟨role,aL,d⟩::pastL) ∧
      jointStopped releaseR (query role aR) right pastR =
        .done d (⟨role,aR,d⟩::pastR) := by
  obtain ⟨nextL,nextR,ansL,ansR,rel⟩ :=
    TableAway.private_fresh_pair forbidden related aL aR d rest missL missR freshL
  exact ⟨nextL,nextR,rel,
    by simp [query,jointStopped,visibleL,reuseL,ansL],
    by simp [query,jointStopped,visibleR,reuseR,ansR]⟩

/-- The corresponding private replay step returns the same cached digest
    without consuming a fresh draw. -/
theorem joint_private_cached_query_pair
    (forbidden : List Bytes) {left right : Table}
    (related : TableAway forbidden left right)
    (releaseL releaseR : Disclosure) (pastL pastR : Trace)
    (role : Phase) (aL aR : Bytes) (d : Digest)
    (cachedL : left.answers.lookup aL = some d)
    (cachedR : right.answers.lookup aR = some d)
    (visibleL : hidden releaseL pastL left role aL = false)
    (visibleR : hidden releaseR pastR right role aR = false)
    (reuseL : prequeryReuse pastL role aL = false)
    (reuseR : prequeryReuse pastR role aR = false) :
    TableAway forbidden left right ∧
    jointStopped releaseL (query role aL) left pastL =
      .done d (⟨role,aL,d⟩::pastL) ∧
    jointStopped releaseR (query role aR) right pastR =
      .done d (⟨role,aR,d⟩::pastR) := by
  obtain ⟨ansL,ansR,rel⟩ :=
    TableAway.private_cached_pair forbidden related aL aR d cachedL cachedR
  exact ⟨rel,
    by simp [query,jointStopped,visibleL,reuseL,ansL],
    by simp [query,jointStopped,visibleR,reuseR,ansR]⟩

end Shrincs.Security.ROM.FirstHidden
