import Proofs.HiddenMass

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Two distinct tape digests for a minimal shared-oracle example. -/
private def firstDigest : Digest := ⟨List.replicate 32 0,by simp⟩
private def secondDigest : Digest := ⟨List.replicate 32 1,by simp⟩

/-- The public side first queries a candidate for a future private input. -/
private def prequeryThenPrivate (secretInput : Bytes) : Query (Digest × Digest) :=
  .ask .direct [1] fun publicReply =>
    .ask .signing secretInput fun privateReply =>
      .done (publicReply,privateReply)

private def noRelease : Disclosure := fun _ _ => false

/-- The later private call reuses the public answer when its input matches. -/
theorem prequery_alias_same_input :
    stopped true noRelease (prequeryThenPrivate [1])
      ⟨[],[firstDigest,secondDigest]⟩ [] =
    .done (firstDigest,firstDigest)
      [⟨.signing,[1],firstDigest⟩,⟨.direct,[1],firstDigest⟩] := by
  simp [stopped,prequeryThenPrivate,noRelease,hidden,visible,
    prunedAnswer,Table.answer,firstDigest,secondDigest,ordinary]

/-- Changing only the private input makes it consume the next tape draw.
    Both executions finish without a first-hidden-query hit. -/
theorem prequery_alias_changed_input :
    stopped true noRelease (prequeryThenPrivate [2])
      ⟨[],[firstDigest,secondDigest]⟩ [] =
    .done (firstDigest,secondDigest)
      [⟨.signing,[2],secondDigest⟩,⟨.direct,[1],firstDigest⟩] := by
  have different : (([2] : Bytes) == [1]) = false := by decide
  have missing : ([( [1],firstDigest)] : List (Bytes × Digest)).lookup [2] = none := by
    rw [List.lookup_cons,different]
    rfl
  simp [stopped,prequeryThenPrivate,noRelease,hidden,visible,
    prunedAnswer,Table.answer,ordinary,missing]

/-- A first-hidden-query stop does not detect either execution: the alias
    runs from a prior public input into a later private call. -/
theorem prequery_alias_no_hidden_hit :
    isHit (stopped true noRelease (prequeryThenPrivate [1])
      ⟨[],[firstDigest,secondDigest]⟩ []) = false ∧
    isHit (stopped true noRelease (prequeryThenPrivate [2])
      ⟨[],[firstDigest,secondDigest]⟩ []) = false := by
  rw [prequery_alias_same_input,prequery_alias_changed_input]
  simp [isHit]

/-- The stopped executions can diverge despite both reporting no hidden hit. -/
theorem prequery_alias_stopped_results_differ :
    stopped true noRelease (prequeryThenPrivate [1])
      ⟨[],[firstDigest,secondDigest]⟩ [] ≠
    stopped true noRelease (prequeryThenPrivate [2])
      ⟨[],[firstDigest,secondDigest]⟩ [] := by
  rw [prequery_alias_same_input,prequery_alias_changed_input]
  simp [firstDigest,secondDigest]

end Shrincs.Security.ROM.FirstHidden
