import Proofs.FreshOrigin
import Proofs.BookSiteDeterministic

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

/-- Eligibility and honest same-site chain identity exclude overlap with
    every raw verifier-tree query from the issued signatures. No response
    clock or trace ordering is needed. -/
theorem eligible_not_book_raw [HashSemantics]
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {o : Opening} {a : Bytes} {y : Node}
    (opened : opening pk x = some o)
    (eligible : Eligible pk t o a y)
    (sameSite : BookSiteDeterministic pk t)
    {logged : Call} (member : logged ∈ book pk t)
    (raw : a ∈ logged.rawInputs pk.seed) : False := by
  rcases eligible with fresh | ⟨k,w,vs,z,ws,oldMember,_,_,_,before⟩
  · exact eligible_new_gate_not_book_raw opened fresh member raw
  · have beforeCopy := before
    obtain ⟨i,j,value,_,_,step⟩ := before
    obtain ⟨donorKey,donorWord,donorValues,loggedEq,suffix⟩ :=
      book_raw_step_is_suffix member raw k (0+i) j value step
    subst logged
    obtain ⟨chain,stepIndex,stepValue,suffixEq⟩ :=
      chain_input_is_step pk.seed donorKey 0
        (donorKey.digits donorWord) donorValues suffix
    have sameKey : donorKey = k :=
      step_input_same_key pk.seed donorKey k chain stepIndex (0+i) j
        stepValue value (suffixEq.symm.trans step)
    subst donorKey
    obtain ⟨_,_,_,source⟩ := book_source oldMember
    have bounds := valid_chain_digit_bounds k w vs source.1
    obtain ⟨wordEq,valuesEq⟩ :=
      Prod.mk.inj (sameSite k w vs donorWord donorValues oldMember member)
    subst donorWord
    subst donorValues
    exact predecessor_not_same_suffix bounds.1 bounds.2 beforeCopy suffix

/-- An eligible candidate operand cannot be queried by inspection of any
    issued signature, even if that inspection occurs later in the trace. -/
theorem eligible_not_issued_inspect
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    {o : Opening} {a : Bytes} {y : Node}
    (opened : letI : HashSemantics := world last
      opening pk x = some o)
    (eligible : letI : HashSemantics := world last
      Eligible pk t o a y)
    {z : Triple} (issued : z ∈ t.issued) :
    letI : HashSemantics := world last
    a ∉ inputs evalHash (inspect pk z) := by
  letI : HashSemantics := world last
  intro overlap
  obtain ⟨oz,checkedZ⟩ := Option.isSome_iff_exists.mp
    (sampled_game_issued_checked run z issued)
  have opZ := checked_some_opening checkedZ
  rcases Replay.inspect_input_source opZ overlap with descriptor | ⟨c,call,raw⟩
  · exact (eligible_not_descriptor eligible nonzero z oz) descriptor
  · exact eligible_not_book_raw opened eligible
      (sampled_book_site_deterministic run)
      (issued_checked_call_book issued checkedZ call) raw

private theorem inspectAll_input_origin [HashSemantics]
    (pk : StatefulPublicKey) (xs : List Triple) (a : Bytes)
    (member : a ∈ inputs evalHash (inspectAll pk xs)) :
    ∃ z ∈ xs, a ∈ inputs evalHash (inspect pk z) := by
  induction xs with
  | nil =>
    have empty : inputs evalHash (inspectAll pk []) = [] := rfl
    rw [empty] at member
    cases member
  | cons z rest ih =>
    simp only [inspectAll,inputs_bind] at member
    rcases List.mem_append.mp member with head | tail
    · exact ⟨z,List.mem_cons_self,head⟩
    · obtain ⟨v,hv,raw⟩ := ih tail
      exact ⟨v,List.mem_cons_of_mem _ hv,raw⟩

/-- At nonzero public seed, a fresh residual can only have
    its target produced by a signing invocation. The issued-signature
    inspection alternative is impossible regardless of its trace clock. -/
theorem fresh_prequery_signer_origin
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (fresh : FreshPrequery pk t x tr last)
    (nonzero : pk.seed.val ≠ List.replicate 16 0) :
    letI : HashSemantics := world last
    ∃ o a y, opening pk x = some o ∧
      y ∈ exposedTargets pk t ∧ Eligible pk t o a y ∧
      a ∉ inputs evalHash (keyProgram l e) ∧
      (∃ z ∈ t.issued, ∃ q rand,
        let k := (keyProgram l e).read evalHash
        let p := Oracle.sign (query .signing) z.message z.context k q rand
        p.read evalHash = .ok z.signature ∧ a ∈ inputs evalHash p) ∧
      FirstOrdinaryOperand tr a := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,opened,target,eligible,notKeygen,signer | replay,firstOrd⟩ :=
    fresh_prequery_postkey_origin run fresh
  · exact ⟨o,a,y,opened,target,eligible,notKeygen,signer,firstOrd⟩
  · have pkEq : ((keyProgram l e).read evalHash).publicKey = pk := by
      rw [keyProgram_read]
      exact (sampled_game_public_key run).symm
    rw [pkEq] at replay
    obtain ⟨z,issued,raw⟩ := inspectAll_input_origin pk t.issued a replay
    exact False.elim ((eligible_not_issued_inspect run nonzero
      opened eligible issued) raw)

end Shrincs.Security.ROM.FirstHidden
