import Proofs.ScheduledSignSegment
import Proofs.StatelessTailDeterminism

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Every stateless signer-tail input appears in the complete signer's audit. -/
theorem stateless_tail_mem_signer [HashSemantics]
    (k : StatefulSecretKey) (f : Bytes) (rand : Option Node) (a : Bytes)
    (tail : StatelessSignerTail k f rand a) :
    a ∈ inputs evalHash (Oracle.slSign (query .signing) k f rand) := by
  simp only [StatelessSignerTail] at tail
  simp only [Oracle.slSign,inputs_bind,List.mem_append]
  rcases tail with fors | recover | layers
  · exact Or.inr (Or.inr (Or.inl fors))
  · exact Or.inr (Or.inr (Or.inr (Or.inl recover)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl layers))))

/-- The fresh-residual operand occurs in the exact audited signing segment
    that produced an issued stateless wire, not merely in an existential
    re-execution of the signer. -/
theorem fresh_prequery_actual_sign_segment
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (depth : l.depth = 8)
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    (fresh : FreshPrequery pk t x tr last) :
    letI : HashSemantics := world last
    ∃ (a : Bytes) (z : Triple), ∃ segment : Trace × Trace,
      ∃ rows : List (OriginExpr × Entry),
      FirstOrdinaryOperand tr a ∧
      SignedSegment (keyFromTape l e) z segment ∧
      rows.map Prod.snd = segment.2 ∧
      SelectedRows (keyFromTape l e) segment.1 rows ∧
      a ∈ segment.2.map Entry.input ∧
      ∃ suffix, tr = segment.1 ++ segment.2 ++ suffix := by
  letI : HashSemantics := world last
  obtain ⟨_,a,_,z,f,rand,event,_,_,_,_,eventMem,signedZ,
    framed,wire,tail,firstOrd⟩ :=
    fresh_prequery_stateless_tail_schedule run depth nonzero fresh
  obtain ⟨segment,source,⟨rows,rowsEq,selected⟩,suffix,embedded⟩ :=
    sampled_scheduled_signed_segment run eventMem signedZ
  have source' := source
  obtain ⟨counter,rand',signedWire,segmentEq⟩ := source
  let k := keyFromTape l e
  have signedRead :
      (Oracle.sign (query .signing) z.message z.context k counter rand').read evalHash =
        .ok z.signature := by
    simpa only [Shared.read_sign,Oracle.sign_sha256] using signedWire
  have tag : z.signature.head? = some 255 := by
    rw [wire]
    simp [Stateless.Signature.bytes]
  obtain ⟨f',_,framed',wire',sameInputs⟩ :=
    successful_stateless_dispatch k z.message z.context counter rand'
      z.signature signedRead tag
  have frameK : boundMessage z.context k.publicKey.sfRoot z.message = .ok f := by
    simpa only [keyProgram_read] using framed
  have tail' : StatelessSignerTail k f' rand' a := by
    apply stateless_tail_same_issued_wire k z f f' rand rand' a
    · exact frameK
    · exact framed'
    · simpa only [keyProgram_read] using wire
    · exact wire'
    · simpa only [keyProgram_read] using tail
  have slInput := stateless_tail_mem_signer k f' rand' a tail'
  have signerInput : a ∈ inputs evalHash
      (Oracle.sign (query .signing) z.message z.context k counter rand') := by
    rw [sameInputs]
    exact slInput
  refine ⟨a,z,segment,rows,firstOrd,source',rowsEq,selected,?_,suffix,embedded⟩
  rw [segmentEq]
  exact signerInput

end Shrincs.Security.ROM.FirstHidden
