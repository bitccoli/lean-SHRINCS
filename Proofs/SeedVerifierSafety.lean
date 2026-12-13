import Proofs.SeedVerifierSwap
import Proofs.IssuedSignerShape

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000

private def oneNode : Node := ⟨List.replicate 16 1,by simp⟩

/-- A genuinely seed-bearing input cannot remain fixed under both constant
    secret replacements. -/
theorem seed_bearing_swaps_distinct (a : Bytes)
    (bearing : IsSeedBearing a) :
    swapSecret zeroNode zeroNode a ≠
      swapSecret oneNode oneNode a := by
  by_cases inner : 89 ≤ a.length ∧ isHmacInnerPad a = true
  · simp [swapSecret,inner,zeroNode,oneNode]
  by_cases outer : a.length = 96 ∧ isHmacOuterPad a = true
  · have firstFalse : isHmacInnerPad a = false := by
      by_cases h : isHmacInnerPad a = true
      · exact False.elim (inner ⟨by omega,h⟩)
      · exact Bool.eq_false_iff.mpr h
    simp [swapSecret,outer,firstFalse,zeroNode,oneNode]
  have prf : a.length = 102 ∧ secretPad a = List.replicate 48 0 ∧
      isPrfTag a = true := by
    rcases bearing with left | mid | right
    · exact False.elim (inner left)
    · exact False.elim (outer mid)
    · exact right
  have firstFalse : isHmacInnerPad a = false := by
    by_cases h : isHmacInnerPad a = true
    · exact False.elim (inner ⟨by omega,h⟩)
    · exact Bool.eq_false_iff.mpr h
  simp [swapSecret,prf,firstFalse,zeroNode,oneNode]

theorem verify_inputs_not_seed_bearing
    (message sig ctx pk : Bytes) (H : Bytes → Digest)
    (depth8 : ∀ s, parseStateful sig = some s →
      s.position.height ≠ 54 ∧ s.position.height ≠ 201 ∧
      s.position.height ≠ 92 ∧ s.position.height ≠ 163)
    (nonzero : ∀ key, StatefulPublicKey.parse pk = some key →
      key.seed.val ≠ List.replicate 16 0)
    (a : Bytes)
    (member : a ∈ inputs H
      (Oracle.verify (query .verification) message sig ctx pk)) :
    ¬ IsSeedBearing a := by
  intro bearing
  have fixedZero := Query.SwapRel.self_fixed
    (swapSecret zeroNode zeroNode)
    (Oracle.verify (query .verification) message sig ctx pk) H
    (Query.SwapRel.verify_role .verification zeroNode zeroNode
      message sig ctx pk depth8 nonzero) a member
  have fixedOne := Query.SwapRel.self_fixed
    (swapSecret oneNode oneNode)
    (Oracle.verify (query .verification) message sig ctx pk) H
    (Query.SwapRel.verify_role .verification oneNode oneNode
      message sig ctx pk depth8 nonzero) a member
  exact seed_bearing_swaps_distinct a bearing (fixedZero.trans fixedOne.symm)

theorem issued_depth8_signature_shape [HashSemantics]
    (k : StatefulSecretKey) (z : Triple)
    (depth : k.layout.depth ≤ 8)
    (origin : IssuedFromSigner k z) :
    ∀ s, parseStateful z.signature = some s →
      s.position.height ≠ 54 ∧ s.position.height ≠ 201 ∧
      s.position.height ≠ 92 ∧ s.position.height ≠ 163 := by
  intro s parsed
  rcases issued_signer_shape k z origin with
    ⟨q,signed⟩ | ⟨rand,framed,frame,wire⟩
  · obtain ⟨loc,sig,selected,parseSig,_,position⟩ :=
      signStateful_parsed_position k z.message z.context z.signature q signed
    rw [parsed] at parseSig
    cases Option.some.inj parseSig
    rw [position]
    exact selected_height_ne_secret_pads k.layout depth q.toNat loc selected
  · have none : parseStateful z.signature = none := by
      rw [wire]
      simp [Stateless.Signature.bytes,parseStateful,Params.fxmssHeight,guard]
    rw [none] at parsed
    cases parsed

/-- Honest depth-eight signatures expose no seed-bearing raw verifier input. -/
theorem issued_inspect_not_seed_bearing [HashSemantics]
    (k : StatefulSecretKey) (z : Triple)
    (valid : k.Consistent)
    (depth : k.layout.depth ≤ 8)
    (nonzero : k.publicKey.seed.val ≠ List.replicate 16 0)
    (origin : IssuedFromSigner k z)
    (a : Bytes) (member : a ∈ inputs evalHash (inspect k.publicKey z)) :
    ¬ IsSeedBearing a := by
  obtain ⟨counter,rand,signed⟩ := origin
  have verified : Shrincs.verify z.message z.signature z.context
      k.publicKey.bytes = true :=
    Shrincs.sign_verifies _ _ _ _ _ _ k
      (Shrincs.parse_secretKey k) valid signed
  have ok : (Oracle.verify (query .verification)
      z.message z.signature z.context k.publicKey.bytes).read evalHash = true := by
    simpa only [read_verify,Oracle.verify_sha256] using verified
  rw [inspect_inputs_eq_verify_of_success k.publicKey z ok] at member
  exact verify_inputs_not_seed_bearing z.message z.signature z.context
    k.publicKey.bytes evalHash (issued_depth8_signature_shape k z depth
      ⟨counter,rand,signed⟩)
    (by intro key parsed; rw [parse_publicKey] at parsed; cases parsed; exact nonzero)
    a member

end Shrincs.Security.ROM.FirstHidden
