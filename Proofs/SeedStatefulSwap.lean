import Proofs.SeedQuerySwap
import Proofs.StatefulPhaseASeparation

namespace Shrincs.Security.ROM.FirstHidden
open Shared

set_option maxHeartbeats 1000000

/-- Under equal public keys, the two executable stateful signers follow the
    same control flow on a shared reply stream. -/
theorem Query.SwapRel.sfSign
    (kL kR : StatefulSecretKey) (loc : Location) (framed : Bytes)
    (samePk : kL.publicKey = kR.publicKey)
    (sameLayout : kL.layout = kR.layout)
    (nonzero : kL.publicKey.seed.val ≠ List.replicate 16 0)
    (ne54 : loc.position.height ≠ 54)
    (ne201 : loc.position.height ≠ 201)
    (ne92 : loc.position.height ≠ 92)
    (ne163 : loc.position.height ≠ 163) :
    Query.SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
      (Oracle.sfSign (query .signing) kL loc framed)
      (Oracle.sfSign (query .signing) kR loc framed) := by
  let p := loc.position
  have seedEq : kL.publicKey.seed = kR.publicKey.seed :=
    congrArg StatefulPublicKey.seed samePk
  let tail := kL.publicKey.seed.val ++ p.bytes ++ framed
  have minTail : 25 ≤ tail.length := by
    simp [tail,Position.bytes,kL.publicKey.seed.property,
      LeanSVM.Sha256.u64ToBeBytes]
    omega
  have hmac := Query.SwapRel.sfHmac kR.skSeed kL.skPrf kR.skPrf
    tail minTail
  dsimp only [Oracle.sfSign]
  simp only [← samePk]
  apply hmac.bind
  intro rL rR sameR
  subst rR
  have hash := Query.SwapRel.messageHash kR.skSeed kR.skPrf
    rL kL.publicKey.seed kL.publicKey.sfRoot p framed
    nonzero ne54 ne201 ne92 ne163
  apply hash.bind
  intro msgL msgR sameMsg
  subst msgR
  let test : UInt16 → Query (Option (List Nat)) := fun j =>
    wotsDigits <$> Shrincs.grindHash (query .signing) kL.publicKey.seed p msgL j
  have testRel (j : UInt16) :
      Query.SwapRel (swapSecret kR.skSeed kR.skPrf) Eq (test j) (test j) := by
    exact (Query.SwapRel.grindHash kR.skSeed kR.skPrf
      kL.publicKey.seed p msgL j).map wotsDigits
  have grinding := Query.SwapRel.grind test test testRel 0 65536
  apply grinding.bind
  intro choiceL choiceR sameChoice
  subst choiceR
  cases choiceL with
  | none => exact .done _ _ rfl
  | some choice =>
      obtain ⟨counter,digits⟩ := choice
      dsimp only
      simp only [← sameLayout]
      have opening := Query.SwapRel.fxOpening .signing kL kR
        seedEq sameLayout loc Fxmss.root kL.layout.depth
      apply opening.bind
      intro authL authR sameAuth
      subst authR
      cases authL with
      | none => exact .done _ _ rfl
      | some auth =>
          dsimp only
          let secretL := Oracle.sfSecret (query .signing) kL p
          let secretR := Oracle.sfSecret (query .signing) kR p
          let stepL := Oracle.sfStep (query .signing) kL.publicKey.seed p
          let stepR := Oracle.sfStep (query .signing) kL.publicKey.seed p
          have secretRel (c : Nat) :=
            Query.SwapRel.sfSecret .signing kL kR seedEq sameLayout p c
          have stepRel (c j : Nat) (v : Node) :
              Query.SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
                (stepL c j v) (stepR c j v) := by
            simpa [stepL,stepR] using
              Query.SwapRel.sfStep .signing kR.skSeed kR.skPrf
                kL.publicKey.seed p c j v
          have chainRel := Query.SwapRel.chains secretL secretR
            stepL stepR secretRel stepRel 0 digits
          apply chainRel.bind
          intro vsL vsR sameVs
          subst vsR
          exact .done _ _ rfl

/-- Every selected depth-eight leaf has a height in 247..255, away from all
    four HMAC padding bytes that can appear at the descriptor's height. -/
theorem selected_height_ne_secret_pads (layout : Layout)
    (maxDepth : layout.depth ≤ 8) (counter : Nat) (loc : Location)
    (selected : layout.select counter = some loc) :
    loc.position.height ≠ 54 ∧ loc.position.height ≠ 201 ∧
      loc.position.height ≠ 92 ∧ loc.position.height ≠ 163 := by
  have depthBound := selected_depth_le layout counter loc selected
  have nearTop : 247 ≤ 255 - loc.depth ∧ 255 - loc.depth < 256 := by omega
  have heightNat : loc.position.height.toNat = 255 - loc.depth := by
    simp only [Location.position,UInt8.toNat_ofNat',Nat.mod_eq_of_lt nearTop.2]
  constructor
  · intro eq
    have := congrArg UInt8.toNat eq
    rw [heightNat] at this
    have numeral : (54 : UInt8).toNat = 54 := by decide
    rw [numeral] at this
    omega
  constructor
  · exact (selected_height_not_hmac_pad layout maxDepth counter loc selected).1
  constructor
  · intro eq
    have := congrArg UInt8.toNat eq
    rw [heightNat] at this
    have numeral : (92 : UInt8).toNat = 92 := by decide
    rw [numeral] at this
    omega
  · exact (selected_height_not_hmac_pad layout maxDepth counter loc selected).2

/-- Both directions of raw-key alignment for a selected stateful signer.
    This is the syntactic input to the paired-table interpreter. -/
theorem Query.SwapRel.sfSign_pair
    (kL kR : StatefulSecretKey) (counter : Nat) (loc : Location)
    (framed : Bytes)
    (samePk : kL.publicKey = kR.publicKey)
    (sameLayout : kL.layout = kR.layout)
    (depth : kL.layout.depth ≤ 8)
    (selected : kL.layout.select counter = some loc)
    (nonzero : kL.publicKey.seed.val ≠ List.replicate 16 0) :
    Query.SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
      (Oracle.sfSign (query .signing) kL loc framed)
      (Oracle.sfSign (query .signing) kR loc framed) ∧
    Query.SwapRel (swapSecret kL.skSeed kL.skPrf) Eq
      (Oracle.sfSign (query .signing) kR loc framed)
      (Oracle.sfSign (query .signing) kL loc framed) := by
  obtain ⟨ne54,ne201,ne92,ne163⟩ :=
    selected_height_ne_secret_pads kL.layout depth counter loc selected
  constructor
  · exact Query.SwapRel.sfSign kL kR loc framed samePk sameLayout
      nonzero ne54 ne201 ne92 ne163
  · exact Query.SwapRel.sfSign kR kL loc framed samePk.symm sameLayout.symm
      (samePk ▸ nonzero) ne54 ne201 ne92 ne163

end Shrincs.Security.ROM.FirstHidden
