import Proofs.StrongKeygen

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096

theorem active_hmac_pad (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (pad : UInt8) (payload : Bytes) :
    let program := Oracle.hmac (query r)
      (k.skPrf.val ++ List.replicate 48 pad) payload
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let key := k.skPrf.val ++ List.replicate 48 pad
  let inner := key.map (· ^^^ 0x36) ++ payload
  let outer := key.map (· ^^^ 0x5c) ++ (H inner).val
  let first : Entry := ⟨r,inner,H inner⟩
  let second : Entry := ⟨r,outer,H outer⟩
  let keyExpr : OriginExpr := .append .skPrf (.literal (List.replicate 48 pad))
  let firstExpr : OriginExpr := .append (.xor 0x36 keyExpr) (.literal payload)
  let secondExpr : OriginExpr := .append (.xor 0x5c keyExpr) (.reply past.length)
  have source : ActiveQuerySourced k past H (Oracle.hmac (query r) key payload) := by
    change ActiveTraceSourced k past [first,second]
    refine ⟨Or.inr ⟨firstExpr,?_,?_,?_⟩,?_⟩
    · simp [firstExpr,keyExpr,OriginExpr.WellFormed]
    · rfl
    · exact OriginExpr.active_append_left k past _ _
        (OriginExpr.active_xor k past 0x36 _
          (OriginExpr.active_append_left k past _ _ (sk_prf_has_footprint k past)))
    · refine ⟨Or.inr ⟨secondExpr,?_,?_,?_⟩,trivial⟩
      · simp [secondExpr,keyExpr,OriginExpr.WellFormed]
      · have hAt : (past ++ [first])[past.length]? = some first := by simp
        change key.map (· ^^^ 0x5c) ++
          (((past ++ [first])[past.length]?.map Entry.output).map Subtype.val).getD [] = outer
        rw [hAt]
        rfl
      · exact OriginExpr.active_append_left k (past ++ [first]) _ _
          (OriginExpr.active_xor k (past ++ [first]) 0x5c _
            (OriginExpr.active_append_left k (past ++ [first]) _ _
              (sk_prf_has_footprint k (past ++ [first]))))
  refine ⟨source,?_⟩
  change PriorProduces (past ++ [first,second]) (truncate16 second.output)
  have latest := latest_produces (past ++ [first]) second
  simpa [List.append_assoc] using latest

theorem active_message_hash (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (randomizer : Node)
    (source : PriorProduces past randomizer) (p : Position) (bound : Bytes) :
    let program := messageHash (query r) randomizer k.publicKey.seed
      k.publicKey.sfRoot p bound
    ActiveQuerySourced k past H program ∧
      PriorDigest (past ++ (program.audit H).2) (program.read H) := by
  obtain ⟨i,hi,same⟩ := source
  let preBytes : Bytes := randomizer.val ++ k.publicKey.seed.val
  let firstInput := preBytes ++ k.publicKey.sfRoot.val ++ p.bytes ++ bound
  let first : Entry := ⟨r,firstInput,H firstInput⟩
  let secondInput := preBytes ++ (H firstInput).val ++ p.bytes
  let second : Entry := ⟨r,secondInput,H secondInput⟩
  let randomExpr : OriginExpr := .take 16 (.reply i)
  let prefixExpr : OriginExpr := .append randomExpr .publicSeed
  let firstExpr : OriginExpr :=
    .append (.append prefixExpr (.literal (k.publicKey.sfRoot.val ++ p.bytes)))
      (.literal bound)
  let secondExpr : OriginExpr :=
    .append (.append prefixExpr (.reply past.length)) (.literal p.bytes)
  have sameBytes : past[i].output.val.take 16 = randomizer.val := by
    simpa [truncate16] using congrArg Subtype.val same
  have traced : ActiveQuerySourced k past H
      (messageHash (query r) randomizer k.publicKey.seed
        k.publicKey.sfRoot p bound) := by
    change ActiveTraceSourced k past [first,second]
    refine ⟨Or.inr ⟨firstExpr,?_,?_,?_⟩,?_⟩
    · simp [firstExpr,prefixExpr,randomExpr,OriginExpr.WellFormed,hi]
    · simp only [firstExpr,prefixExpr,randomExpr,OriginExpr.eval]
      rw [List.getElem?_eq_getElem hi]
      simp only [Option.map_some,Option.getD_some]
      rw [sameBytes]
      simp [first,firstInput,preBytes,List.append_assoc]
    · apply OriginExpr.active_append_left
      apply OriginExpr.active_append_left
      apply OriginExpr.active_append_left
      exact OriginExpr.active_take16_reply k past i hi
    · refine ⟨Or.inr ⟨secondExpr,?_,?_,?_⟩,trivial⟩
      · simp [secondExpr,prefixExpr,randomExpr,OriginExpr.WellFormed]
        omega
      · have hAt : (past ++ [first])[past.length]? = some first := by simp
        have hi' : i < (past ++ [first]).length := by simp; omega
        simp only [secondExpr,prefixExpr,randomExpr,OriginExpr.eval]
        rw [List.getElem?_eq_getElem hi']
        rw [hAt]
        simp only [Option.map_some,Option.getD_some]
        have old : (past ++ [first])[i] = past[i] := by
          simpa using (List.getElem_append_left hi)
        rw [old,sameBytes]
      · apply OriginExpr.active_append_left
        apply OriginExpr.active_append_left
        apply OriginExpr.active_append_left
        exact OriginExpr.active_take16_reply k (past ++ [first]) i (by simp; omega)
  refine ⟨traced,?_⟩
  change PriorDigest (past ++ [first,second]) second.output
  refine ⟨(past ++ [first]).length,by simp,?_⟩
  simp [List.getElem_append_right]

theorem active_grind_hash (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position)
    (digest : Digest) (source : PriorDigest past digest)
    (counter : UInt16) :
    ActiveQuerySourced k past H
      (grindHash (query r) k.publicKey.seed p digest counter) := by
  obtain ⟨i,hi,same⟩ := source
  let tail : Bytes := List.replicate 8 (0 : UInt8) ++
    [(counter >>> 8).toUInt8,counter.toUInt8]
  let expr : OriginExpr :=
    .append (.append
      (.append paddedPublicOrigin
        (.literal ((addressBytes p .grind).take 10)))
      (.reply i)) (.literal tail)
  let input := grindInput k.publicKey.seed p digest counter
  change ActiveTraceSourced k past [⟨r,input,H input⟩]
  refine ⟨Or.inr ⟨expr,?_,?_,?_⟩,trivial⟩
  · simp [expr,paddedPublicOrigin,OriginExpr.WellFormed,hi]
  · simp [expr,paddedPublicOrigin,OriginExpr.eval,
      List.getElem?_eq_getElem hi,same,input,grindInput,tail,paddedSeed,
      List.append_assoc]
  · apply OriginExpr.active_append_left
    apply OriginExpr.active_append_right
    exact OriginExpr.active_reply k past i hi

theorem active_stateful_grind (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position)
    (digest : Digest) (source : PriorDigest past digest)
    (start n : Nat) :
    ActiveQuerySourced k past H
      (Oracle.grind (fun j => wotsDigits <$>
        grindHash (query r) k.publicKey.seed p digest j) start n) := by
  induction n generalizing past start with
  | zero => exact active_pure k past H none
  | succ n ih =>
    let test := fun j => wotsDigits <$>
      grindHash (query r) k.publicKey.seed p digest j
    let attempt := test start.toUInt16
    have front : ActiveQuerySourced k past H attempt :=
      active_map k past H _ wotsDigits
        (active_grind_hash k past H r p digest source start.toUInt16)
    change ActiveQuerySourced k past H
      (attempt >>= fun answer =>
        match answer with
        | some ds => pure (some (start.toUInt16,ds))
        | none => Oracle.grind test (start+1) n)
    apply active_bind k past H attempt _ front
    cases answer : attempt.read H with
    | none =>
      simpa [answer,test] using
        (ih (past ++ (attempt.audit H).2) (prior_digest_append source) (start+1))
    | some ds =>
      simpa [answer] using (active_pure k (past ++ (attempt.audit H).2) H
        (some (start.toUInt16,ds)))

end Shrincs.Security.ROM.FirstHidden
