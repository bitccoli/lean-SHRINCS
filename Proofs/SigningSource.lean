import Proofs.GameSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096

/-- Both signing paths use the same two-call HMAC with different pad bytes. -/
theorem hmac_pad_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (pad : UInt8) (payload : Bytes) :
    QuerySourced k past H (Oracle.hmac (query r)
      (k.skPrf.val ++ List.replicate 48 pad) payload) := by
  let key := k.skPrf.val ++ List.replicate 48 pad
  let inner := key.map (· ^^^ 0x36) ++ payload
  let outer := key.map (· ^^^ 0x5c) ++ (H inner).val
  let first : Entry := ⟨r,inner,H inner⟩
  let second : Entry := ⟨r,outer,H outer⟩
  let keyExpr : OriginExpr := .append .skPrf (.literal (List.replicate 48 pad))
  let firstExpr : OriginExpr := .append (.xor 0x36 keyExpr) (.literal payload)
  let secondExpr : OriginExpr := .append (.xor 0x5c keyExpr) (.reply past.length)
  have trace : ((Oracle.hmac (query r) key payload).audit H).2 = [first,second] := rfl
  change TraceSourced k past ((Oracle.hmac (query r) key payload).audit H).2
  rw [trace]
  constructor
  · right
    exact ⟨firstExpr,by simp [firstExpr,keyExpr,OriginExpr.WellFormed],
      by
        change key.map (· ^^^ 0x36) ++ payload = inner
        rfl,Or.inl rfl⟩
  · constructor
    · right
      exact ⟨secondExpr,by simp [secondExpr,keyExpr,OriginExpr.WellFormed],
        by
          have hAt : (past ++ [first])[past.length]? = some first := by simp
          change key.map (· ^^^ 0x5c) ++
            (((past ++ [first])[past.length]?.map Entry.output).map Subtype.val).getD [] = outer
          rw [hAt]
          rfl,Or.inl rfl⟩
    · trivial

/-- The final HMAC digest is the earlier source for the next signing call. -/
theorem hmac_pad_produces (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (pad : UInt8) (payload : Bytes) :
    let program := Oracle.hmac (query r)
      (k.skPrf.val ++ List.replicate 48 pad) payload
    QuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  refine ⟨hmac_pad_sourced k past H r pad payload,?_⟩
  let key := k.skPrf.val ++ List.replicate 48 pad
  let inner := key.map (· ^^^ 0x36) ++ payload
  let outer := key.map (· ^^^ 0x5c) ++ (H inner).val
  let first : Entry := ⟨r,inner,H inner⟩
  let second : Entry := ⟨r,outer,H outer⟩
  have trace : ((Oracle.hmac (query r) key payload).audit H).2 = [first,second] := rfl
  have value : (Oracle.hmac (query r) key payload).read H =
      truncate16 second.output := rfl
  rw [trace,value]
  have latest := latest_produces (past ++ [first]) second
  simpa [List.append_assoc] using latest

/-- Both message-hash calls cite the HMAC randomizer or the first message-hash reply. -/
theorem message_hash_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (randomizer : Node)
    (source : PriorProduces past randomizer) (p : Position) (bound : Bytes) :
    QuerySourced k past H
      (messageHash (query r) randomizer k.publicKey.seed k.publicKey.sfRoot p bound) := by
  obtain ⟨i,hi,same⟩ := source
  let preBytes : Bytes := randomizer.val ++ k.publicKey.seed.val
  let firstInput := preBytes ++ k.publicKey.sfRoot.val ++ p.bytes ++ bound
  let first : Entry := ⟨r,firstInput,H firstInput⟩
  let secondInput := preBytes ++ (H firstInput).val ++ p.bytes
  let second : Entry := ⟨r,secondInput,H secondInput⟩
  let randomExpr : OriginExpr := .take 16 (.reply i)
  let prefixExpr : OriginExpr :=
    .append randomExpr (.publicSeed)
  let firstExpr : OriginExpr :=
    .append (.append prefixExpr (.literal (k.publicKey.sfRoot.val ++ p.bytes)))
      (.literal bound)
  let secondExpr : OriginExpr :=
    .append (.append prefixExpr (.reply past.length)) (.literal p.bytes)
  have sameBytes : past[i].output.val.take 16 = randomizer.val := by
    simpa [truncate16] using congrArg Subtype.val same
  have trace : ((messageHash (query r) randomizer k.publicKey.seed
      k.publicKey.sfRoot p bound).audit H).2 = [first,second] := rfl
  change TraceSourced k past
    ((messageHash (query r) randomizer k.publicKey.seed
      k.publicKey.sfRoot p bound).audit H).2
  rw [trace]
  constructor
  · right
    refine ⟨firstExpr,?_,?_,Or.inr ?_⟩
    · simp [firstExpr,prefixExpr,randomExpr,OriginExpr.WellFormed,hi]
    · simp only [firstExpr,prefixExpr,randomExpr,OriginExpr.eval]
      rw [List.getElem?_eq_getElem hi]
      simp only [Option.map_some,Option.getD_some]
      rw [sameBytes]
      simp [first,firstInput,preBytes,List.append_assoc]
    · simp [firstExpr,prefixExpr,randomExpr,OriginExpr.replySources]
  · constructor
    · right
      refine ⟨secondExpr,?_,?_,Or.inr ?_⟩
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
      · simp [secondExpr,prefixExpr,randomExpr,OriginExpr.replySources]
    · trivial

def PriorDigest (past : Trace) (digest : Digest) : Prop :=
  ∃ i, ∃ hi : i < past.length, past[i].output = digest

theorem message_hash_produces (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (randomizer : Node)
    (source : PriorProduces past randomizer) (p : Position) (bound : Bytes) :
    let program := messageHash (query r) randomizer k.publicKey.seed
      k.publicKey.sfRoot p bound
    QuerySourced k past H program ∧
      PriorDigest (past ++ (program.audit H).2) (program.read H) := by
  refine ⟨message_hash_sourced k past H r randomizer source p bound,?_⟩
  let preBytes : Bytes := randomizer.val ++ k.publicKey.seed.val
  let firstInput := preBytes ++ k.publicKey.sfRoot.val ++ p.bytes ++ bound
  let first : Entry := ⟨r,firstInput,H firstInput⟩
  let secondInput := preBytes ++ (H firstInput).val ++ p.bytes
  let second : Entry := ⟨r,secondInput,H secondInput⟩
  have trace : ((messageHash (query r) randomizer k.publicKey.seed
      k.publicKey.sfRoot p bound).audit H).2 = [first,second] := rfl
  have value : (messageHash (query r) randomizer k.publicKey.seed
      k.publicKey.sfRoot p bound).read H = second.output := rfl
  rw [trace,value]
  refine ⟨(past ++ [first]).length,by simp,?_⟩
  simp [List.getElem_append_right]

theorem grind_hash_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position)
    (digest : Digest) (source : PriorDigest past digest)
    (counter : UInt16) :
    QuerySourced k past H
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
  have trace : ((grindHash (query r) k.publicKey.seed p digest counter).audit H).2 =
      [⟨r,input,H input⟩] := rfl
  change TraceSourced k past
    ((grindHash (query r) k.publicKey.seed p digest counter).audit H).2
  rw [trace]
  constructor
  · right
    refine ⟨expr,?_,?_,Or.inr ?_⟩
    · simp [expr,paddedPublicOrigin,OriginExpr.WellFormed,hi]
    · simp [expr,paddedPublicOrigin,OriginExpr.eval,
        List.getElem?_eq_getElem hi,same,input,grindInput,tail,paddedSeed,
        List.append_assoc]
    · simp [expr,paddedPublicOrigin,OriginExpr.replySources]
  · trivial

theorem stateful_sign_prefix_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (bound : Bytes) :
    QuerySourced k past H
      (Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 255)
        (k.publicKey.seed.val ++ p.bytes ++ bound) >>= fun randomizer =>
        messageHash (query r) randomizer k.publicKey.seed
          k.publicKey.sfRoot p bound) := by
  let hmacQ := Oracle.hmac (query r)
    (k.skPrf.val ++ List.replicate 48 255)
    (k.publicKey.seed.val ++ p.bytes ++ bound)
  have first := hmac_pad_produces k past H r 255
    (k.publicKey.seed.val ++ p.bytes ++ bound)
  exact sourced_bind k past H hmacQ _ first.1
    (message_hash_sourced k (past ++ (hmacQ.audit H).2) H r
      (hmacQ.read H) first.2 p bound)

theorem selection_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (randomizer : Node)
    (source : PriorProduces past randomizer) (framed : Bytes) :
    QuerySourced k past H
      (Oracle.selection (query r) k.publicKey randomizer framed) := by
  obtain ⟨i,hi,same⟩ := source
  have sameBytes : past[i].output.val.take 16 = randomizer.val := by
    simpa [truncate16] using congrArg Subtype.val same
  let preBytes : Bytes := randomizer.val ++ k.publicKey.seed.val
  let firstInput := preBytes ++ k.publicKey.slRoot.val ++ framed
  let first : Entry := ⟨r,firstInput,H firstInput⟩
  let secondInput := preBytes ++ (H firstInput).val ++ [0,0,0,0]
  let second : Entry := ⟨r,secondInput,H secondInput⟩
  let randomExpr : OriginExpr := .take 16 (.reply i)
  let firstExpr : OriginExpr :=
    .append (.append randomExpr .publicSeed)
      (.literal (k.publicKey.slRoot.val ++ framed))
  let secondExpr : OriginExpr :=
    .append (.append (.append randomExpr .publicSeed) (.reply past.length))
      (.literal [0,0,0,0])
  have trace : ((Oracle.selection (query r) k.publicKey randomizer framed).audit H).2 =
      [first,second] := rfl
  change TraceSourced k past
    ((Oracle.selection (query r) k.publicKey randomizer framed).audit H).2
  rw [trace]
  constructor
  · right
    refine ⟨firstExpr,?_,?_,Or.inr ?_⟩
    · simp [firstExpr,randomExpr,OriginExpr.WellFormed,hi]
    · simp only [firstExpr,randomExpr,OriginExpr.eval]
      rw [List.getElem?_eq_getElem hi]
      simp only [Option.map_some,Option.getD_some]
      rw [sameBytes]
      simp [first,firstInput,preBytes,List.append_assoc]
    · simp [firstExpr,randomExpr,OriginExpr.replySources]
  · constructor
    · right
      refine ⟨secondExpr,?_,?_,Or.inr ?_⟩
      · simp [secondExpr,randomExpr,OriginExpr.WellFormed]
        omega
      · have hAt : (past ++ [first])[past.length]? = some first := by simp
        have hi' : i < (past ++ [first]).length := by simp; omega
        simp only [secondExpr,randomExpr,OriginExpr.eval]
        rw [List.getElem?_eq_getElem hi',hAt]
        simp only [Option.map_some,Option.getD_some]
        have old : (past ++ [first])[i] = past[i] := by
          simpa using (List.getElem_append_left hi)
        rw [old,sameBytes]
      · simp [secondExpr,randomExpr,OriginExpr.replySources]
    · trivial

theorem stateless_sign_prefix_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (framed : Bytes) (rand : Option Node) :
    QuerySourced k past H
      (Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 0)
        ((rand.getD k.publicKey.seed).val ++ framed) >>= fun randomizer =>
        Oracle.selection (query r) k.publicKey randomizer framed) := by
  let hmacQ := Oracle.hmac (query r)
    (k.skPrf.val ++ List.replicate 48 0)
    ((rand.getD k.publicKey.seed).val ++ framed)
  have first := hmac_pad_produces k past H r 0
    ((rand.getD k.publicKey.seed).val ++ framed)
  exact sourced_bind k past H hmacQ _ first.1
    (selection_sourced k (past ++ (hmacQ.audit H).2) H r
      (hmacQ.read H) first.2 framed)

theorem prior_digest_append {past extra : Trace} {digest : Digest}
    (source : PriorDigest past digest) : PriorDigest (past ++ extra) digest := by
  obtain ⟨i,hi,same⟩ := source
  refine ⟨i,by simp; omega,?_⟩
  simpa [List.getElem_append_left hi] using same

theorem grind_sourced (k : StatefulSecretKey) (H : Bytes → Digest)
    (test : UInt16 → Query (Option (List Nat)))
    (each : ∀ c past, QuerySourced k past H (test c)) :
    ∀ start n past, QuerySourced k past H (Oracle.grind test start n) := by
  intro start n
  induction n generalizing start with
  | zero => intro past; exact sourced_pure k past H none
  | succ n ih =>
    intro past
    let attempt := test start.toUInt16
    change QuerySourced k past H
      (attempt >>= fun answer =>
        match answer with
        | some ds => pure (some (start.toUInt16,ds))
        | none => Oracle.grind test (start+1) n)
    apply sourced_bind k past H attempt _ (each start.toUInt16 past)
    cases h : attempt.read H with
    | none => exact ih (start+1) (past ++ (attempt.audit H).2)
    | some ds => exact sourced_pure k _ H _

theorem stateful_grind_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position)
    (digest : Digest) (source : PriorDigest past digest)
    (start n : Nat) :
    QuerySourced k past H
      (Oracle.grind (fun j => wotsDigits <$>
        grindHash (query r) k.publicKey.seed p digest j) start n) := by
  induction n generalizing past start with
  | zero => exact sourced_pure k past H none
  | succ n ih =>
    let test := fun j => wotsDigits <$>
      grindHash (query r) k.publicKey.seed p digest j
    let attempt := test start.toUInt16
    have front : QuerySourced k past H attempt :=
      sourced_map k past H _ wotsDigits
        (grind_hash_sourced k past H r p digest source start.toUInt16)
    change QuerySourced k past H
      (attempt >>= fun answer =>
        match answer with
        | some ds => pure (some (start.toUInt16,ds))
        | none => Oracle.grind test (start+1) n)
    apply sourced_bind k past H attempt _ front
    cases h : attempt.read H with
    | none =>
      simpa [h,test] using
        (ih (past ++ (attempt.audit H).2) (prior_digest_append source) (start+1))
    | some ds =>
      simpa [h] using (sourced_pure k (past ++ (attempt.audit H).2) H
        (some (start.toUInt16,ds)))

theorem stateful_sign_through_grind_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (p : Position) (bound : Bytes) :
    QuerySourced k past H
      (Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 255)
        (k.publicKey.seed.val ++ p.bytes ++ bound) >>= fun randomizer =>
        messageHash (query r) randomizer k.publicKey.seed
          k.publicKey.sfRoot p bound >>= fun digest =>
          Oracle.grind (fun j => wotsDigits <$>
            grindHash (query r) k.publicKey.seed p digest j) 0 65536) := by
  let hmacQ := Oracle.hmac (query r)
    (k.skPrf.val ++ List.replicate 48 255)
    (k.publicKey.seed.val ++ p.bytes ++ bound)
  have first := hmac_pad_produces k past H r 255
    (k.publicKey.seed.val ++ p.bytes ++ bound)
  let msgQ := messageHash (query r) (hmacQ.read H) k.publicKey.seed
    k.publicKey.sfRoot p bound
  have second := message_hash_produces k (past ++ (hmacQ.audit H).2)
    H r (hmacQ.read H) first.2 p bound
  have third := stateful_grind_sourced k
    ((past ++ (hmacQ.audit H).2) ++ (msgQ.audit H).2) H r p
    (msgQ.read H) second.2 0 65536
  apply sourced_bind k past H hmacQ _ first.1
  exact sourced_bind k (past ++ (hmacQ.audit H).2) H msgQ _ second.1 third

end Shrincs.Security.ROM.FirstHidden
