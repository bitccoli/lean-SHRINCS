import Proofs.StrongSigningPrefix

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem active_fx_opening (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (target : Location) :
    ∀ n p past, ActiveQuerySourced k past H
      (Oracle.fxOpening (query r) k target p n) := by
  intro n
  induction n with
  | zero => intro p past; exact active_pure k past H _
  | succ n ih =>
    intro p past
    by_cases terminal : k.layout.shape = .ux ∧ p.index = 1
    · simpa [Oracle.fxOpening,terminal] using
        (active_pure k past H (if p = target then some [] else none))
    · let bit := target.index.testBit (target.depth - (p.depth+1))
      let opening := Oracle.fxOpening (query r) k target
        (Fxmss.child p bit.toNat) n
      have front := ih (Fxmss.child p bit.toNat) past
      simp only [Oracle.fxOpening,terminal,ite_false]
      change ActiveQuerySourced k past H
        (opening >>= fun answer =>
          match answer with
          | some tail => do
            let value ← Oracle.fxValue (query r) k
              (Fxmss.child p (!bit).toNat) n
            pure (some (tail ++ [value]))
          | _ => pure none)
      apply active_bind k past H opening _ front
      cases answer : opening.read H with
      | none => exact active_pure k _ H none
      | some tail =>
        let tree := Oracle.fxValue (query r) k
          (Fxmss.child p (!bit).toNat) n
        have treeSource := (active_sf_tree_produces k H r n
          (Fxmss.child p (!bit).toNat) (past ++ (opening.audit H).2)).1
        apply active_bind k (past ++ (opening.audit H).2) H tree _ treeSource
        exact active_pure k _ H _

theorem active_sf_chain_length (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position)
    (chain length : Nat) :
    let program := Oracle.sfSecret (query r) k p chain >>= fun value =>
      WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p chain) 0 value length
    ActiveQuerySourced k past H program := by
  let secret := Oracle.sfSecret (query r) k p chain
  let input := paddedSeed k.publicKey.seed ++
    addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 chain.toUInt32) ++
      k.skSeed.val
  let row : Entry := ⟨r,input,H input⟩
  have source := active_sf_secret k past H r p chain
  have produced : PriorProduces (past ++ (secret.audit H).2) (secret.read H) := by
    change PriorProduces (past ++ [row]) (truncate16 row.output)
    exact latest_produces past row
  have walk := (active_sf_walk k H r p chain 0 length
    (secret.read H) (past ++ (secret.audit H).2) produced).1
  exact active_bind k past H secret _ source walk

theorem active_sf_chains (k : StatefulSecretKey) (H : Bytes → Digest)
    (r : Phase) (p : Position) :
    ∀ ds c past, ActiveQuerySourced k past H
      (Oracle.chains (Oracle.sfSecret (query r) k p)
        (Oracle.sfStep (query r) k.publicKey.seed p) c ds) := by
  intro ds
  induction ds with
  | nil => intro c past; exact active_pure k past H []
  | cons d ds ih =>
    intro c past
    let head := Oracle.sfSecret (query r) k p c >>= fun value =>
      WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p c) 0 value d
    let rest := Oracle.chains (Oracle.sfSecret (query r) k p)
      (Oracle.sfStep (query r) k.publicKey.seed p) (c+1) ds
    have front := active_sf_chain_length k past H r p c d
    have back := ih (c+1) (past ++ (head.audit H).2)
    change ActiveQuerySourced k past H
      (head >>= fun value => rest >>= fun tail => pure (value :: tail))
    apply active_bind k past H head _ front
    apply active_bind k (past ++ (head.audit H).2) H rest _ back
    exact active_pure k _ H _

theorem active_sf_sign_tail (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (loc : Location)
    (randomizer : Node) (answer : Option (UInt16 × List Nat)) :
    ActiveQuerySourced k past H
      (match answer with
      | some (counter,ds) => do
        let some auth ← Oracle.fxOpening (query r) k loc Fxmss.root k.layout.depth
          | return Except.error Error.invalidFxmssStructure
        let vs ← Oracle.chains (Oracle.sfSecret (query r) k loc.position)
          (Oracle.sfStep (query r) k.publicKey.seed loc.position) 0 ds
        return Except.ok (StatefulSignature.mk loc.position randomizer counter vs auth).bytes
      | _ => pure (Except.error Error.wotsCGrindExhausted)) := by
  cases answer with
  | none => exact active_pure k past H _
  | some result =>
    obtain ⟨counter,ds⟩ := result
    let opening := Oracle.fxOpening (query r) k loc Fxmss.root k.layout.depth
    let chains := Oracle.chains (Oracle.sfSecret (query r) k loc.position)
      (Oracle.sfStep (query r) k.publicKey.seed loc.position) 0 ds
    have front := active_fx_opening k H r loc k.layout.depth Fxmss.root past
    change ActiveQuerySourced k past H
      (opening >>= fun found =>
        match found with
        | some auth => chains >>= fun vs =>
            pure (Except.ok (StatefulSignature.mk loc.position randomizer counter vs auth).bytes)
        | _ => pure (Except.error Error.invalidFxmssStructure))
    apply active_bind k past H opening _ front
    cases found : opening.read H with
    | none => exact active_pure k _ H _
    | some auth =>
      apply active_bind k (past ++ (opening.audit H).2) H chains _
        (active_sf_chains k H r loc.position ds 0 _)
      exact active_pure k _ H _

theorem active_sf_sign (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (loc : Location) (bound : Bytes) :
    ActiveQuerySourced k past H (Oracle.sfSign (query r) k loc bound) := by
  let p := loc.position
  let pk := k.publicKey
  let hmacQ := Oracle.hmac (query r)
    (k.skPrf.val ++ List.replicate 48 255) (pk.seed.val ++ p.bytes ++ bound)
  have hmacSource := active_hmac_pad k past H r 255
    (pk.seed.val ++ p.bytes ++ bound)
  let msgQ (randomizer : Node) :=
    messageHash (query r) randomizer pk.seed pk.sfRoot p bound
  have msgSource := active_message_hash k (past ++ (hmacQ.audit H).2) H r
    (hmacQ.read H) hmacSource.2 p bound
  let grindQ (digest : Digest) := Oracle.grind (fun j => wotsDigits <$>
    grindHash (query r) pk.seed p digest j) 0 65536
  have grindSource := active_stateful_grind k
    ((past ++ (hmacQ.audit H).2) ++ ((msgQ (hmacQ.read H)).audit H).2)
    H r p ((msgQ (hmacQ.read H)).read H) msgSource.2 0 65536
  let after := (((past ++ (hmacQ.audit H).2) ++
    ((msgQ (hmacQ.read H)).audit H).2) ++
    ((grindQ ((msgQ (hmacQ.read H)).read H)).audit H).2)
  have tail := active_sf_sign_tail k after H r loc (hmacQ.read H)
    ((grindQ ((msgQ (hmacQ.read H)).read H)).read H)
  simp only [Oracle.sfSign]
  change ActiveQuerySourced k past H
    (hmacQ >>= fun randomizer =>
      msgQ randomizer >>= fun digest =>
        grindQ digest >>= fun answer =>
          match answer with
          | some (counter,ds) => do
            let some auth ← Oracle.fxOpening (query r) k loc Fxmss.root k.layout.depth
              | return Except.error Error.invalidFxmssStructure
            let vs ← Oracle.chains (Oracle.sfSecret (query r) k p)
              (Oracle.sfStep (query r) pk.seed p) 0 ds
            return Except.ok
              (StatefulSignature.mk p randomizer counter vs auth).bytes
          | _ => pure (Except.error Error.wotsCGrindExhausted))
  apply active_bind k past H hmacQ _ hmacSource.1
  apply active_bind k (past ++ (hmacQ.audit H).2) H (msgQ (hmacQ.read H)) _ msgSource.1
  exact active_bind k ((past ++ (hmacQ.audit H).2) ++
    ((msgQ (hmacQ.read H)).audit H).2) H
    (grindQ ((msgQ (hmacQ.read H)).read H)) _ grindSource tail

theorem sampled_active_sf_sign {k : StatefulSecretKey} {past : Trace}
    {r : Phase} {loc : Location} {bound : Bytes} {start last : Table}
    {out : Except Error Bytes} {tr : Trace}
    (run : (Oracle.sfSign (query r) k loc bound).sample start =
      some (out,tr,last)) : ActiveTraceSourced k past tr := by
  have sourced := active_sf_sign k past (world last).digest r loc bound
  change ActiveTraceSourced k past
    ((Oracle.sfSign (query r) k loc bound).audit (world last).digest).2 at sourced
  rw [sampled_audit run] at sourced
  exact sourced

end Shrincs.Security.ROM.FirstHidden
