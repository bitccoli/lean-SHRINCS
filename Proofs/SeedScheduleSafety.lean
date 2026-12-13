import Proofs.SeedVerifierSafety

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Every successful entry in the actual response schedule is produced by
    the signer using this key, including entries in unfinished interactions. -/
theorem responses_signed_origin [HashSemantics]
    (k : StatefulSecretKey) (b : Budget) :
    ∀ fuel (t : Transcript) (prog : Program) (clock : Nat)
      (ev : Nat × Reply) (z : Triple),
      ev ∈ responses k b fuel t prog clock →
      signed ev = some z → IssuedFromSigner k z := by
  intro fuel
  induction fuel with
  | zero =>
      intro t prog clock ev z member _
      cases prog <;> simp [responses] at member
  | succ fuel ih =>
      intro t prog clock ev z member issued
      cases prog with
      | finish x => simp [responses] at member
      | hash a next =>
          simp only [responses] at member
          by_cases within : t.direct + Cost.blocks a.length ≤ b.hash
          · simp only [within,ite_true,List.mem_cons] at member
            rcases member with rfl | later
            · simp [signed] at issued
            · exact ih {t with direct := t.direct + Cost.blocks a.length}
                (next (evalHash a)) (clock+1) ev z later issued
          · simp [within] at member
      | sign req next =>
          simp only [responses] at member
          let res := if req.reserve then Wallet.reserve k.layout t.wallet
            else (t.wallet,none)
          let sf := t.stateful + res.2.isSome.toNat
          let sl := t.stateless + res.2.isNone.toNat
          by_cases over : sf > b.stateful || sl > b.stateless
          · simp [res,sf,sl,over] at member
          · simp only [res,sf,sl,over,Bool.false_eq_true,ite_false,
              List.mem_cons] at member
            rcases member with rfl | later
            · cases result : Shrincs.sign req.message req.context k.bytes
                (res.2.map (·.counter)) req.randomness with
              | error err =>
                  dsimp [res] at result
                  simp [signed,result] at issued
              | ok sig =>
                  dsimp [res] at result
                  simp only [signed,result,Option.some.injEq] at issued
                  cases issued
                  exact ⟨res.2.map (·.counter),req.randomness,result⟩
            · exact ih
                {wallet := res.1,stateful := sf,stateless := sl,
                  direct := t.direct,
                  issued := match Shrincs.sign req.message req.context k.bytes
                    (res.2.map (·.counter)) req.randomness with
                    | .error _ => t.issued
                    | .ok sig => ⟨req.context,req.message,sig⟩::t.issued}
                (next (Shrincs.sign req.message req.context k.bytes
                  (res.2.map (·.counter)) req.randomness))
                (clock + ((Oracle.sign (query .signing) req.message
                  req.context k (res.2.map (·.counter))
                  req.randomness).audit evalHash).2.length)
                ev z later issued

/-- The release schedule of an actual signing run never publishes a private
    seed-bearing raw hash input. -/
theorem responses_released_not_seed_bearing [HashSemantics]
    (k : StatefulSecretKey) (b : Budget)
    (fuel : Nat) (t : Transcript) (prog : Program) (clock : Nat)
    (valid : k.Consistent)
    (depth : k.layout.depth ≤ 8)
    (nonzero : k.publicKey.seed.val ≠ List.replicate 16 0)
    (past : Trace) (a : Bytes) (bearing : IsSeedBearing a) :
    released k.publicKey (responses k b fuel t prog clock) past a = false := by
  apply released_not_seed_bearing k.publicKey
    (responses k b fuel t prog clock) ?_ a bearing past
  intro ev member z issued raw rawMem
  exact issued_inspect_not_seed_bearing k z valid depth nonzero
    (responses_signed_origin k b fuel t prog clock ev z member issued)
    raw rawMem

/-- The explicit seed-release premise used by adaptive coupling holds for
    every actual depth-eight Bitcoin response schedule. -/
theorem bitcoin_released_not_seed_bearing [HashSemantics]
    (l : Layout) (depth : l.depth ≤ 8)
    (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n)
    (nonzero : (keyFromTape l e).publicKey.seed.val ≠
      List.replicate 16 0)
    (past : Trace) (a : Bytes) (bearing : IsSeedBearing a) :
    released (keyFromTape l e).publicKey
      (bitcoinSchedule l b A e r) past a = false := by
  let k := keyFromTape l e
  have valid : k.Consistent := by
    unfold k keyFromTape
    exact Shrincs.generateKey_consistent ..
  simpa only [bitcoinSchedule,k] using
    (responses_released_not_seed_bearing k b
      (b.stateful+b.stateless+b.hash+1) {} (A r k.publicKey.bytes)
      ((Oracle.generateKey (query .keygen)
        k.skSeed k.skPrf k.publicKey.seed l).audit evalHash).2.length
      valid depth nonzero past a bearing)

/-- The adaptive signer coupling can now use actual response schedules, with
    the former release-disjointness premise discharged on both sides. -/
theorem SeedSignInv.interact_coupled_actual_release [HashSemantics]
    (kL kR : StatefulSecretKey)
    (samePk : kL.publicKey = kR.publicKey)
    (sameLayout : kL.layout = kR.layout)
    (validL : kL.Consistent) (validR : kR.Consistent)
    (depth : kL.layout.depth ≤ 8)
    (nonzero : kL.publicKey.seed.val ≠ List.replicate 16 0)
    (b : Budget) (fuel : Nat) (t : Transcript) (prog : Program)
    (clockL clockR : Nat) (A : Adversary n) (r : Fin n)
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : SeedSignInv kL.skSeed kR.skSeed kL.skPrf kR.skPrf
      forbidden pairs sL sR pastL pastR) :
    SeedPrivateCoupled kL.skSeed kR.skSeed kL.skPrf kR.skPrf
      (released kL.publicKey (responses kL b fuel {} (A r kL.publicKey.bytes) clockL))
      (released kR.publicKey (responses kR b fuel {} (A r kR.publicKey.bytes) clockR))
      forbidden pairs
      (interact kL b fuel t prog) (interact kR b fuel t prog)
      sL sR pastL pastR := by
  apply inv.interact_coupled kL kR samePk sameLayout depth nonzero
    b fuel t prog
  · intro a bearing past
    exact responses_released_not_seed_bearing kL b fuel {} (A r kL.publicKey.bytes)
      clockL validL depth nonzero past a bearing
  · intro a bearing past
    exact responses_released_not_seed_bearing kR b fuel {} (A r kR.publicKey.bytes)
      clockR validR (sameLayout ▸ depth) (samePk ▸ nonzero) past a bearing

end Shrincs.Security.ROM.FirstHidden
