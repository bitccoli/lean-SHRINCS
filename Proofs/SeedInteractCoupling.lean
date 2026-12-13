import Proofs.SeedSignDispatch

namespace Shrincs.Security.ROM.FirstHidden
open Shared

set_option maxHeartbeats 1000000

/-- Conditional whole-interaction coupling under a global release rule for
    seed-bearing private inputs. This includes adaptive direct queries,
    successful and failed sign attempts, and final candidate verification. -/
theorem SeedSignInv.interact_coupled
    (kL kR : StatefulSecretKey)
    (samePk : kL.publicKey = kR.publicKey)
    (sameLayout : kL.layout = kR.layout)
    (depth : kL.layout.depth ≤ 8)
    (nonzero : kL.publicKey.seed.val ≠ List.replicate 16 0)
    (b : Budget) (fuel : Nat) (t : Transcript) (prog : Program)
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : SeedSignInv kL.skSeed kR.skSeed kL.skPrf kR.skPrf
      forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (neverL : ∀ a, IsSeedBearing a → ∀ past, releaseL past a = false)
    (neverR : ∀ a, IsSeedBearing a → ∀ past, releaseR past a = false) :
    SeedPrivateCoupled kL.skSeed kR.skSeed kL.skPrf kR.skPrf
      releaseL releaseR forbidden pairs
      (interact kL b fuel t prog) (interact kR b fuel t prog)
      sL sR pastL pastR := by
  induction fuel generalizing t prog forbidden pairs sL sR pastL pastR with
  | zero =>
      exact Or.inl ⟨none,[],[],sL,sR,forbidden,pairs,
        rfl,rfl,rfl,rfl,inv⟩
  | succ n ih =>
      have unrelL : ∀ past a, a ∈ forbidden → releaseL past a = false :=
        fun past a mem => neverL a (inv.forbSeed a mem) past
      have unrelR : ∀ past a, a ∈ forbidden → releaseR past a = false :=
        fun past a mem => neverR a (inv.forbSeed a mem) past
      cases prog with
      | finish x =>
          have ord : OrdOnly (interact kL b (n+1) t (.finish x)) := by
            simp only [interact]
            exact (ordOnly_verify x.message x.signature x.context
              kL.publicKey.bytes).bind (fun _ => .done _)
          simpa only [interact,← samePk] using
            inv.ordinary_program ord releaseL releaseR unrelL unrelR
      | hash bs next =>
          let used := t.direct + Cost.blocks bs.length
          by_cases over : used > b.hash
          · simp [interact,used,over]
            exact Or.inl ⟨none,[],[],sL,sR,forbidden,pairs,
              rfl,rfl,rfl,rfl,inv⟩
          · let p : Query Digest := query .direct bs
            let fL : Digest → Query (Option (Transcript × Triple × Bool)) :=
              fun d => interact kL b n {t with direct := used} (next d)
            let fR : Digest → Query (Option (Transcript × Triple × Bool)) :=
              fun d => interact kR b n {t with direct := used} (next d)
            have first : SeedPrivateCoupled kL.skSeed kR.skSeed
                kL.skPrf kR.skPrf releaseL releaseR forbidden pairs
                p p sL sR pastL pastR :=
              inv.ordinary_program (by
                change OrdOnly (Query.ask .direct bs Query.done)
                exact .ask rfl (fun _ => .done _))
                releaseL releaseR unrelL unrelR
            have nextCoupled (d : Digest) (forbidden' : List Bytes)
                (pairs' : List (Bytes × Bytes)) (uL uR : Table)
                (nextPastL nextPastR : Trace)
                (newInv : SeedSignInv kL.skSeed kR.skSeed
                  kL.skPrf kR.skPrf forbidden' pairs' uL uR
                    nextPastL nextPastR) :
                SeedPrivateCoupled kL.skSeed kR.skSeed kL.skPrf kR.skPrf
                  releaseL releaseR forbidden' pairs'
                  (fL d) (fR d) uL uR nextPastL nextPastR := by
              exact ih {t with direct := used} (next d) newInv
            have both := first.bind fL fR nextCoupled
            simpa only [interact,used,over,ite_false,p,fL,fR] using both
      | sign req next =>
          let res := if req.reserve then Wallet.reserve kL.layout t.wallet
            else (t.wallet,none)
          let sf := t.stateful + res.2.isSome.toNat
          let sl := t.stateless + res.2.isNone.toNat
          by_cases over : sf > b.stateful || sl > b.stateless
          · simp [interact,← sameLayout,res,sf,sl,over]
            exact Or.inl ⟨none,[],[],sL,sR,forbidden,pairs,
              rfl,rfl,rfl,rfl,inv⟩
          · let pL := Oracle.sign (query .signing) req.message req.context
              kL (res.2.map (·.counter)) req.randomness
            let pR := Oracle.sign (query .signing) req.message req.context
              kR (res.2.map (·.counter)) req.randomness
            have first : SeedPrivateCoupled kL.skSeed kR.skSeed
                kL.skPrf kR.skPrf releaseL releaseR forbidden pairs
                pL pR sL sR pastL pastR :=
              inv.sign_coupled kL kR req.message req.context
                (res.2.map (·.counter)) req.randomness samePk sameLayout
                depth nonzero releaseL releaseR
            let updated : Except Error Bytes → Transcript := fun answer =>
              let issued := match answer with
                | .error _ => t.issued
                | .ok sig => ⟨req.context,req.message,sig⟩::t.issued
              ⟨issued, res.1, sf, sl, t.direct⟩
            let fL := fun answer => interact kL b n (updated answer)
              (next answer)
            let fR := fun answer => interact kR b n (updated answer)
              (next answer)
            have nextCoupled (answer : Except Error Bytes)
                (forbidden' : List Bytes) (pairs' : List (Bytes × Bytes))
                (uL uR : Table) (nextPastL nextPastR : Trace)
                (newInv : SeedSignInv kL.skSeed kR.skSeed kL.skPrf kR.skPrf
                  forbidden' pairs' uL uR nextPastL nextPastR) :
                SeedPrivateCoupled kL.skSeed kR.skSeed kL.skPrf kR.skPrf
                  releaseL releaseR forbidden' pairs'
                  (fL answer) (fR answer) uL uR nextPastL nextPastR := by
              exact ih (updated answer) (next answer) newInv
            have both := first.bind fL fR nextCoupled
            simp only [interact,← sameLayout,res,sf,sl,over,
              Bool.false_eq_true,ite_false]
            change SeedPrivateCoupled kL.skSeed kR.skSeed kL.skPrf kR.skPrf
              releaseL releaseR forbidden pairs
              (pL >>= fL) (pR >>= fR) sL sR pastL pastR
            exact both

end Shrincs.Security.ROM.FirstHidden
