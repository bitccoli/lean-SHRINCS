import Proofs.OriginStatelessSigner

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- The pinned public sign dispatch with source-selected private hash calls. -/
def signOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (msg ctx : Bytes) (counter : Option UInt64)
    (rand : Option Node) : OriginQuery (Except Error Bytes) :=
  if ctx.length > 255 then .done (.error .contextTooLong)
  else
    match counter.bind (fun q => k.layout.select q.toNat) with
    | some loc =>
        match boundMessage ctx k.publicKey.slRoot msg with
        | .error e => .done (.error e)
        | .ok framed => sfSignOriginQuery r k past loc framed
    | none =>
        match boundMessage ctx k.publicKey.sfRoot msg with
        | .error e => .done (.error e)
        | .ok framed =>
            (slSignOriginQuery r k past framed rand).bindAt k past
              fun signature _ => .done (.ok signature)

theorem sign_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (msg ctx : Bytes) (counter : Option UInt64)
    (rand : Option Node) :
    (signOriginQuery r k past msg ctx counter rand).SourceSound k past := by
  unfold signOriginQuery
  split
  · trivial
  · split
    · split
      · trivial
      · exact sf_sign_origin_sound r k past _ _
    · split
      · trivial
      · apply OriginQuery.bindAt_sound
          (sl_sign_origin_sound r k past _ rand)
        intro signature tr
        trivial

theorem sign_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (msg ctx : Bytes) (counter : Option UInt64)
    (rand : Option Node) :
    (signOriginQuery r k past msg ctx counter rand).erase k past =
      Oracle.sign (query r) msg ctx k counter rand := by
  by_cases long : ctx.length > 255
  · simp [signOriginQuery,Oracle.sign,OriginQuery.erase,long]
    rfl
  · cases locCase : counter.bind (fun q => k.layout.select q.toNat) with
    | some loc =>
        cases boundCase : boundMessage ctx k.publicKey.slRoot msg with
        | error e =>
            simp [signOriginQuery,Oracle.sign,OriginQuery.erase,
              long,locCase,boundCase]
            rfl
        | ok framed =>
            simpa [signOriginQuery,Oracle.sign,long,locCase,boundCase]
              using sf_sign_origin_erases r k past loc framed
    | none =>
        cases boundCase : boundMessage ctx k.publicKey.sfRoot msg with
        | error e =>
            simp [signOriginQuery,Oracle.sign,OriginQuery.erase,
              long,locCase,boundCase]
            rfl
        | ok framed =>
            have seq :
                ((slSignOriginQuery r k past framed rand).bindAt k past
                  (fun signature _ =>
                    .done (Except.ok signature : Except Error Bytes))).erase
                    k past =
                ((slSignOriginQuery r k past framed rand).erase k past >>=
                  fun signature =>
                    pure (Except.ok signature : Except Error Bytes)) :=
              OriginQuery.erase_bindAt k past
                (slSignOriginQuery r k past framed rand)
                (fun signature _ =>
                  .done (Except.ok signature : Except Error Bytes))
                (fun signature =>
                  pure (Except.ok signature : Except Error Bytes))
                (by intros; rfl)
            have prefixEq :
                (signOriginQuery r k past msg ctx counter rand).erase k past =
                (slSignOriginQuery r k past framed rand).erase k past >>=
                  fun signature => pure (Except.ok signature) := by
              simpa [signOriginQuery,long,locCase,boundCase] using seq
            rw [prefixEq,sl_sign_origin_erases]
            simp [Oracle.sign,long,locCase,boundCase]

end Shrincs.Security.ROM.FirstHidden
