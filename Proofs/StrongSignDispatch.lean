import Proofs.StrongStatelessSigner

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
attribute [local irreducible] Oracle.slSign Oracle.sfSign

theorem active_sign_dispatch (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (msg ctx : Bytes) (counter : Option UInt64) (rand : Option Node) :
    ActiveQuerySourced k past H
      (Oracle.sign (query r) msg ctx k counter rand) := by
  by_cases long : ctx.length > 255
  · simpa [Oracle.sign,long] using
      (active_pure k past H (Except.error Error.contextTooLong))
  · cases selection : counter.bind (fun q => k.layout.select q.toNat) with
    | some loc =>
      cases framed : boundMessage ctx k.publicKey.slRoot msg with
      | error e =>
        simpa [Oracle.sign,long,selection,framed] using
          (active_pure k past H (Except.error e))
      | ok f =>
        simpa [Oracle.sign,long,selection,framed] using
          (active_sf_sign k past H r loc f)
    | none =>
      cases framed : boundMessage ctx k.publicKey.sfRoot msg with
      | error e =>
        simpa [Oracle.sign,long,selection,framed] using
          (active_pure k past H (Except.error e))
      | ok f =>
        have source := active_sl_sign k past H r f rand
        have wrapped := active_map k past H
          (Oracle.slSign (query r) k f rand)
          (Except.ok : Bytes → Except Error Bytes) source
        simpa [Oracle.sign,long,selection,framed] using wrapped

theorem sampled_active_sign_dispatch {k : StatefulSecretKey}
    {past : Trace} {r : Phase} {msg ctx : Bytes}
    {counter : Option UInt64} {rand : Option Node}
    {start last : Table} {out : Except Error Bytes} {tr : Trace}
    (run : (Oracle.sign (query r) msg ctx k counter rand).sample start =
      some (out,tr,last)) : ActiveTraceSourced k past tr := by
  have sourced := active_sign_dispatch k past (world last).digest r
    msg ctx counter rand
  change ActiveTraceSourced k past
    ((Oracle.sign (query r) msg ctx k counter rand).audit (world last).digest).2
    at sourced
  rw [sampled_audit run] at sourced
  exact sourced

end Shrincs.Security.ROM.FirstHidden
