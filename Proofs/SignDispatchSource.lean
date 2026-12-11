import Proofs.StatelessTailSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
attribute [local irreducible] Oracle.slSign Oracle.sfSign

theorem sign_dispatch_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (msg ctx : Bytes) (counter : Option UInt64) (rand : Option Node) :
    QuerySourced k past H
      (Oracle.sign (query r) msg ctx k counter rand) := by
  by_cases long : ctx.length > 255
  · simpa [Oracle.sign,long] using
      (sourced_pure k past H (Except.error Error.contextTooLong))
  · cases selection : counter.bind (fun q => k.layout.select q.toNat) with
    | some loc =>
      cases framed : boundMessage ctx k.publicKey.slRoot msg with
      | error e =>
        simpa [Oracle.sign,long,selection,framed] using
          (sourced_pure k past H (Except.error e))
      | ok f =>
        simpa [Oracle.sign,long,selection,framed] using
          (sf_sign_sourced k past H r loc f)
    | none =>
      cases framed : boundMessage ctx k.publicKey.sfRoot msg with
      | error e =>
        simpa [Oracle.sign,long,selection,framed] using
          (sourced_pure k past H (Except.error e))
      | ok f =>
        have source := sl_sign_sourced k past H r f rand
        have wrapped := sourced_map k past H
          (Oracle.slSign (query r) k f rand)
          (Except.ok : Bytes → Except Error Bytes) source
        simpa [Oracle.sign,long,selection,framed] using wrapped

theorem sampled_sign_dispatch_sourced {k : StatefulSecretKey}
    {past : Trace} {r : Phase} {msg ctx : Bytes}
    {counter : Option UInt64} {rand : Option Node}
    {start last : Table} {out : Except Error Bytes} {tr : Trace}
    (run : (Oracle.sign (query r) msg ctx k counter rand).sample start =
      some (out,tr,last)) : TraceSourced k past tr := by
  have sourced := sign_dispatch_sourced k past (world last).digest r
    msg ctx counter rand
  change TraceSourced k past
    ((Oracle.sign (query r) msg ctx k counter rand).audit (world last).digest).2
    at sourced
  rw [sampled_audit run] at sourced
  exact sourced

end Shrincs.Security.ROM.FirstHidden
