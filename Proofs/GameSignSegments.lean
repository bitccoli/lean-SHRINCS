import Proofs.SignDispatchSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

theorem sampled_sign_prefix_in_bind {k : StatefulSecretKey}
    {past : Trace} {r : Phase} {msg ctx : Bytes}
    {counter : Option UInt64} {rand : Option Node}
    {f : Except Error Bytes → Query α}
    {start last : Table} {out : α} {tr : Trace}
    (run : ((Oracle.sign (query r) msg ctx k counter rand) >>= f).sample start =
      some (out,tr,last)) :
    ∃ answer signTrace middle suffix,
      (Oracle.sign (query r) msg ctx k counter rand).sample start =
        some (answer,signTrace,middle) ∧
      (f answer).sample middle = some (out,suffix,last) ∧
      tr = signTrace ++ suffix ∧ TraceSourced k past signTrace := by
  rw [sample_bind_trace] at run
  cases front : (Oracle.sign (query r) msg ctx k counter rand).sample start with
  | none => simp [front] at run
  | some result =>
    obtain ⟨answer,signTrace,middle⟩ := result
    cases back : (f answer).sample middle with
    | none => simp [front,back] at run
    | some result =>
      obtain ⟨value,suffix,finish⟩ := result
      simp [front,back] at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      exact ⟨answer,signTrace,middle,suffix,rfl,back,rfl,
        sampled_sign_dispatch_sourced front⟩

theorem interact_sign_branch_shape (k : StatefulSecretKey) (b : Budget)
    (fuel : Nat) (t : Transcript) (req : Request)
    (next : Except Error Bytes → Program)
    (allowed :
      ¬ (t.stateful +
          (if req.reserve then Wallet.reserve k.layout t.wallet
            else (t.wallet,none)).2.isSome.toNat > b.stateful ∨
         t.stateless +
          (if req.reserve then Wallet.reserve k.layout t.wallet
            else (t.wallet,none)).2.isNone.toNat > b.stateless)) :
    let res := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)
    let sf := t.stateful + res.2.isSome.toNat
    let sl := t.stateless + res.2.isNone.toNat
    interact k b (fuel+1) t (.sign req next) =
      (Oracle.sign (query .signing) req.message req.context k
        (res.2.map (·.counter)) req.randomness >>= fun answer =>
        let issued := match answer with
          | .error _ => t.issued
          | .ok sig => ⟨req.context,req.message,sig⟩ :: t.issued
        interact k b fuel
          {t with wallet := res.1, issued, stateful := sf, stateless := sl}
          (next answer)) := by
  simp only [interact]
  simp [allowed]
  rfl

theorem sampled_interact_sign_prefix_sourced {k : StatefulSecretKey}
    {b : Budget} {fuel : Nat} {t : Transcript}
    {req : Request} {next : Except Error Bytes → Program}
    {start last : Table}
    {out : Option (Transcript × Triple × Bool)} {tr : Trace}
    (past : Trace)
    (allowed :
      ¬ (t.stateful +
          (if req.reserve then Wallet.reserve k.layout t.wallet
            else (t.wallet,none)).2.isSome.toNat > b.stateful ∨
         t.stateless +
          (if req.reserve then Wallet.reserve k.layout t.wallet
            else (t.wallet,none)).2.isNone.toNat > b.stateless))
    (run : (interact k b (fuel+1) t (.sign req next)).sample start =
      some (out,tr,last)) :
    let res := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)
    ∃ answer signTrace middle suffix,
      (Oracle.sign (query .signing) req.message req.context k
        (res.2.map (·.counter)) req.randomness).sample start =
        some (answer,signTrace,middle) ∧
      tr = signTrace ++ suffix ∧ TraceSourced k past signTrace := by
  have shape := interact_sign_branch_shape k b fuel t req next allowed
  rw [shape] at run
  obtain ⟨answer,signTrace,middle,suffix,front,_,traceEq,source⟩ :=
    sampled_sign_prefix_in_bind (past := past) run
  exact ⟨answer,signTrace,middle,suffix,front,traceEq,source⟩

end Shrincs.Security.ROM.FirstHidden
