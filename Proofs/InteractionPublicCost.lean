import Proofs.SeedChunkPrefix
import Proofs.VerifiedReplayDedup

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] Oracle.verify Cost.verify

def ordinaryInputs (tr : Trace) : List Bytes :=
  (tr.filter fun e => ordinary e.phase).map Entry.input

def candidateVerifyInputs [HashSemantics] (k : StatefulSecretKey) :
    Option (Transcript × Triple × Bool) → List Bytes
  | none => []
  | some (_,x,_) => inputs evalHash (Oracle.verify (query .verification)
      x.message x.signature x.context k.publicKey.bytes)

theorem ordinaryInputs_append (xs ys : Trace) :
    ordinaryInputs (xs ++ ys) = ordinaryInputs xs ++ ordinaryInputs ys := by
  simp [ordinaryInputs,List.filter_append,List.map_append]

theorem privOnly_audit_ordinary_nil (H : Bytes → Digest)
    {p : Query α} (priv : PrivOnly p) :
    ordinaryInputs (p.audit H).2 = [] := by
  induction priv with
  | done _ => rfl
  | @ask role a next privRole rest ih =>
      simp only [Query.audit,ordinaryInputs,List.filter_cons,privRole]
      exact ih (H a)

theorem ordOnly_audit_ordinary_inputs (H : Bytes → Digest)
    {p : Query α} (ord : OrdOnly p) :
    ordinaryInputs (p.audit H).2 = inputs H p := by
  induction ord with
  | done _ => rfl
  | @ask role a next ordRole rest ih =>
      simp only [Query.audit,ordinaryInputs,List.filter_cons,
        ordRole,ite_true,List.map_cons,inputs]
      exact congrArg (List.cons a) (ih (H a))

/-- The interaction's only ordinary hashes are charged direct requests and
    the final candidate verifier. Signer rows have private phases. -/
theorem interact_ordinary_inputs [HashSemantics]
    (k : StatefulSecretKey) (b : Budget) :
    ∀ fuel (t : Transcript) (prog : Program) (clock : Nat),
      ordinaryInputs ((interact k b fuel t prog).audit evalHash).2 =
        (responses k b fuel t prog clock).flatMap direct ++
          candidateVerifyInputs k
            ((interact k b fuel t prog).read evalHash) := by
  intro fuel
  induction fuel with
  | zero =>
      intro t prog clock
      change ([] : List Bytes) = []
      rfl
  | succ fuel ih =>
      intro t prog clock
      cases prog with
      | finish x =>
          simp only [interact,responses,List.flatMap_nil,List.nil_append]
          let p := Oracle.verify (query .verification) x.message
            x.signature x.context k.publicKey.bytes
          have tr : ordinaryInputs ((p >>= fun ok => pure (some (t,x,ok))).audit evalHash).2 =
              ordinaryInputs (p.audit evalHash).2 := by
            rw [Replay.audit_bind]
            rw [ordinaryInputs_append]
            change ordinaryInputs (p.audit evalHash).2 ++ [] =
              ordinaryInputs (p.audit evalHash).2
            exact List.append_nil _
          have rd : (p >>= fun ok => pure (some (t,x,ok))).read evalHash =
              some (t,x,p.read evalHash) := by
            rw [Shared.read_bind]
            rfl
          rw [tr,rd]
          simpa only [candidateVerifyInputs] using
            (ordOnly_audit_ordinary_inputs evalHash
              (ordOnly_verify x.message x.signature x.context k.publicKey.bytes))
      | hash bs next =>
          let used := t.direct + Cost.blocks bs.length
          by_cases over : used > b.hash
          · have notWithin : ¬used ≤ b.hash := by omega
            simp only [interact,used,over,ite_true,responses,notWithin,
              ite_false,List.flatMap_nil,List.nil_append]
            change ([] : List Bytes) = []
            rfl
          · have within : used ≤ b.hash := by omega
            have tail := ih {t with direct := used} (next (evalHash bs))
              (clock+1)
            simp only [interact,used,over,ite_false,responses,within,ite_true,
              Replay.audit_bind,Shared.read_bind,Shared.read_query,
              List.flatMap_cons,direct,List.singleton_append]
            rw [ordinaryInputs_append]
            change [bs] ++ ordinaryInputs
              ((interact k b fuel {t with direct := used}
                (next (evalHash bs))).audit evalHash).2 =
                bs :: ((responses k b fuel {t with direct := used}
                  (next (evalHash bs)) (clock+1)).flatMap direct ++
                  candidateVerifyInputs k ((interact k b fuel
                    {t with direct := used} (next (evalHash bs))).read evalHash))
            simpa only [List.singleton_append] using
              congrArg (List.cons bs) tail
      | sign req next =>
          generalize hRes : (if req.reserve then Wallet.reserve k.layout t.wallet
            else (t.wallet,none)) = res
          let sf := t.stateful + res.2.isSome.toNat
          let sl := t.stateless + res.2.isNone.toNat
          by_cases over : sf > b.stateful || sl > b.stateless
          · simp only [interact,hRes,sf,sl,over,ite_true,responses,
              List.flatMap_nil,List.nil_append]
            change ([] : List Bytes) = []
            rfl
          · let p := Oracle.sign (query .signing) req.message req.context
              k (res.2.map (·.counter)) req.randomness
            have privSigner := privOnly_sign req.message req.context k
              (res.2.map (·.counter)) req.randomness
            have readEq : p.read evalHash = Shrincs.sign req.message
                req.context k.bytes (res.2.map (·.counter)) req.randomness := by
              rw [Shared.read_sign]
              exact Oracle.sign_sha256 ..
            simp only [interact,hRes,sf,sl,over,
              Bool.false_eq_true,ite_false,
              Replay.audit_bind,read_bind,responses]
            rw [← readEq]
            have tail := ih
              {wallet := res.1,stateful := sf,stateless := sl,
                direct := t.direct,
                issued := match p.read evalHash with
                  | .error _ => t.issued
                  | .ok sig => ⟨req.context,req.message,sig⟩::t.issued}
              (next (p.read evalHash))
              (clock + (p.audit evalHash).2.length)
            have front : ordinaryInputs (p.audit evalHash).2 = [] :=
              privOnly_audit_ordinary_nil evalHash privSigner
            simp only [List.flatMap_cons,direct,List.nil_append] at *
            rw [ordinaryInputs_append]
            rw [front,List.nil_append]
            exact tail

def candidateVerifyCost [HashSemantics] (k : StatefulSecretKey) :
    Option (Transcript × Triple × Bool) → Nat
  | none => 0
  | some (_,x,_) =>
      (Cost.verify .cold x.message x.signature x.context k.publicKey.bytes).2

theorem candidateVerifyInputs_cost [HashSemantics]
    (k : StatefulSecretKey) (out : Option (Transcript × Triple × Bool)) :
    ((candidateVerifyInputs k out).map fun a => Cost.blocks a.length).sum =
      candidateVerifyCost k out := by
  cases out with
  | none => rfl
  | some row =>
      obtain ⟨t,x,ok⟩ := row
      simp only [candidateVerifyInputs,candidateVerifyCost]
      simp only [inputs,List.map_map,Function.comp_def]
      change chargeAll ((Oracle.verify (query .verification)
        x.message x.signature x.context k.publicKey.bytes).audit evalHash).2 = _
      simpa only [ite_true] using
        (verifier_cost_mode true .verification x.message x.signature
          x.context k.publicKey.bytes).2

/-- The interaction's ordinary SHA work is exactly the direct-request cost
    plus one cold candidate-verification cost. -/
theorem interact_ordinary_blocks [HashSemantics]
    (k : StatefulSecretKey) (b : Budget) (fuel : Nat)
    (t : Transcript) (prog : Program) (clock : Nat) :
    ((ordinaryInputs ((interact k b fuel t prog).audit evalHash).2).map
      fun a => Cost.blocks a.length).sum =
      (((responses k b fuel t prog clock).flatMap direct).map
        fun a => Cost.blocks a.length).sum +
      candidateVerifyCost k ((interact k b fuel t prog).read evalHash) := by
  rw [interact_ordinary_inputs k b fuel t prog clock,List.map_append,List.sum_append]
  rw [candidateVerifyInputs_cost]

end Shrincs.Security.ROM.FirstHidden
