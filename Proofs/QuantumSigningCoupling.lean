import Proofs.QuantumSeedIncidence
import Proofs.AuditedGame

namespace Shrincs.Security.MultiKey
open Shared Replay

/-- Oracle agreement on the hash inputs actually used by a query program
    gives the same returned value. The program may choose later inputs from
    earlier hash answers. -/
theorem query_read_agrees (p : Query α) (H G : Bytes → Digest)
    (agree : ∀ a ∈ inputs H p, H a = G a) : p.read H = p.read G := by
  induction p with
  | done => rfl
  | ask role a next ih =>
    have first : H a = G a := agree a List.mem_cons_self
    simp only [Query.read,← first]
    exact ih (H a) (fun input mem => agree input (List.mem_cons_of_mem _ mem))

/-- If two hash functions agree on all calls in one signing execution, they
    return the same signature or error for that request. This is the exact
    deterministic coupling condition needed at a signing transition. -/
theorem signing_response_agrees (H G : Bytes → Digest)
    (msg ctx : Bytes) (k : StatefulSecretKey)
    (counter : Option UInt64) (rand : Option Node)
    (agree : ∀ a ∈ inputs H
      (Oracle.sign (query .signing) msg ctx k counter rand), H a = G a) :
    @Shrincs.sign ⟨H⟩ msg ctx k.bytes counter rand =
      @Shrincs.sign ⟨G⟩ msg ctx k.bytes counter rand := by
  let p := Oracle.sign (query .signing) msg ctx k counter rand
  have same := query_read_agrees p H G agree
  have left : p.read H = @Shrincs.sign ⟨H⟩ msg ctx k.bytes counter rand := by
    rw [Shared.read_sign]
    exact @Oracle.sign_sha256 ⟨H⟩ msg ctx k counter rand
  have right : p.read G = @Shrincs.sign ⟨G⟩ msg ctx k.bytes counter rand := by
    rw [Shared.read_sign]
    exact @Oracle.sign_sha256 ⟨G⟩ msg ctx k counter rand
  exact left.symm.trans (same.trans right)

/-- The same condition couples the whole multi-key signing transition,
    including the wallet reservation and freshness ledger. -/
theorem signing_step_agrees (H G : Bytes → Digest)
    (k : StatefulSecretKey) (b : Budget) (t : Transcript) (req : Request)
    (agree : ∀ a ∈ inputs H
      (Oracle.sign (query .signing) req.message req.context k
        ((if req.reserve then Wallet.reserve k.layout t.wallet else
          (t.wallet,none)).2.map (·.counter)) req.randomness), H a = G a) :
    @signStep ⟨H⟩ k b t req = @signStep ⟨G⟩ k b t req := by
  have h := signing_response_agrees H G req.message req.context k
    ((if req.reserve then Wallet.reserve k.layout t.wallet else
      (t.wallet,none)).2.map (·.counter)) req.randomness agree
  simp only [signStep]
  split <;> split <;> simp_all

end Shrincs.Security.MultiKey
