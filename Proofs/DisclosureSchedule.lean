import Proofs.FirstHidden

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

/-- A public hash response or signing response, at the number of SHA calls
    completed when the callback receives it. An error releases no signature. -/
inductive Reply where
  | hash (input : Bytes) (digest : Digest)
  | sign (ctx msg : Bytes) (result : Except Error Bytes)

abbrev Schedule := List (Nat × Reply)

variable [HashSemantics]

def responses (k : StatefulSecretKey) (b : Budget) :
    Nat → Transcript → Program → Nat → Schedule
  | 0, _, _, _ | _+1, _, .finish _, _ => []
  | n+1, t, .hash a next, clock =>
    let used := t.direct + Cost.blocks a.length
    if used ≤ b.hash then
      (clock+1,.hash a (evalHash a)) :: responses k b n {t with direct := used} (next (evalHash a)) (clock+1)
    else []
  | n+1, t, .sign req next, clock =>
    let res := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)
    let sf := t.stateful + res.2.isSome.toNat
    let sl := t.stateless + res.2.isNone.toNat
    if sf > b.stateful || sl > b.stateless then [] else
      let p := Oracle.sign (query .signing) req.message req.context k (res.2.map (·.counter)) req.randomness
      let now := clock + (p.audit evalHash).2.length
      let result := Shrincs.sign req.message req.context k.bytes (res.2.map (·.counter)) req.randomness
      let issued := match result with
        | .error _ => t.issued
        | .ok sig => ⟨req.context,req.message,sig⟩ :: t.issued
      (now,.sign req.context req.message result) ::
        responses k b n {wallet := res.1,stateful := sf,stateless := sl,direct := t.direct,issued} (next result) now

def signed (e : Nat × Reply) : Option Triple := match e.2 with
  | .sign ctx msg (.ok sig) => some ⟨ctx,msg,sig⟩
  | _ => none

def direct (e : Nat × Reply) : List Bytes := match e.2 with
  | .hash a _ => [a]
  | _ => []

/-- The schedule records exactly the issued signatures and the adversary's
    charged SHA blocks, including callbacks after signing failures. -/
theorem account {k b n t a u x} (done : run k b n t a = some (u,x)) (clock) :
    let log := responses k b n t a clock
    (log.filterMap signed).reverse ++ t.issued = u.issued ∧
      ((log.flatMap direct).map (fun v => Cost.blocks v.length)).sum + t.direct = u.direct := by
  induction n generalizing t a clock with
  | zero => cases done
  | succ n ih =>
    cases a with
    | finish => cases done; exact ⟨rfl,Nat.zero_add _⟩
    | hash bs next =>
      simp only [run] at done
      split at done
      · rename_i ok
        obtain ⟨issued,blocks⟩ := ih done (clock+1)
        simp only [responses,ok,ite_true,List.filterMap_cons,signed,List.flatMap_cons,direct,
          List.singleton_append,List.map_cons,List.sum_cons] at *
        exact ⟨issued,by omega⟩
      · cases done
    | sign req next =>
      simp only [run] at done
      generalize er : (if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)) = res at done ⊢
      split at done
      · cases done
      · rename_i ok
        simp only [responses,er,ok,Bool.false_eq_true,ite_false,List.filterMap_cons,List.flatMap_cons,direct,List.nil_append]
        let now := clock + ((Oracle.sign (query .signing) req.message req.context k (res.2.map (·.counter)) req.randomness).audit evalHash).2.length
        have step := ih done now
        cases ans : Shrincs.sign req.message req.context k.bytes (res.2.map (·.counter)) req.randomness <;>
          simpa only [ans,signed,List.reverse_cons,List.append_assoc,List.singleton_append] using step

/-- A successful WOTS+C signature also publishes the inputs of every
    rejected trial before its winning counter. The verifier itself hashes
    only the winner. Check the exact byte string, including the pinned padding. -/
def publicGrind (pk : StatefulPublicKey) (x : Triple) (a : Bytes) : Bool := Id.run do
  let some (.stateful sig) := decodeSignature x.signature | return false
  let .ok f := boundMessage x.context pk.slRoot x.message | return false
  let digest := messageHash evalHash sig.randomizer pk.seed pk.sfRoot sig.position f
  return (List.range sig.counter.toNat).any fun j => a == grindInput pk.seed sig.position digest j.toUInt16

theorem earlier_counter {pk x s f} (wire : decodeSignature x.signature = some (.stateful s))
    (frame : boundMessage x.context pk.slRoot x.message = .ok f) (j : Nat) (hj : j < s.counter.toNat) :
    publicGrind pk x (grindInput pk.seed s.position
      (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f) j.toUInt16) = true := by
  simp only [publicGrind,wire,frame,Id.run]
  exact List.any_eq_true.mpr ⟨j,List.mem_range.mpr hj,beq_self_eq_true _⟩

def released (pk : StatefulPublicKey) (events : Schedule) : Disclosure := fun past a =>
  events.any fun e => e.1 ≤ past.length && (signed e).any fun x =>
    (inputs evalHash (inspect pk x)).contains a || publicGrind pk x a

def bitcoinSchedule (l b) (A : Adversary n) (e r) :=
  let key := keyFromTape l e
  let gen := Oracle.generateKey (query .keygen)
    key.skSeed key.skPrf key.publicKey.seed l
  responses key b (b.stateful+b.stateless+b.hash+1) {} (A r key.publicKey.bytes) (gen.audit evalHash).2.length

/-- Public replay of a successful response releases its reconstructible WOTS
    chain suffixes and authentication-path hashes at that response boundary. -/
theorem released_iff (pk events past a) : released pk events past a = true ↔
    ∃ e ∈ events, e.1 ≤ past.length ∧ ∃ x, signed e = some x ∧ (a ∈ inputs evalHash (inspect pk x) ∨ publicGrind pk x a = true) := by
  simp [released,List.any_eq_true,Option.any_eq_true]

omit [HashSemantics] in
theorem bitcoin_prefix {l b} {A : Adversary n} {e r ds out tr last}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last)) :
    letI := world last
    let release := released out.1 (bitcoinSchedule l b A e r)
    stopped true release (game l b A e r) ⟨[],ds⟩ [] = .done out tr.reverse ∨
    ∃ before role a d after, tr = before ++ ⟨role,a,d⟩::after ∧
      stopped true release (game l b A e r) ⟨[],ds⟩ [] = .hit before.reverse role a := by
  letI := world last
  simpa only [List.append_nil] using sample_prefix run (released out.1 (bitcoinSchedule l b A e r)) []

end Shrincs.Security.ROM.FirstHidden
