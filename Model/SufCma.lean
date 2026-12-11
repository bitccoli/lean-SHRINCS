import Statements.VerificationCost
import Proofs.Wallet

namespace Shrincs.Security

variable [HashSemantics]

@[ext] structure Triple where
  context : Bytes
  message : Bytes
  signature : Bytes
  deriving DecidableEq

structure Request where
  context : Bytes
  message : Bytes
  /-- False requests stateless signing even if a reservation is available. -/
  reserve : Bool
  randomness : Option Node

/-- Classical adaptive oracle program. Private coins select a program before key generation. -/
inductive Program where
  | finish (candidate : Triple)
  | hash (input : Bytes) (next : Digest → Program)
  | sign (request : Request) (next : Except Error Bytes → Program)

/-- Per-key signing attempts and adversarial SHA-256 compressions, including final verification. -/
structure Budget where
  stateful : Nat
  stateless : Nat
  hash : Nat

structure Transcript where
  issued : List Triple := []
  wallet : Wallet.Durable := .ready 0
  stateful : Nat := 0
  stateless : Nat := 0
  direct : Nat := 0

def Transcript.fresh (t : Transcript) (x : Triple) : Bool := decide (x ∉ t.issued)

/-- The public key and all responses are visible. Signing errors consume their
    reservation and attempt. An exhausted reservation request takes the stateless path. -/
def run (k : StatefulSecretKey) (limit : Budget) : Nat → Transcript → Program → Option (Transcript × Triple)
  | 0, _, _ => none
  | _+1, t, .finish x => some (t,x)
  | fuel+1, t, .hash bs next =>
    let used := t.direct + Cost.blocks bs.length
    if used ≤ limit.hash then run k limit fuel {t with direct := used} (next (evalHash bs)) else none
  | fuel+1, t, .sign req next =>
    let reservation := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)
    let sf := t.stateful + reservation.2.isSome.toNat
    let sl := t.stateless + reservation.2.isNone.toNat
    if sf > limit.stateful || sl > limit.stateless then none
    else
      let result := Shrincs.sign req.message req.context k.bytes (reservation.2.map (·.counter)) req.randomness
      let log := match result with
        | .error _ => t.issued
        | .ok sig => ⟨req.context,req.message,sig⟩ :: t.issued
      run k limit fuel {t with wallet := reservation.1, issued := log, stateful := sf, stateless := sl} (next result)

def keyFromTape (layout : Layout) (e : Fin (2^384)) :=
  let node := fun x => (⟨beBytes 16 x, beBytes_length ..⟩ : Node)
  generateKey (node (e.val / 2^256)) (node (e.val / 2^128)) (node e.val) layout

abbrev Adversary (coins : Nat) := Fin coins → Bytes → Program

def play (l : Layout) (b : Budget) (A : Adversary coins) (e : Fin (2^384)) (r : Fin coins) :=
  let k := keyFromTape l e
  run k b (b.stateful+b.stateless+b.hash+1) {} (A r k.publicKey.bytes)

def charged (limit : Budget) (t : Transcript) (verificationCost : Nat) : Bool :=
  t.stateful ≤ limit.stateful && t.stateless ≤ limit.stateless && t.direct + verificationCost ≤ limit.hash

def within (b : Budget) (pk : StatefulPublicKey) (t : Transcript) (x : Triple) : Bool :=
  charged b t (Cost.verify .cold x.message x.signature x.context pk.bytes).2

def wins (b : Budget) (pk : StatefulPublicKey) (t : Transcript) (x : Triple) : Bool :=
  let (ok,cost) := Cost.verify .cold x.message x.signature x.context pk.bytes
  charged b t cost && t.fresh x && ok

theorem wins_iff {b pk t x} : wins b pk t x = true ↔
    within b pk t x = true ∧ t.fresh x = true ∧ Shrincs.verify x.message x.signature x.context pk.bytes = true := by
  simp only [wins,within,Bool.and_eq_true,Cost.erase_cost,and_assoc]

def trial (l : Layout) (b : Budget) (A : Adversary coins)
    (event : StatefulSecretKey → Transcript → Triple → Bool) (e : Fin (2^384)) (r : Fin coins) :=
  match play l b A e r with
  | none => false
  | some (t,x) => event (keyFromTape l e) t x

def tapes (coins : Nat) :=
  (List.finRange (2^384)).flatMap fun e => (List.finRange coins).map (e, ·)

/-- Exact event counts on independent uniform entropy and adversary tapes.
    The common denominator is 2^384 times the number of private tapes. -/
def countRuns (l : Layout) (b : Budget) (A : Adversary coins)
    (event : StatefulSecretKey → Transcript → Triple → Bool) : Nat :=
  (tapes coins).countP fun (e,r) => trial l b A event e r

def winsCount (l : Layout) (b : Budget) (A : Adversary coins) :=
  countRuns l b A (fun k => wins b k.publicKey)

end Shrincs.Security
