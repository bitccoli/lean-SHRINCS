import Proofs.QuantumMeasurement
import Model.SufCma

namespace Shrincs.Security.MultiKey
open Quantum

/-- Known outcomes of classical signing calls determine the later circuit.
    Measurement can also control signing, subsequent addresses and the target. -/
inductive Circuit (users width : Nat) where
  | finish (key : Fin users) (candidate : Triple)
  | gate (g : Gate width) (next : Circuit users width)
  | measure (bit : Wave width → Bool → Wave width)
      (linear : ∀ v w r, bit (add width v w) r = add width (bit v r) (bit w r))
      (norm : ∀ v, mass width (bit v false) + mass width (bit v true) = mass width v)
      (next : Bool → Circuit users width)
  | query (encode : Nat → Bytes) (next : Circuit users width)
  | sign (key : Fin users) (req : Request) (next : Except Error Bytes → Circuit users width)

/-- The measured comparison uses the same function, signing responses and
    local gates. Only the address of each coherent query is measured. -/
inductive Experiment (users base addr : Nat) where
  | prize (winner : Option (Fin users)) (padding : Nat)
  | gate (g : Gate (base+addr)) (next : Experiment users base addr)
  | split (op : Bool → Wave (base+addr) → Wave (base+addr))
      (lin : ∀ r v w, op r (add _ v w) = add _ (op r v) (op r w))
      (norm : ∀ v, mass _ (op false v) + mass _ (op true v) = mass _ v)
      (next : Bool → Experiment users base addr)
  | query (g : Gate (base+addr)) (next : Experiment users base addr)
  | classical (next : Experiment users base addr)

variable [HashSemantics]

/-- One per-key classical signing transition shared with the wire game. -/
def signStep (k : StatefulSecretKey) (b : Budget) (t : Transcript) (req : Request) :
    Option (Transcript × Except Error Bytes) := do
  let res := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)
  let sf := t.stateful + res.2.isSome.toNat
  let sl := t.stateless + res.2.isNone.toNat
  if sf > b.stateful || sl > b.stateless then none else
    let ans := Shrincs.sign req.message req.context k.bytes (res.2.map (·.counter)) req.randomness
    let issued := match ans with
      | .error _ => t.issued
      | .ok sig => ⟨req.context,req.message,sig⟩ :: t.issued
    return ({t with wallet := res.1,stateful := sf,stateless := sl, issued},ans)

theorem sign_refines k b t req next fuel :
    run k b (fuel+1) t (.sign req next) =
      (signStep k b t req).bind (fun (u,ans) => run k b fuel u (next ans)) := by
  simp only [run,signStep]; split <;> split <;> rfl

def oracleGate (enc : Nat → Bytes) (work addr : Nat) : Gate (work+256+addr) where
  act := lookup evalHash enc work 256 addr 0
  hadamardScale := false
  linear x y := lookup_add evalHash enc work 256 addr 0 x y
  norm v := by simpa using lookup_norm evalHash enc work 256 addr 0 v

/-- One SHA function is shared by the coherent oracle, all signers and the
    classical final verifier. The coherent query cap is global. Each key has
    its own wallet, signing quotas, freshness ledger and final verification cap. -/
def compile (work addr : Nat) (keys : Fin users → StatefulSecretKey) (b : Fin users → Budget) :
    (rounds calls : Nat) → (Fin users → Transcript) → Circuit users (work+256+addr) →
      Experiment users (work+256) addr
  | 0,_,_,_ => .prize none 0
  | n+1,_,ts,.finish i x => .prize (if wins (b i) (keys i).publicKey (ts i) x then some i else none) (n+1)
  | n+1,q,ts,.gate g next => .gate g (compile work addr keys b n q ts next)
  | n+1,q,ts,.measure op lin norm next =>
    .split (fun r v => op v r) (fun r v w => lin v w r) norm
      (fun r => compile work addr keys b n q ts (next r))
  | n+1,0,_,.query .. => .prize none (n+1)
  | n+1,q+1,ts,.query enc next => .query (oracleGate enc work addr) (compile work addr keys b n q ts next)
  | n+1,q,ts,.sign i req next => match signStep (keys i) (b i) (ts i) req with
    | none => .prize none (n+1)
    | some (updated,ans) => .classical (compile work addr keys b n q
        (fun j => if j = i then updated else ts j) (next ans))

/-- Uniform independent key tapes are the Cartesian product of one Fin
    (2^384) per index. Layout, public key and transcript are indexed by key. -/
def play (layout : Fin users → Layout) (b : Fin users → Budget) (work addr rounds calls : Nat)
    (A : (Fin users → Bytes) → Circuit users (work+256+addr)) (entropy : Fin users → Fin (2^384)) :=
  let keys := fun i => keyFromTape (layout i) (entropy i)
  compile work addr keys b rounds calls (fun _ => {}) (A (fun i => (keys i).publicKey.bytes))

/-- Finite random-function experiment: each address in the support receives
    one independent uniform digest. All keys and all repeated queries use this
    table. Inputs outside the declared support use the supplied extension. -/
@[instance_reducible] def tableOracle (support : List Bytes) (entries : Fin support.length → Digest)
    (outside : Bytes → Digest) : HashSemantics where
  digest a :=
    let i := support.idxOf a
    if h : i < support.length then entries ⟨i,h⟩ else outside a

end Shrincs.Security.MultiKey
