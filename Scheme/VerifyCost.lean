import Scheme.Hybrid

namespace Shrincs.Cost

variable [HashSemantics]

/-- One extra compression per addressed hash when the padded public seed is hashed cold. -/
inductive SeedMode where | cached | cold deriving Repr, DecidableEq

def SeedMode.extra : SeedMode → Nat | .cached => 0 | .cold => 1

def blocks (bytes : Nat) := (bytes + 72) / 64

/-- The credit applies only at a seeded primitive, never to a message hash. -/
def metered (credit : Nat) : Hash (StateM Nat) := fun b n =>
  (evalHash b, n + (blocks b.length - credit))

def seeded (mode : SeedMode) := metered (1 - mode.extra)

def stateful (mode : SeedMode) (pk : StatefulPublicKey) (s : StatefulSignature)
    (framed : Bytes) : StateM Nat Bool := do
  let digest ← messageHash (metered 0) s.randomizer pk.seed pk.sfRoot s.position framed
  let some leaf ← WotsC.recover (seeded mode) pk.seed s.position digest s.counter s.chains
    | return false
  return (← rootFromPath (seeded mode) pk.seed s.position leaf s.path).val == pk.sfRoot.val

open Stateless in
def tweak (mode : SeedMode) (seed : Node) (p : Position) (role : StatelessRole) (payload : Bytes) :
    StateM Nat Node := truncate16 <$> seeded mode (paddedSeed seed ++ statelessAddressBytes p role ++ payload)

/-- Interpret the same ordered Merkle step with a counted branch. -/
def climb (branch : Nat → Nat → Node → Node → StateM Nat Node) (h i : Nat) (v : Node) :
    List Node → StateM Nat Node
  | [] => pure v
  | x :: xs => do
    let parent := branch (h+1) (i/2)
    let next ← if i%2 = 0 then parent v x else parent x v
    climb branch (h+1) (i/2) next xs

open Stateless

def xmss (mode : SeedMode) (seed : Node) (s : Site) (msg : Node) (sig : List Node) : StateM Nat Node := do
  let tips ← WotsC.endpoints (fun c j v => tweak mode seed s.position
    (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32) v.val) 0 (twDigits msg) (sig.take 35)
  let leaf ← tweak mode seed s.position (.wotsPk s.keypair.toUInt32) (tips.flatMap Subtype.val)
  climb (fun h i l r => tweak mode seed s.position (.xmss h.toUInt32 i.toUInt32) (l.val ++ r.val))
    0 s.keypair leaf (sig.drop 35)

def forest (mode : SeedMode) (seed : Node) (s : Site) :
    List Nat → List Node → StateM Nat (List Node)
  | i :: is, secret :: rest => do
    let hashNode := fun (h j : Nat) (bs : Bytes) => tweak mode seed s.position
      (.forsTree s.keypair.toUInt32 h.toUInt32 j.toUInt32) bs
    let leaf ← hashNode 0 i secret.val
    let root ← climb (fun h j l r => hashNode h j (l.val ++ r.val)) 0 i leaf (rest.take Params.forsHeight)
    return root :: (← forest mode seed s is (rest.drop Params.forsHeight))
  | _, _ => pure []

def layers (mode : SeedMode) (seed msg : Node) (sig : List Node) : List Site → StateM Nat Node
  | [] => pure msg
  | s :: ss => do
    let root ← xmss mode seed s msg (sig.take 44)
    layers mode seed root (sig.drop 44) ss

def stateless (mode : SeedMode) (pk : StatefulPublicKey) (s : Stateless.Signature)
    (framed : Bytes) : StateM Nat Bool := do
  let pre := s.r.val ++ pk.seed.val
  let inner ← metered 0 (pre ++ pk.slRoot.val ++ framed)
  let digest ← metered 0 (pre ++ inner.val ++ [0,0,0,0])
  let sel := selectDigest digest
  let roots ← forest mode pk.seed sel.bottom sel.indices s.fors.val
  let msg ← tweak mode pk.seed sel.bottom.position (.forsRoots sel.bottom.keypair.toUInt32)
    (roots.flatMap Subtype.val)
  return (← layers mode pk.seed msg s.ht.val sel.sites).val == pk.slRoot.val

def statefulWire (mode : SeedMode) (msg sig ctx key : Bytes) : StateM Nat Bool := do
  if ctx.length > 255 then return false
  let some pk := StatefulPublicKey.parse key | return false
  let some s := parseStateful sig | return false
  let .ok framed := boundMessage ctx pk.slRoot msg | return false
  stateful mode pk s framed

def statelessWire (mode : SeedMode) (msg body ctx key : Bytes) : StateM Nat Bool := do
  let some pk := StatefulPublicKey.parse key | return false
  let .ok framed := boundMessage ctx pk.sfRoot msg | return false
  let some s := parseStatelessBody body | return false
  stateless mode pk s framed

def verify (mode : SeedMode) (msg sig ctx key : Bytes) : Bool × Nat :=
  match sig with
  | 255 :: body => statelessWire mode msg body ctx key 0
  | _ => statefulWire mode msg sig ctx key 0

end Shrincs.Cost
