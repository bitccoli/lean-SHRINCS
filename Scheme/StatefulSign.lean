import Scheme.StatefulVerify
import Scheme.Fxmss

namespace Shrincs

variable [HashSemantics]

structure StatefulSecretKey where
  skSeed : Node
  skPrf : Node
  layout : Layout
  publicKey : StatefulPublicKey

/-- Decode the 82-byte secret key supplied to the BIP signer. Root consistency
    is a key-generation/import invariant, as in the BIP. -/
def StatefulSecretKey.parse (wire : Bytes) : Except Error StatefulSecretKey := do
  let ⟨bytes, width⟩ ← sized 82 wire
  let skSeed ← sized 16 (bytes.take 16)
  let skPrf ← sized 16 ((bytes.drop 16).take 16)
  let some layout := Layout.parse bytes[64] bytes[65] | throw .invalidFxmssStructure
  let some pk := StatefulPublicKey.parse ((bytes.drop 32).take 32 ++ bytes.drop 66)
    | throw .invalidFxmssStructure
  return ⟨skSeed, skPrf, layout, pk⟩

def StatefulSecretKey.randomizer (k : StatefulSecretKey) (p : Position) (framed : Bytes) : Node :=
  let key := k.skPrf.val ++ List.replicate 48 (255 : UInt8)
  let inner := evalHash (key.map (· ^^^ 0x36) ++ k.publicKey.seed.val ++ p.bytes ++ framed)
  truncate16 (evalHash (key.map (· ^^^ 0x5c) ++ inner.val))

omit [HashSemantics] in
theorem nodes_length (ns : List Node) : (ns.flatMap Subtype.val).length = ns.length * 16 := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.flatMap_cons, List.length_append, n.property, ih, List.length_cons]; omega

namespace WotsC

def secret (k : StatefulSecretKey) (p : Position) (c : Nat) : Node :=
  let adrs := addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32)
  truncate16 (evalHash (paddedSeed k.publicKey.seed ++ adrs ++ k.skSeed.val))

def step (k : StatefulSecretKey) (p : Position) (c s : Nat) : Node → Id Node :=
  chainHash evalHash k.publicKey.seed p c.toUInt32 s.toUInt32

def chains (k : StatefulSecretKey) (p : Position) (c : Nat) : List Nat → List Node
  | [] => []
  | d :: ds => walk (step k p c) 0 (secret k p c) d :: chains k p (c + 1) ds

def publicLeaf (k : StatefulSecretKey) (loc : Location) : Node :=
  let tips := (List.range Params.chainCount).map fun c =>
    Id.run (walk (step k loc.position c) 0 (secret k loc.position c) 15)
  let payload := tips.flatMap Subtype.val
  have hp : payload.length = Params.chainBytes := by
    rw [nodes_length]
    simp [tips, Params.chainBytes, Params.chainCount]
  wotsPkHash evalHash k.publicKey.seed loc.position ⟨payload, hp⟩

/-- Test counters in ascending order. The caller gives exactly 2^16 attempts. -/
def grind (test : UInt16 → Option (List Nat)) (start : Nat) : Nat → Option (UInt16 × List Nat)
  | 0 => none
  | fuel + 1 =>
    match test start.toUInt16 with
    | some digits => some (start.toUInt16, digits)
    | none => grind test (start + 1) fuel

def digitsAt (seed : Node) (p : Position) (digest : Digest) (counter : UInt16) :=
  wotsDigits (grindHash evalHash seed p digest counter)

end WotsC

def StatefulSecretKey.treeRoot (k : StatefulSecretKey) :=
  Fxmss.value k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed Fxmss.root k.layout.depth

def StatefulSignature.bytes (s : StatefulSignature) : Bytes :=
  let width := (min s.position.location.depth Params.indexBits + 7) / 8
  [s.position.height] ++ s.randomizer.val ++ beBytes width s.position.index.toNat ++
    beBytes 2 s.counter.toNat ++ s.chains.flatMap Subtype.val ++ s.path.flatMap Subtype.val

def signAt (k : StatefulSecretKey) (loc : Location) (framed : Bytes) : Except Error Bytes := do
  let p := loc.position
  let pk := k.publicKey
  let r := k.randomizer p framed
  let digest := messageHash evalHash r pk.seed pk.sfRoot p framed
  let some (counter, ds) := WotsC.grind (WotsC.digitsAt pk.seed p digest) 0 65536
    | throw .wotsCGrindExhausted
  let some path := Fxmss.opening k.layout.shape (WotsC.publicLeaf k) pk.seed loc Fxmss.root k.layout.depth
    | throw .invalidFxmssStructure
  return (StatefulSignature.mk p r counter (WotsC.chains k p 0 ds) path).bytes

/-- Stateful-only entry point. The caller handles stateless dispatch when no slot is available. -/
def signStateful (message ctx : Bytes) (k : StatefulSecretKey) (q : UInt64) : Except Error Bytes := do
  let framed ← boundMessage ctx k.publicKey.slRoot message
  let some loc := k.layout.select q.toNat | throw .statefulUnavailable
  signAt k loc framed

/-- Wire-key API for the stateful branch. Missing or exhausted state signals the
    caller to dispatch to the stateless component. -/
def signStatefulBytes (message ctx key : Bytes) (counter : Option UInt64) : Except Error Bytes := do
  if ctx.length > 255 then throw .contextTooLong
  let k ← StatefulSecretKey.parse key
  let some q := counter | throw .statefulUnavailable
  signStateful message ctx k q

end Shrincs
