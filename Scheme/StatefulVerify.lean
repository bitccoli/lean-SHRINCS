import Scheme.WotsC

namespace Shrincs

variable [HashSemantics]

structure StatefulSignature where
  position : Position
  randomizer : Node
  counter : UInt16
  chains : List Node
  path : List Node

def readNodes (bytes : Bytes) : Nat → Option (List Node)
  | 0 => if bytes.isEmpty then some [] else none
  | n + 1 => do
    let node ← (sized 16 (bytes.take 16)).toOption
    return node :: (← readNodes (bytes.drop 16) n)

/-- Indicator 255 belongs to the stateless path. The depth fixes every field width. -/
def parseStateful (sig : Bytes) : Option StatefulSignature := do
  let height :: body := sig | none
  let depth := Params.fxmssHeight - height.toNat
  guard (depth > 0)
  let width := (min depth Params.indexBits + 7) / 8
  guard (body.length == 16 + width + 2 + Params.chainBytes + 16 * depth)
  let randomizer ← (sized 16 (body.take 16)).toOption
  let (indexBytes, opening) := (body.drop 16).splitAt width
  let index := fromBytes indexBytes
  guard (index < 2^depth)
  let (counter, rest) := opening.splitAt 2
  let (values, path) := rest.splitAt Params.chainBytes
  return ⟨⟨height, index.toUInt64⟩, randomizer, (fromBytes counter).toUInt16,
    ← readNodes values Params.chainCount, ← readNodes path depth⟩

/-- Consume the index one bit at a time. Above level 64 the remaining index is zero. -/
def rootFromPath [Monad m] (hash : Hash m) (seed : Node) (p : Position) (node : Node) :
    List Node → m Node
  | [] => pure node
  | sibling :: path => do
    let parent : Position := ⟨p.height + 1, p.index >>> 1⟩
    let value ← if p.index &&& 1 == 0 then parentHash hash seed parent node sibling
                else parentHash hash seed parent sibling node
    rootFromPath hash seed parent value path

structure StatefulPublicKey where
  seed : Node
  slRoot : Node
  sfRoot : Node

def StatefulPublicKey.bytes (pk : StatefulPublicKey) : Bytes :=
  pk.seed.val ++ pk.slRoot.val ++ pk.sfRoot.val

def StatefulPublicKey.parse (pk : Bytes) : Option StatefulPublicKey := do
  let seed ← (sized 16 (pk.take 16)).toOption
  let slRoot ← (sized 16 ((pk.drop 16).take 16)).toOption
  let sfRoot ← (sized 16 (pk.drop 32)).toOption
  return ⟨seed, slRoot, sfRoot⟩

/-- Stateful branch of the BIP's byte API, with its message/signature/context/key argument order. -/
def verifyStatefulWith [Monad m] (hash : Hash m) (message sig ctx pk : Bytes) : m Bool := do
  if ctx.length > 255 then return false
  let some key := StatefulPublicKey.parse pk | return false
  let some s := parseStateful sig | return false
  let .ok framed := boundMessage ctx key.slRoot message | return false
  let digest ← messageHash hash s.randomizer key.seed key.sfRoot s.position framed
  let some leaf ← WotsC.recover hash key.seed s.position digest s.counter s.chains | return false
  return (← rootFromPath hash key.seed s.position leaf s.path).val == key.sfRoot.val

def verifyStateful (message sig ctx pk : Bytes) : Bool :=
  Id.run (verifyStatefulWith evalHash message sig ctx pk)

end Shrincs
