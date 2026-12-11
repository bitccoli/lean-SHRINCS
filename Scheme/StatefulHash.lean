import Scheme.Types
import ThirdParty.LeanSVM.Sha256

namespace Shrincs

/-- Interpret the same hash calls concretely or with a compression count. -/
abbrev Hash (m : Type → Type) := Bytes → m Digest

def sha256 : Hash Id := fun b => ⟨LeanSVM.Sha256.hash b, LeanSVM.Sha256.hash_length b⟩

/-- Cold SHA-256 calls. Each framed input includes the seed block in full. -/
def countedSha256 : Hash (StateM Nat) := fun b => do
  modify (· + (b.length + 9 + 63) / 64)
  return sha256 b

inductive StatefulRole where
  | chain (chainIndex step : UInt32)
  | wotsPk
  | tree
  | grind
  deriving Repr

def Position.bytes (p : Position) : Bytes := p.height :: LeanSVM.Sha256.u64ToBeBytes p.index

def addressBytes (p : Position) (role : StatefulRole) : Bytes :=
  let (tag, w2, w3) : UInt8 × UInt32 × UInt32 := match role with
    | .chain chainIndex step => (16, chainIndex, step)
    | .wotsPk => (17, 0, 0)
    | .tree   => (18, 0, 0)
    | .grind  => (22, 0, 0)
  p.bytes ++ [tag] ++ List.replicate 4 0 ++
    LeanSVM.Sha256.u32ToBeBytes w2 ++ LeanSVM.Sha256.u32ToBeBytes w3

def paddedSeed (seed : Node) : Bytes := seed.val ++ List.replicate 48 0

private def truncate16 (d : Digest) : Node :=
  ⟨d.val.take 16, by simp [List.length_take, d.property]⟩

variable {m : Type → Type} [Monad m]

private def tweaked (hash : Hash m) (seed : Node) (p : Position) (role : StatefulRole)
    (payload : Bytes) : m Node :=
  truncate16 <$> hash (paddedSeed seed ++ addressBytes p role ++ payload)

def chainHash (hash : Hash m) (seed : Node) (p : Position) (chain step : UInt32)
    (value : Node) : m Node :=
  tweaked hash seed p (.chain chain step) value.val

def wotsPkHash (hash : Hash m) (seed : Node) (p : Position)
    (tips : SizedBytes Params.chainBytes) : m Node :=
  tweaked hash seed p .wotsPk tips.val

def parentHash (hash : Hash m) (seed : Node) (parent : Position) (left right : Node) : m Node :=
  tweaked hash seed parent .tree (left.val ++ right.val)

def grindInput (seed : Node) (p : Position) (digest : Digest) (counter : UInt16) : Bytes :=
  paddedSeed seed ++ (addressBytes p .grind).take 10 ++ digest.val ++ List.replicate 8 (0 : UInt8) ++
    [(counter >>> 8).toUInt8, counter.toUInt8]

def grindHash (hash : Hash m) (seed : Node) (p : Position) (digest : Digest)
    (counter : UInt16) : m Node :=
  truncate16 <$> hash (grindInput seed p digest counter)

def wotsDigits (word : Node) : Option (List Nat) :=
  let digits := word.val.flatMap fun byte => [byte.toNat / 16, byte.toNat % 16]
  if digits.sum = Params.targetSum then some digits else none

def boundMessage (ctx : Bytes) (slRoot : Node) (msg : Bytes) : Except Error Bytes :=
  if ctx.length > 255 then .error .contextTooLong
  else if msg.length > Params.maxMessageBytes then .error .messageTooLong
  else .ok ([0, ctx.length.toUInt8] ++ ctx ++ slRoot.val ++ msg)

/-- H_msg_sf consumes the already framed message, including its stateless root. -/
def messageHash (hash : Hash m) (randomizer seed sfRoot : Node) (p : Position)
    (bound : Bytes) : m Digest := do
  let rSeed := randomizer.val ++ seed.val
  let inner ← hash (rSeed ++ sfRoot.val ++ p.bytes ++ bound)
  hash (rSeed ++ inner.val ++ p.bytes)

end Shrincs
