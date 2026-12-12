import Scheme.Address

namespace Shrincs

/-- Interpret the same hash calls concretely or with a compression count. -/
abbrev Hash (m : Type → Type) := Bytes → m Digest

def sha256 : Hash Id := fun b => ⟨LeanSVM.Sha256.hash b, LeanSVM.Sha256.hash_length b⟩

/-- The functional interpretation of the shared byte oracle. Ordinary wire
    APIs use SHA-256. Security proofs may supply a completed lazy table. -/
class HashSemantics where
  digest : Bytes → Digest

instance concreteHashSemantics : HashSemantics := ⟨sha256⟩

def evalHash [h : HashSemantics] : Hash Id := h.digest

/-- Cold SHA-256 calls. Each framed input includes the seed block in full. -/
def countedSha256 : Hash (StateM Nat) := fun b => do
  modify (· + (b.length + 9 + 63) / 64)
  return sha256 b

def paddedSeed (seed : Node) : Bytes := seed.val ++ List.replicate 48 0

def truncate16 (d : Digest) : Node :=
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

theorem wotsPkHash_eq (hash : Hash m) (seed : Node) (p : Position)
    (tips : SizedBytes Params.chainBytes) :
    wotsPkHash hash seed p tips =
      truncate16 <$> hash (paddedSeed seed ++ addressBytes p .wotsPk ++ tips.val) := rfl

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
