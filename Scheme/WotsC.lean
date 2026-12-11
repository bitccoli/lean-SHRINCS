import Scheme.StatefulHash

namespace Shrincs.WotsC

/-- Iterate the addressed chain starting at step `start`, with one call per iteration. -/
def walk [Monad m] (step : Nat → α → m α) (start : Nat) (value : α) : Nat → m α
  | 0 => pure value
  | n + 1 => do
    let next ← step start value
    walk step (start + 1) next n

def remaining (digit : Nat) := 15 - digit

/-- The caller checks the number of chain values against the decoded digits. -/
def endpoints [Monad m] (step : Nat → Nat → Node → m Node) (chain : Nat) :
    List Nat → List Node → m (List Node)
  | digit :: ds, value :: vs => do
    let tip ← walk (step chain) digit value (remaining digit)
    return tip :: (← endpoints step (chain + 1) ds vs)
  | _, _ => pure []

def recover [Monad m] (hash : Hash m) (seed : Node) (p : Position) (digest : Digest)
    (counter : UInt16) (values : List Node) : m (Option Node) := do
  let some digits := wotsDigits (← grindHash hash seed p digest counter) | return none
  if values.length != digits.length then return none
  let step := fun (c s : Nat) => chainHash hash seed p c.toUInt32 s.toUInt32
  let tips ← endpoints step 0 digits values
  let .ok payload := sized Params.chainBytes (tips.flatMap Subtype.val) | return none
  return some (← wotsPkHash hash seed p payload)

end Shrincs.WotsC
