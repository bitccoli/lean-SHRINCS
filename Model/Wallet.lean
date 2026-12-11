import Scheme.StatefulSign

namespace Shrincs.Wallet

/-- Per-key state in serialized, rollback-resistant storage. A sealed key has
    exhausted its usable counters or has lost its trustworthy state. -/
inductive Durable where
  | ready (next : UInt64)
  | sealed
  deriving DecidableEq, Repr

structure Reservation where
  counter : UInt64
  leaf : Location
  deriving Repr

def advance (layout : Layout) (q : UInt64) : Durable :=
  if q.toNat + 1 < layout.capacity ∧ q.toNat + 1 < 2^64 then .ready (q + 1) else .sealed

/-- Atomically commit the successor before releasing the reserved counter.
    An abandoned reservation is consumed just like a successful signature. -/
def reserve (layout : Layout) : Durable → Durable × Option Reservation
  | .sealed => (.sealed, none)
  | .ready q =>
    match layout.select q.toNat with
    | none => (.sealed, none)
    | some leaf => (advance layout q, some ⟨q, leaf⟩)

/-- The storage backend serializes this transition per key and releases its
    result only after durable commit. A crash or error after commit burns the slot. -/
def attempt [Monad m] (k : StatefulSecretKey)
    (transact : (Durable → Durable × Option Reservation) → m (Option Reservation))
    (message ctx : Bytes) : m (Except Error Bytes) := do
  match ← transact (reserve k.layout) with
  | none => return .error .statefulUnavailable
  | some r => return signStateful message ctx k r.counter

inductive Event where
  | reserveSlot | restart | loseState
  deriving Repr

/-- Observed reservations for one key. Restart reads the last committed state.
    Complete loss seals the key for stateful use. -/
def reservations (layout : Layout) (state : Durable) : List Event → List Reservation
  | [] => []
  | .restart :: events => reservations layout state events
  | .loseState :: events => reservations layout .sealed events
  | .reserveSlot :: events =>
    let (next, slot) := reserve layout state
    slot.toList ++ reservations layout next events

end Shrincs.Wallet
