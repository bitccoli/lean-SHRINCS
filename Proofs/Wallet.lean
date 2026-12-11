import Model.Wallet
import Proofs.LeafSelection

namespace Shrincs.Wallet

@[simp] theorem sealed_reservations (l : Layout) (es : List Event) :
    reservations l .sealed es = [] := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [reservations, reserve, ih]

def atOrAbove : Durable → Nat → Prop
  | .ready floor, q => floor.toNat ≤ q
  | .sealed, _ => False

private theorem advance_strict {l : Layout} {q : UInt64} {n : Nat}
    (h : atOrAbove (advance l q) n) : q.toNat < n := by
  unfold advance at h
  split at h
  · rename_i bounds
    change (q + 1).toNat ≤ n at h
    simp [UInt64.toNat_add, Nat.mod_eq_of_lt bounds.2] at h
    omega
  · contradiction

private theorem trace_invariant (l : Layout) (state : Durable) (events : List Event) :
    let rs := reservations l state events
    (rs.map (fun r => r.leaf.position)).Nodup ∧
      ∀ r ∈ rs, atOrAbove state r.counter.toNat ∧ l.select r.counter.toNat = some r.leaf := by
  induction events generalizing state with
  | nil => simp [reservations]
  | cons e es ih =>
    cases e with
    | restart => exact ih state
    | loseState => simp [reservations]
    | reserveSlot =>
      cases state with
      | sealed => simp
      | ready q =>
        cases hs : l.select q.toNat with
        | none => simp [reservations, reserve, hs]
        | some leaf =>
          obtain ⟨fresh, lower⟩ := ih (advance l q)
          simp only [reservations, reserve, hs, Option.toList_some, List.singleton_append,
            List.map_cons, List.nodup_cons, List.mem_cons]
          refine ⟨⟨?_, fresh⟩, ?_⟩
          · intro member
            obtain ⟨r, hr, same⟩ := List.mem_map.mp member
            have ⟨hfloor, hsel⟩ := lower r hr
            have eq := l.selected_position_unique hsel hs same
            have := advance_strict hfloor
            omega
          · intro r hr
            rcases hr with rfl | hr
            · exact ⟨Nat.le_refl _, hs⟩
            · obtain ⟨hfloor, hsel⟩ := lower _ hr
              exact ⟨Nat.le_of_lt (advance_strict hfloor), hsel⟩

/-- For any initial durable counter and any history of reservations, crashes
    followed by restart, and state loss, the physical leaf addresses are distinct. -/
theorem reserved_leaves_nodup (l : Layout) (initial : Durable) (events : List Event) :
    ((reservations l initial events).map (fun r => r.leaf.position)).Nodup :=
  (trace_invariant l initial events).1

end Shrincs.Wallet
