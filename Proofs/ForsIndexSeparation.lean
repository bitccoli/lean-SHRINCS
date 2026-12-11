import Proofs.OriginSelectedDAG

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Each FORS tree uses a disjoint 8192-address slice. -/
theorem indexed_fors_blocks_nodup (xs : List Nat)
    (small : ∀ x ∈ xs, x < 8192) :
    (xs.mapIdx fun tree leaf => tree*8192 + leaf).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj equal
  have hi' : i < xs.length := by simpa using hi
  have hj' : j < xs.length := by simpa using hj
  have first := small xs[i] (List.getElem_mem hi')
  have second := small xs[j] (List.getElem_mem hj')
  simp only [List.getElem_mapIdx] at equal
  omega

theorem fors_digits_small (number : Nat) :
    ∀ x ∈ Stateless.digits number 13 10, x < 8192 := by
  intro x mem
  simp only [Stateless.digits] at mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.mod_lt _ (by decide)

theorem selectDigest_fors_indices_nodup (digest : Digest) :
    (Stateless.selectDigest digest).indices.Nodup := by
  change ((Stateless.digits
    (fromBytes (digest.val.take 17) >>> 6) 13 10).mapIdx
      (fun tree leaf => tree*8192 + leaf)).Nodup
  exact indexed_fors_blocks_nodup _
    (fors_digits_small (fromBytes (digest.val.take 17) >>> 6))

theorem selectDigest_fors_index_bucket (digest : Digest) (i : Nat)
    (hi : i < (Stateless.selectDigest digest).indices.length) :
    (Stateless.selectDigest digest).indices[i] / 8192 = i := by
  let positions := Stateless.digits
    (fromBytes (digest.val.take 17) >>> 6) 13 10
  have hi' : i < positions.length := by simpa [positions,Stateless.selectDigest] using hi
  have small : positions[i] < 8192 :=
    fors_digits_small _ positions[i] (List.getElem_mem hi')
  have hil : i < (positions.mapIdx (fun tree leaf => tree*8192 + leaf)).length :=
    by simpa using hi'
  have atIndex :
      (positions.mapIdx (fun tree leaf => tree*8192 + leaf))[i]'hil =
        i*8192 + positions[i]'hi' := by simp
  change (positions.mapIdx (fun tree leaf => tree*8192 + leaf))[i]'hil / 8192 = i
  rw [atIndex]
  omega

end Shrincs.Security.ROM.FirstHidden
