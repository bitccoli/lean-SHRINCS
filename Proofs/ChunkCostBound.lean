import Proofs.FutureDrawFiber

namespace Shrincs.Security.ROM.FirstHidden
open Shared

private theorem inputChunks_le_length_div (a : Bytes) :
    (inputChunks a).length ≤ a.length / 16 := by
  by_cases hlarge : 35 ≤ a.length / 16
  · unfold inputChunks
    exact Nat.le_trans (List.length_filterMap_le _ _) hlarge
  · let n := a.length / 16
    have hn : n ≤ 35 := by omega
    have hsplit : 35 = n + (35 - n) := by omega
    have htail :
        ((List.range (35 - n)).map (n + ·)).filterMap (fun k =>
          let slice := (a.drop (86 + 16*k)).take 16
          if h : slice.length = 16 then some (⟨slice,h⟩ : Node) else none) = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro j hj
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
      have hlen : a.length ≤ 86 + 16 * (n + k) := by
        dsimp [n]
        omega
      have hempty : a.drop (86 + 16 * (n + k)) = [] :=
        List.drop_eq_nil_of_le hlen
      simp [hempty]
    unfold inputChunks
    rw [hsplit,List.range_add,List.filterMap_append,htail]
    simpa [n] using (List.length_filterMap_le
      (fun k =>
        let slice := (a.drop (86 + 16*k)).take 16
        if h : slice.length = 16 then some (⟨slice,h⟩ : Node) else none)
      (List.range n))

/-- Every public byte string has at most four aligned 16-byte candidate
    payloads per charged SHA-256 compression. -/
theorem inputChunks_le_four_blocks (a : Bytes) :
    (inputChunks a).length ≤ 4 * Cost.blocks a.length := by
  have h := inputChunks_le_length_div a
  unfold Cost.blocks
  omega

private theorem chunksList_le_four_blocks (xs : List Bytes) :
    (xs.flatMap inputChunks).length ≤
      4 * (xs.map (fun a => Cost.blocks a.length)).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      have ha := inputChunks_le_four_blocks a
      omega

/-- Cost-weighted target count before charging the actual game's ordinary
    rows, including any public verifier replays. -/
theorem alignedPayloadChunks_le_four_blocks (pref : Trace) :
    (alignedPayloadChunks pref).length ≤
      4 * (((pref.filter fun e => ordinary e.phase).map Entry.input).eraseDups.map
        (fun a => Cost.blocks a.length)).sum := by
  exact chunksList_le_four_blocks _

end Shrincs.Security.ROM.FirstHidden
