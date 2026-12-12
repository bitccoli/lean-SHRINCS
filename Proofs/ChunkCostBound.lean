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

/-- Adding previously queried inputs preserves the deduplicated input set. -/
theorem eraseDups_append_subset_perm (xs ys : List Bytes)
    (sub : ys ⊆ xs) :
    (xs ++ ys).eraseDups.Perm xs.eraseDups := by
  apply (List.perm_ext_iff_of_nodup
    (eraseDups_nodup_bytes (xs ++ ys)) (eraseDups_nodup_bytes xs)).2
  intro a
  simp only [List.mem_eraseDups,List.mem_append]
  constructor
  · intro member
    rcases member with already | replay
    · exact already
    · exact sub replay
  · exact Or.inl

/-- Replaying inputs already present in a public query list does not increase
    its deduplicated SHA-256 compression charge. -/
theorem eraseDups_append_subset_cost (xs ys : List Bytes)
    (sub : ys ⊆ xs) :
    (((xs ++ ys).eraseDups).map (fun a => Cost.blocks a.length)).sum =
      ((xs.eraseDups).map (fun a => Cost.blocks a.length)).sum := by
  exact ((eraseDups_append_subset_perm xs ys sub).map
    (fun a => Cost.blocks a.length)).sum_nat

/-- The aligned-payload target count is also unchanged by such a replay. -/
theorem eraseDups_append_subset_chunks (xs ys : List Bytes)
    (sub : ys ⊆ xs) :
    ((xs ++ ys).eraseDups.flatMap inputChunks).length =
      (xs.eraseDups.flatMap inputChunks).length := by
  exact ((eraseDups_append_subset_perm xs ys sub).flatMap_right inputChunks).length_eq

/-- An ordinary replay adds no aligned-payload candidates when all its raw
    inputs occurred in the earlier ordinary trace. -/
theorem alignedPayloadChunks_append_replay (before replay : Trace)
    (ordinaryReplay : ∀ entry ∈ replay, ordinary entry.phase = true)
    (already : (replay.map Entry.input) ⊆
      ((before.filter fun entry => ordinary entry.phase).map Entry.input)) :
    (alignedPayloadChunks (before ++ replay)).length =
      (alignedPayloadChunks before).length := by
  have replayFilter : replay.filter (fun entry => ordinary entry.phase) = replay := by
    exact List.filter_eq_self.mpr ordinaryReplay
  simp only [alignedPayloadChunks,List.filter_append,replayFilter,List.map_append]
  exact eraseDups_append_subset_chunks _ _ already

end Shrincs.Security.ROM.FirstHidden
