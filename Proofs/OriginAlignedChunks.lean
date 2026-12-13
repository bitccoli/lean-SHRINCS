import Proofs.FutureChunkWitness
import Proofs.FullNodeSources

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- An aligned node in an addressed SHA input is one of the candidates
    counted by the future-draw bound. -/
theorem addressed_node_slice (pre payload : Bytes) (slot : Nat)
    (prefixLen : pre.length = 86) :
    ((pre ++ payload).drop (86 + 16*slot)).take 16 =
      (payload.drop (16*slot)).take 16 := by
  rw [show 86 + 16*slot = pre.length + 16*slot by omega]
  rw [List.drop_append]
  have dropPre : pre.drop (pre.length + 16*slot) = [] :=
    List.drop_eq_nil_of_le (by omega)
  simp [dropPre]

/-- A packed list of 16-byte nodes exposes node `slot` at the corresponding
    aligned position, including the 10-, 32-, and 35-node hash inputs. -/
theorem node_list_aligned_slice (nodes : List Node) (slot : Nat)
    (inRange : slot < nodes.length) :
    (((nodes.flatMap Subtype.val).drop (16*slot)).take 16) =
      nodes[slot].val := by
  induction nodes generalizing slot with
  | nil => simp at inRange
  | cons head rest ih =>
      cases slot with
      | zero =>
          simp [head.property]
      | succ j =>
          have inside : j < rest.length := by simpa using inRange
          have step : 16 * (j+1) = head.val.length + 16*j := by
            simp [head.property]; omega
          simp only [List.flatMap_cons]
          rw [step,List.drop_append]
          have dropHead : head.val.drop (head.val.length + 16*j) = [] :=
            List.drop_eq_nil_of_le (by omega)
          simpa [dropHead] using ih j inside

theorem addressed_node_first (pre : Bytes) (node : Node) (tail : Bytes)
    (prefixLen : pre.length = 86) :
    ((pre ++ node.val ++ tail).drop 86).take 16 = node.val := by
  rw [show 86 = pre.length by omega]
  simp [node.property]

theorem addressed_node_second (pre : Bytes) (left right : Node)
    (tail : Bytes) (prefixLen : pre.length = 86) :
    ((pre ++ left.val ++ right.val ++ tail).drop (86+16)).take 16 =
      right.val := by
  rw [show 86+16 = (pre ++ left.val).length by
    simp [prefixLen,left.property]]
  rw [List.append_assoc]
  rw [List.drop_append]
  have dropPre : pre.drop (pre.length + left.val.length) = [] :=
    List.drop_eq_nil_of_le (by omega)
  simp [right.property]

/-- The byte-provenance expression for a stateful chain has exactly the
    counted first-node slice. -/
theorem sf_chain_origin_aligned (k : StatefulSecretKey) (tr : Trace)
    (p : Position) (chain step : UInt32) (previous : Nat)
    (available : previous < tr.length) :
    (((sfChainOrigin p chain step previous).eval k tr).drop 86).take 16 =
      (truncate16 tr[previous].output).val := by
  rw [sf_chain_exact k tr p chain step previous available]
  have preLen : (paddedSeed k.publicKey.seed ++
      addressBytes p (.chain chain step)).length = 86 := by simp
  simpa only [List.append_nil,List.append_assoc] using
    addressed_node_first (paddedSeed k.publicKey.seed ++
      addressBytes p (.chain chain step))
      (truncate16 tr[previous].output) [] preLen

/-- The stateless chain input uses the same aligned predecessor slot. -/
theorem sl_chain_origin_aligned (k : StatefulSecretKey) (tr : Trace)
    (site : Stateless.Site) (chain step previous : Nat)
    (available : previous < tr.length) :
    (((slChainOrigin site chain step previous).eval k tr).drop 86).take 16 =
      (truncate16 tr[previous].output).val := by
  rw [sl_chain_exact k tr site chain step previous available]
  have preLen : (paddedSeed k.publicKey.seed ++
      statelessAddressBytes site.position
        (.chain site.keypair.toUInt32 chain.toUInt32 step.toUInt32)).length = 86 := by simp
  simpa only [List.append_nil,List.append_assoc] using
    addressed_node_first (paddedSeed k.publicKey.seed ++
      statelessAddressBytes site.position
        (.chain site.keypair.toUInt32 chain.toUInt32 step.toUInt32))
      (truncate16 tr[previous].output) [] preLen

/-- A stateful Merkle parent exposes each child at its own counted slot. -/
theorem sf_parent_origin_aligned (k : StatefulSecretKey) (tr : Trace)
    (p : Position) (left right : Nat)
    (hl : left < tr.length) (hr : right < tr.length) :
    (((sfParentOrigin p left right).eval k tr).drop 86).take 16 =
        (truncate16 tr[left].output).val ∧
    (((sfParentOrigin p left right).eval k tr).drop (86+16)).take 16 =
        (truncate16 tr[right].output).val := by
  rw [sf_parent_exact k tr p left right hl hr]
  have preLen : (paddedSeed k.publicKey.seed ++ addressBytes p .tree).length = 86 := by
    simp
  constructor
  · simpa only [List.append_assoc] using
      addressed_node_first (paddedSeed k.publicKey.seed ++ addressBytes p .tree)
        (truncate16 tr[left].output) (truncate16 tr[right].output).val preLen
  · simpa only [List.append_nil,List.append_assoc] using
      addressed_node_second (paddedSeed k.publicKey.seed ++ addressBytes p .tree)
        (truncate16 tr[left].output) (truncate16 tr[right].output) [] preLen

/-- The stateless XMSS parent has the same two aligned child positions. -/
theorem sl_parent_origin_aligned (k : StatefulSecretKey) (tr : Trace)
    (p : Position) (height index left right : Nat)
    (hl : left < tr.length) (hr : right < tr.length) :
    (((slParentOrigin p height index left right).eval k tr).drop 86).take 16 =
        (truncate16 tr[left].output).val ∧
    (((slParentOrigin p height index left right).eval k tr).drop (86+16)).take 16 =
        (truncate16 tr[right].output).val := by
  rw [sl_parent_exact k tr p height index left right hl hr]
  have preLen : (paddedSeed k.publicKey.seed ++
      statelessAddressBytes p (.xmss height.toUInt32 index.toUInt32)).length = 86 := by
    simp
  constructor
  · simpa only [List.append_assoc] using
      addressed_node_first (paddedSeed k.publicKey.seed ++
        statelessAddressBytes p (.xmss height.toUInt32 index.toUInt32))
        (truncate16 tr[left].output) (truncate16 tr[right].output).val preLen
  · simpa only [List.append_nil,List.append_assoc] using
      addressed_node_second (paddedSeed k.publicKey.seed ++
        statelessAddressBytes p (.xmss height.toUInt32 index.toUInt32))
        (truncate16 tr[left].output) (truncate16 tr[right].output) [] preLen

/-- If an earlier ordinary SHA input contains the future draw as its first
    addressed node, it triggers the event counted over all Bitcoin worlds. -/
theorem beforeFreshDraw_match_of_first_node
    {p : Query α} {ds : List Digest} {idx : Nat} {pref : DrawPrefix}
    {out : α} {tr : Trace} {last : Table}
    (stop : beforeFreshDraw p ⟨[],ds⟩ idx = some pref)
    (run : p.sample ⟨[],ds⟩ = some (out,tr,last))
    (within : idx < ds.length)
    (row : Entry) (earlier : row ∈ tr.take pref.trace.length)
    (pub : ordinary row.phase = true)
    (pre tail : Bytes) (preLen : pre.length = 86)
    (shape : row.input = pre ++ (truncate16 (ds[idx]'within)).val ++ tail) :
    (beforeFreshDraw p ⟨[],ds⟩ idx).any (fun z =>
      decide (truncate16 (ds[idx]'within) ∈ alignedPayloadChunks z.trace)) = true := by
  apply beforeFreshDraw_match_of_prior_sampled_row stop run within
    row earlier pub 0 (by omega)
  rw [shape]
  exact addressed_node_first pre (truncate16 (ds[idx]'within)) tail preLen

/-- The second Merkle child has the next aligned 16-byte position. -/
theorem beforeFreshDraw_match_of_second_node
    {p : Query α} {ds : List Digest} {idx : Nat} {pref : DrawPrefix}
    {out : α} {tr : Trace} {last : Table}
    (stop : beforeFreshDraw p ⟨[],ds⟩ idx = some pref)
    (run : p.sample ⟨[],ds⟩ = some (out,tr,last))
    (within : idx < ds.length)
    (row : Entry) (earlier : row ∈ tr.take pref.trace.length)
    (pub : ordinary row.phase = true)
    (pre tail : Bytes) (left : Node) (preLen : pre.length = 86)
    (shape : row.input = pre ++ left.val ++
      (truncate16 (ds[idx]'within)).val ++ tail) :
    (beforeFreshDraw p ⟨[],ds⟩ idx).any (fun z =>
      decide (truncate16 (ds[idx]'within) ∈ alignedPayloadChunks z.trace)) = true := by
  apply beforeFreshDraw_match_of_prior_sampled_row stop run within
    row earlier pub 1 (by omega)
  rw [shape]
  exact addressed_node_second pre left (truncate16 (ds[idx]'within)) tail preLen

/-- The general packed-node bridge covers FORS roots and WOTS public-key
    blocks as well as the two-child Merkle case. -/
theorem beforeFreshDraw_match_of_node_list
    {p : Query α} {ds : List Digest} {idx : Nat} {pref : DrawPrefix}
    {out : α} {tr : Trace} {last : Table}
    (stop : beforeFreshDraw p ⟨[],ds⟩ idx = some pref)
    (run : p.sample ⟨[],ds⟩ = some (out,tr,last))
    (within : idx < ds.length)
    (row : Entry) (earlier : row ∈ tr.take pref.trace.length)
    (pub : ordinary row.phase = true)
    (pre : Bytes) (nodes : List Node) (slot : Nat)
    (preLen : pre.length = 86) (slotBound : slot < 35)
    (nodeBound : slot < nodes.length)
    (shape : row.input = pre ++ nodes.flatMap Subtype.val)
    (selected : nodes[slot] = truncate16 (ds[idx]'within)) :
    (beforeFreshDraw p ⟨[],ds⟩ idx).any (fun z =>
      decide (truncate16 (ds[idx]'within) ∈ alignedPayloadChunks z.trace)) = true := by
  apply beforeFreshDraw_match_of_prior_sampled_row stop run within
    row earlier pub slot slotBound
  rw [shape,addressed_node_slice pre _ slot preLen,
    node_list_aligned_slice nodes slot nodeBound,selected]

/-- A stateless WOTS chain's constructor-selected predecessor is an exact
    future-draw witness whenever the ordinary query precedes that draw. -/
theorem beforeFreshDraw_match_of_sl_chain_origin
    {p : Query α} {ds : List Digest} {idx : Nat} {pref : DrawPrefix}
    {out : α} {tr : Trace} {last : Table}
    (stop : beforeFreshDraw p ⟨[],ds⟩ idx = some pref)
    (run : p.sample ⟨[],ds⟩ = some (out,tr,last))
    (within : idx < ds.length)
    (k : StatefulSecretKey) (site : Stateless.Site)
    (chain step previous : Nat) (available : previous < tr.length)
    (row : Entry) (earlier : row ∈ tr.take pref.trace.length)
    (pub : ordinary row.phase = true)
    (shape : row.input = (slChainOrigin site chain step previous).eval k tr)
    (tape : tr[previous].output = ds[idx]'within) :
    (beforeFreshDraw p ⟨[],ds⟩ idx).any (fun z =>
      decide (truncate16 (ds[idx]'within) ∈ alignedPayloadChunks z.trace)) = true := by
  apply beforeFreshDraw_match_of_prior_sampled_row stop run within
    row earlier pub 0 (by omega)
  rw [shape,sl_chain_origin_aligned k tr site chain step previous available,tape]

/-- The analogous XMSS parent bridge covers either full child node. -/
theorem beforeFreshDraw_match_of_sl_parent_origin
    {p : Query α} {ds : List Digest} {idx : Nat} {pref : DrawPrefix}
    {out : α} {tr : Trace} {last : Table}
    (stop : beforeFreshDraw p ⟨[],ds⟩ idx = some pref)
    (run : p.sample ⟨[],ds⟩ = some (out,tr,last))
    (within : idx < ds.length)
    (k : StatefulSecretKey) (site : Position) (height index left right : Nat)
    (hl : left < tr.length) (hr : right < tr.length)
    (row : Entry) (earlier : row ∈ tr.take pref.trace.length)
    (pub : ordinary row.phase = true)
    (choice : tr[left].output = ds[idx]'within ∨
      tr[right].output = ds[idx]'within)
    (shape : row.input =
      (slParentOrigin site height index left right).eval k tr) :
    (beforeFreshDraw p ⟨[],ds⟩ idx).any (fun z =>
      decide (truncate16 (ds[idx]'within) ∈ alignedPayloadChunks z.trace)) = true := by
  rcases choice with tape | tape
  · apply beforeFreshDraw_match_of_prior_sampled_row stop run within
      row earlier pub 0 (by omega)
    rw [shape,(sl_parent_origin_aligned k tr site height index left right hl hr).1,tape]
  · apply beforeFreshDraw_match_of_prior_sampled_row stop run within
      row earlier pub 1 (by omega)
    rw [shape,(sl_parent_origin_aligned k tr site height index left right hl hr).2,tape]

end Shrincs.Security.ROM.FirstHidden
