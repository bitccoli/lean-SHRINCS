import Proofs.OriginByteSources

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- All sixteen bytes of a single private source survive into an input
    expression, possibly at shifted positions. -/
def OriginExpr.FullBytes (k : StatefulSecretKey) (tr : Trace)
    (expr : OriginExpr) (source : Nat → ByteSource) : Prop :=
  ∀ offset < 16, ∃ position,
    (position,source offset) ∈ expr.byteSources k tr

theorem OriginExpr.fullBytes_append_left (k : StatefulSecretKey)
    (tr : Trace) (left right : OriginExpr) (source : Nat → ByteSource)
    (full : left.FullBytes k tr source) :
    OriginExpr.FullBytes k tr (.append left right) source := by
  intro offset small
  obtain ⟨position,member⟩ := full offset small
  exact ⟨position,List.mem_append_left _ member⟩

theorem OriginExpr.fullBytes_append_right (k : StatefulSecretKey)
    (tr : Trace) (left right : OriginExpr) (source : Nat → ByteSource)
    (full : right.FullBytes k tr source) :
    OriginExpr.FullBytes k tr (.append left right) source := by
  intro offset small
  obtain ⟨position,member⟩ := full offset small
  exact ⟨position + (left.eval k tr).length,
    List.mem_append_right _ (List.mem_map_of_mem member)⟩

theorem OriginExpr.fullBytes_xor (k : StatefulSecretKey)
    (tr : Trace) (mask : UInt8) (value : OriginExpr)
    (source : Nat → ByteSource)
    (full : value.FullBytes k tr source) :
    OriginExpr.FullBytes k tr (.xor mask value) source := full

/-- Every byte of a 128-bit node prefix contributes to a truncated reply
    expression. This is stronger than merely having an active source. -/
theorem OriginExpr.take16_reply_all_bytes (k : StatefulSecretKey)
    (tr : Trace) (row : Nat) (available : row < tr.length) :
    ∀ offset < 16,
      (offset,ByteSource.reply row offset) ∈
        (OriginExpr.take 16 (.reply row)).byteSources k tr := by
  intro offset small
  simp only [OriginExpr.byteSources,List.mem_filter]
  constructor
  · change (offset,ByteSource.reply row offset) ∈
      (List.range (((tr[row]?).map (fun e => e.output.val.length)).getD 0)).map
        (fun i => (i,ByteSource.reply row i))
    apply List.mem_map_of_mem
    simpa [List.mem_range,List.getElem?_eq_getElem available,
      tr[row].output.property] using (show offset < 32 by omega)
  · simpa using small

theorem OriginExpr.take16_reply_full (k : StatefulSecretKey)
    (tr : Trace) (row : Nat) (available : row < tr.length) :
    OriginExpr.FullBytes k tr (.take 16 (.reply row)) (.reply row) := by
  intro offset small
  exact ⟨offset,take16_reply_all_bytes k tr row available offset small⟩

theorem OriginExpr.skSeed_full (k : StatefulSecretKey)
    (tr : Trace) :
    OriginExpr.FullBytes k tr .skSeed .skSeed := by
  intro offset small
  exact ⟨offset,by
    simp [OriginExpr.byteSources,List.mem_range,k.skSeed.property,small]⟩

theorem OriginExpr.skPrf_full (k : StatefulSecretKey)
    (tr : Trace) :
    OriginExpr.FullBytes k tr .skPrf .skPrf := by
  intro offset small
  exact ⟨offset,by
    simp [OriginExpr.byteSources,List.mem_range,k.skPrf.property,small]⟩

/-- A full 128-bit predecessor prefix is present in the stateful chain input.
    Its address and public seed occupy fixed earlier byte positions. -/
theorem sf_chain_all_reply_bytes (k : StatefulSecretKey)
    (tr : Trace) (p : Position) (chain step : UInt32)
    (row : Nat) (available : row < tr.length) :
    ∀ offset < 16, ∃ position,
      (position,ByteSource.reply row offset) ∈
        (sfChainOrigin p chain step row).byteSources k tr := by
  intro offset small
  let start := (paddedPublicOrigin.eval k tr).length +
    (addressBytes p (.chain chain step)).length
  refine ⟨offset + start,?_⟩
  simp only [sfChainOrigin,OriginExpr.byteSources,List.mem_append]
  apply Or.inr
  refine List.mem_map.mpr ⟨(offset,ByteSource.reply row offset),?_,?_⟩
  · exact OriginExpr.take16_reply_all_bytes k tr row available offset small
  · simp [start,OriginExpr.eval,Nat.add_comm]

/-- Both child-node prefixes survive in a stateful Merkle input. -/
theorem sf_parent_full_left (k : StatefulSecretKey) (tr : Trace)
    (p : Position) (left right : Nat) (available : left < tr.length) :
    (sfParentOrigin p left right).FullBytes k tr (.reply left) := by
  apply OriginExpr.fullBytes_append_right
  apply OriginExpr.fullBytes_append_left
  exact OriginExpr.take16_reply_full k tr left available

theorem sf_parent_full_right (k : StatefulSecretKey) (tr : Trace)
    (p : Position) (left right : Nat) (available : right < tr.length) :
    (sfParentOrigin p left right).FullBytes k tr (.reply right) := by
  apply OriginExpr.fullBytes_append_right
  apply OriginExpr.fullBytes_append_right
  exact OriginExpr.take16_reply_full k tr right available

/-- The stateless WOTS-TW chain input carries its full predecessor node. -/
theorem sl_chain_full_reply (k : StatefulSecretKey) (tr : Trace)
    (site : Stateless.Site) (chain step row : Nat)
    (available : row < tr.length) :
    (slChainOrigin site chain step row).FullBytes k tr (.reply row) := by
  apply OriginExpr.fullBytes_append_right
  exact OriginExpr.take16_reply_full k tr row available

/-- Both child-node prefixes survive in a stateless XMSS input. -/
theorem sl_parent_full_left (k : StatefulSecretKey) (tr : Trace)
    (p : Position) (height index left right : Nat)
    (available : left < tr.length) :
    (slParentOrigin p height index left right).FullBytes k tr (.reply left) := by
  apply OriginExpr.fullBytes_append_right
  apply OriginExpr.fullBytes_append_left
  exact OriginExpr.take16_reply_full k tr left available

theorem sl_parent_full_right (k : StatefulSecretKey) (tr : Trace)
    (p : Position) (height index left right : Nat)
    (available : right < tr.length) :
    (slParentOrigin p height index left right).FullBytes k tr (.reply right) := by
  apply OriginExpr.fullBytes_append_right
  apply OriginExpr.fullBytes_append_right
  exact OriginExpr.take16_reply_full k tr right available

/-- HMAC's inner and outer SHA inputs each contain all sixteen secret PRF
    seed bytes, with a fixed XOR mask. -/
theorem hmac_inner_full_prf (k : StatefulSecretKey)
    (tr : Trace) (payload : Bytes) :
    (hmacInnerOrigin payload).FullBytes k tr .skPrf := by
  apply OriginExpr.fullBytes_append_left
  apply OriginExpr.fullBytes_xor
  apply OriginExpr.fullBytes_append_left
  exact OriginExpr.skPrf_full k tr

theorem hmac_outer_full_prf (k : StatefulSecretKey)
    (tr : Trace) (innerIndex : Nat) :
    (hmacOuterOrigin innerIndex).FullBytes k tr .skPrf := by
  apply OriginExpr.fullBytes_append_left
  apply OriginExpr.fullBytes_xor
  apply OriginExpr.fullBytes_append_left
  exact OriginExpr.skPrf_full k tr

/-- Every origin node returned by a private hash call carries all sixteen
    bytes of that call's digest prefix. -/
theorem OriginNode.fromReply_full (k : StatefulSecretKey)
    (past : Trace) (phase : Phase) (input : Bytes) (digest : Digest) :
    (OriginNode.fromReply past digest).source.FullBytes k
      (past ++ [⟨phase,input,digest⟩]) (.reply past.length) := by
  exact OriginExpr.take16_reply_full k _ past.length (by simp)

theorem sf_step_from_origin_full (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain step : Nat)
    (node : OriginNode) (source : Nat → ByteSource)
    (full : node.source.FullBytes k past source) :
    (sfStepFromOriginExpr p chain step node).FullBytes k past source := by
  apply OriginExpr.fullBytes_append_right
  exact full

theorem sl_step_from_origin_full (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (chain step : Nat)
    (node : OriginNode) (source : Nat → ByteSource)
    (full : node.source.FullBytes k past source) :
    (slStepFromOriginExpr site chain step node).FullBytes k past source := by
  apply OriginExpr.fullBytes_append_right
  exact full

theorem sf_parent_from_origin_full_left (k : StatefulSecretKey)
    (past : Trace) (p : Position) (left right : OriginNode)
    (source : Nat → ByteSource)
    (full : left.source.FullBytes k past source) :
    (sfParentFromOriginExpr p left right).FullBytes k past source := by
  apply OriginExpr.fullBytes_append_right
  apply OriginExpr.fullBytes_append_left
  exact full

theorem sf_parent_from_origin_full_right (k : StatefulSecretKey)
    (past : Trace) (p : Position) (left right : OriginNode)
    (source : Nat → ByteSource)
    (full : right.source.FullBytes k past source) :
    (sfParentFromOriginExpr p left right).FullBytes k past source := by
  apply OriginExpr.fullBytes_append_right
  apply OriginExpr.fullBytes_append_right
  exact full

theorem sl_parent_from_origin_full_left (k : StatefulSecretKey)
    (past : Trace) (p : Position) (height index : Nat)
    (left right : OriginNode) (source : Nat → ByteSource)
    (full : left.source.FullBytes k past source) :
    (slParentFromOriginExpr p height index left right).FullBytes k past source := by
  apply OriginExpr.fullBytes_append_right
  apply OriginExpr.fullBytes_append_left
  exact full

theorem sl_parent_from_origin_full_right (k : StatefulSecretKey)
    (past : Trace) (p : Position) (height index : Nat)
    (left right : OriginNode) (source : Nat → ByteSource)
    (full : right.source.FullBytes k past source) :
    (slParentFromOriginExpr p height index left right).FullBytes k past source := by
  apply OriginExpr.fullBytes_append_right
  apply OriginExpr.fullBytes_append_right
  exact full

theorem fors_hash_from_origin_full (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (height index : Nat)
    (node : OriginNode) (source : Nat → ByteSource)
    (full : node.source.FullBytes k past source) :
    (forsHashFromOriginExpr site height index node).FullBytes k past source := by
  apply OriginExpr.fullBytes_append_right
  exact full

theorem fors_parent_from_origin_full_left (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (height index : Nat)
    (left right : OriginNode) (source : Nat → ByteSource)
    (full : left.source.FullBytes k past source) :
    (forsParentFromOriginExpr site height index left right).FullBytes k past source := by
  apply OriginExpr.fullBytes_append_right
  apply OriginExpr.fullBytes_append_left
  exact full

theorem fors_parent_from_origin_full_right (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (height index : Nat)
    (left right : OriginNode) (source : Nat → ByteSource)
    (full : right.source.FullBytes k past source) :
    (forsParentFromOriginExpr site height index left right).FullBytes k past source := by
  apply OriginExpr.fullBytes_append_right
  apply OriginExpr.fullBytes_append_right
  exact full

end Shrincs.Security.ROM.FirstHidden
