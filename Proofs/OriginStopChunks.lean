import Proofs.OriginAlignedChunks
import Proofs.StopChunks
import Proofs.OriginForsNode
import Proofs.OriginForsRecover
import Proofs.OriginLeafInput
import Proofs.OriginSignerPrefix
import Proofs.OriginStatelessPrefix

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512

/-- A valid 16-byte chunk offset for `stopChunks`: either a descriptor offset
    (`0`, `32`, `74`) or one of the 35 aligned payload slots (`86 + 16*slot`). -/
def StopChunkOffset (pos : Nat) : Prop :=
  pos ∈ [0,32,74] ∨ ∃ slot < 35, pos = 86 + 16 * slot

theorem mem_stopChunks_of_offset (a : Bytes) (node : Node) (pos : Nat)
    (hoff : StopChunkOffset pos)
    (hslice : (a.drop pos).take 16 = node.val) :
    node ∈ stopChunks a := by
  unfold stopChunks
  rcases hoff with hdesc | ⟨slot,hslot,rfl⟩
  · exact List.mem_append_left _ (descriptor_node_at a node pos hdesc hslice)
  · apply List.mem_append_right
    have full : ((a.drop (86 + 16 * slot)).take 16).length = 16 := by
      rw [hslice]; exact node.property
    have hmem := input_chunk_of_aligned_slice a slot hslot full
    have heq : (⟨(a.drop (86 + 16 * slot)).take 16,full⟩ : Node) = node :=
      Subtype.ext hslice
    rwa [heq] at hmem

theorem mem_stopChunks_of_inputChunks {a : Bytes} {node : Node}
    (h : node ∈ inputChunks a) : node ∈ stopChunks a :=
  List.mem_append_right _ h

theorem mem_stopChunks_of_descriptorChunks {a : Bytes} {node : Node}
    (h : node ∈ descriptorChunks a) : node ∈ stopChunks a :=
  List.mem_append_left _ h

/-! ### 1. Descriptor constructors (`sfMsgFirst`, `sfMsgSecond`, `sfGrind`,
    `slSelectFirst`, `slSelectSecond`) -/

theorem sfMsgFirst_stopChunk (k : StatefulSecretKey) (past : Trace)
    (randomizer : OriginNode) (p : Position) (bound : Bytes)
    (valid : randomizer.Valid k past) :
    randomizer.value ∈
      stopChunks ((sfMsgFirstOrigin k randomizer p bound).eval k past) := by
  have heval := (sf_msg_first_sound k past randomizer p bound valid).2.2
  rw [heval]
  apply mem_stopChunks_of_descriptorChunks
  have h : (randomizer.value.val ++ k.publicKey.seed.val) ++
      k.publicKey.sfRoot.val ++ p.bytes ++ bound =
      [] ++ randomizer.value.val ++ (k.publicKey.seed.val ++
        k.publicKey.sfRoot.val ++ p.bytes ++ bound) := by
    simp [List.append_assoc]
  rw [h]
  exact descriptor_node_after_prefix [] _ randomizer.value 0 (by simp) rfl

theorem sfMsgSecond_randomizer_stopChunk (k : StatefulSecretKey) (past : Trace)
    (randomizer : OriginNode) (innerIndex : Nat) (p : Position)
    (valid : randomizer.Valid k past) {inRow : Entry}
    (atIn : past[innerIndex]? = some inRow) :
    randomizer.value ∈
      stopChunks ((sfMsgSecondOrigin randomizer innerIndex p).eval k past) := by
  have heval : (sfMsgSecondOrigin randomizer innerIndex p).eval k past =
      [] ++ randomizer.value.val ++ (k.publicKey.seed.val ++ inRow.output.val ++ p.bytes) := by
    simp [sfMsgSecondOrigin,OriginExpr.eval,valid.2.1,atIn,List.append_assoc]
  rw [heval]
  exact mem_stopChunks_of_descriptorChunks
    (descriptor_node_after_prefix [] _ randomizer.value 0 (by simp) rfl)

theorem sfMsgSecond_inner_stopChunk (k : StatefulSecretKey) (past : Trace)
    (randomizer : OriginNode) (innerIndex : Nat) (p : Position)
    (valid : randomizer.Valid k past) {inRow : Entry}
    (atIn : past[innerIndex]? = some inRow) :
    truncate16 inRow.output ∈
      stopChunks ((sfMsgSecondOrigin randomizer innerIndex p).eval k past) := by
  have hpre : (randomizer.value.val ++ k.publicKey.seed.val).length = 32 := by
    simp [randomizer.value.property,k.publicKey.seed.property]
  have heval : (sfMsgSecondOrigin randomizer innerIndex p).eval k past =
      (randomizer.value.val ++ k.publicKey.seed.val) ++ inRow.output.val ++ p.bytes := by
    simp [sfMsgSecondOrigin,OriginExpr.eval,valid.2.1,atIn,List.append_assoc]
  rw [heval]
  exact mem_stopChunks_of_descriptorChunks
    (descriptor_digest_after_prefix _ _ inRow.output 32 (by simp) hpre)

theorem sfGrind_stopChunk (k : StatefulSecretKey) (past : Trace)
    (p : Position) (digest : OriginDigest) (counter : UInt16)
    (valid : digest.Valid k past) :
    truncate16 digest.value ∈
      stopChunks ((sfGrindOrigin k p digest counter).eval k past) := by
  have heval := (sf_grind_origin_sound k past p digest counter valid).2.2
  rw [heval]
  have hpad : (paddedSeed k.publicKey.seed).length = 64 := by
    simp [paddedSeed,k.publicKey.seed.property]
  have haddr : ((addressBytes p .grind).take 10).length = 10 := by
    have : (addressBytes p .grind).length = 22 := rfl
    simp [this]
  have hpre : (paddedSeed k.publicKey.seed ++ (addressBytes p .grind).take 10).length = 74 := by
    simp [hpad,haddr]
  have hrew : grindInput k.publicKey.seed p digest.value counter =
      (paddedSeed k.publicKey.seed ++ (addressBytes p .grind).take 10) ++
        digest.value.val ++
        (List.replicate 8 (0 : UInt8) ++ [(counter >>> 8).toUInt8, counter.toUInt8]) := by
    simp [grindInput,List.append_assoc]
  rw [hrew]
  exact mem_stopChunks_of_descriptorChunks
    (descriptor_digest_after_prefix _ _ digest.value 74 (by simp) hpre)

theorem slSelectFirst_stopChunk (k : StatefulSecretKey) (past : Trace)
    (randomizer : OriginNode) (framed : Bytes)
    (valid : randomizer.Valid k past) :
    randomizer.value ∈
      stopChunks ((slSelectFirstOrigin k randomizer framed).eval k past) := by
  have heval := (sl_select_first_sound k past randomizer framed valid).2.2
  rw [heval]
  have h : (randomizer.value.val ++ k.publicKey.seed.val) ++ k.publicKey.slRoot.val ++ framed =
      [] ++ randomizer.value.val ++ (k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ framed) := by
    simp [List.append_assoc]
  rw [h]
  exact mem_stopChunks_of_descriptorChunks
    (descriptor_node_after_prefix [] _ randomizer.value 0 (by simp) rfl)

theorem slSelectSecond_inner_stopChunk (k : StatefulSecretKey) (past : Trace)
    (randomizer : OriginNode) (innerIndex : Nat)
    (valid : randomizer.Valid k past) {inRow : Entry}
    (atIn : past[innerIndex]? = some inRow) :
    truncate16 inRow.output ∈
      stopChunks ((slSelectSecondOrigin randomizer innerIndex).eval k past) := by
  have hpre : (randomizer.value.val ++ k.publicKey.seed.val).length = 32 := by
    simp [randomizer.value.property,k.publicKey.seed.property]
  have heval : (slSelectSecondOrigin randomizer innerIndex).eval k past =
      (randomizer.value.val ++ k.publicKey.seed.val) ++ inRow.output.val ++ [0,0,0,0] := by
    simp [slSelectSecondOrigin,OriginExpr.eval,valid.2.1,atIn,List.append_assoc]
  rw [heval]
  exact mem_stopChunks_of_descriptorChunks
    (descriptor_digest_after_prefix _ _ inRow.output 32 (by simp) hpre)

/-! ### 2. FORS & WOTS-PK addressed constructors -/

theorem forsHash_stopChunk (k : StatefulSecretKey) (past : Trace)
    (site : Stateless.Site) (height index : Nat) (node : OriginNode)
    (valid : node.Valid k past) :
    node.value ∈
      stopChunks ((forsHashFromOriginExpr site height index node).eval k past) := by
  have heval := (fors_hash_from_origin_sound k past site height index node valid).2.2
  have hpre : (paddedSeed k.publicKey.seed ++
      statelessAddressBytes site.position
        (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32)).length = 86 := by
    have hp : (paddedSeed k.publicKey.seed).length = 64 := by
      simp [paddedSeed,k.publicKey.seed.property]
    have ha : (statelessAddressBytes site.position
        (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32)).length = 22 := rfl
    simp [hp,ha]
  apply mem_stopChunks_of_offset _ _ (86 + 16 * 0) (Or.inr ⟨0,by decide,rfl⟩)
  rw [heval]
  have hrew : paddedSeed k.publicKey.seed ++
      statelessAddressBytes site.position
        (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32) ++ node.value.val =
      (paddedSeed k.publicKey.seed ++
        statelessAddressBytes site.position
          (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32)) ++
        node.value.val ++ [] := by
    simp [List.append_assoc]
  rw [hrew]
  exact addressed_node_first _ node.value [] hpre

theorem forsParent_left_stopChunk (k : StatefulSecretKey) (past : Trace)
    (site : Stateless.Site) (height index : Nat) (left right : OriginNode)
    (vL : left.Valid k past) (vR : right.Valid k past) :
    left.value ∈
      stopChunks ((forsParentFromOriginExpr site height index left right).eval k past) := by
  have heval := (fors_parent_from_origin_sound k past site height index left right vL vR).2.2
  have hpre : (paddedSeed k.publicKey.seed ++
      statelessAddressBytes site.position
        (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32)).length = 86 := by
    have hp : (paddedSeed k.publicKey.seed).length = 64 := by
      simp [paddedSeed,k.publicKey.seed.property]
    have ha : (statelessAddressBytes site.position
        (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32)).length = 22 := rfl
    simp [hp,ha]
  apply mem_stopChunks_of_offset _ _ (86 + 16 * 0) (Or.inr ⟨0,by decide,rfl⟩)
  rw [heval]
  have hrew : paddedSeed k.publicKey.seed ++
      statelessAddressBytes site.position
        (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32) ++
        (left.value.val ++ right.value.val) =
      (paddedSeed k.publicKey.seed ++
        statelessAddressBytes site.position
          (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32)) ++
        left.value.val ++ right.value.val := by
    simp [List.append_assoc]
  rw [hrew]
  exact addressed_node_first _ left.value right.value.val hpre

theorem forsParent_right_stopChunk (k : StatefulSecretKey) (past : Trace)
    (site : Stateless.Site) (height index : Nat) (left right : OriginNode)
    (vL : left.Valid k past) (vR : right.Valid k past) :
    right.value ∈
      stopChunks ((forsParentFromOriginExpr site height index left right).eval k past) := by
  have heval := (fors_parent_from_origin_sound k past site height index left right vL vR).2.2
  have hpre : (paddedSeed k.publicKey.seed ++
      statelessAddressBytes site.position
        (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32)).length = 86 := by
    have hp : (paddedSeed k.publicKey.seed).length = 64 := by
      simp [paddedSeed,k.publicKey.seed.property]
    have ha : (statelessAddressBytes site.position
        (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32)).length = 22 := rfl
    simp [hp,ha]
  apply mem_stopChunks_of_offset _ _ (86 + 16 * 1) (Or.inr ⟨1,by decide,rfl⟩)
  rw [heval]
  have hrew : paddedSeed k.publicKey.seed ++
      statelessAddressBytes site.position
        (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32) ++
        (left.value.val ++ right.value.val) =
      (paddedSeed k.publicKey.seed ++
        statelessAddressBytes site.position
          (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32)) ++
        left.value.val ++ right.value.val ++ [] := by
    simp [List.append_assoc]
  rw [hrew]
  exact addressed_node_second _ left.value right.value [] hpre

theorem forsRoots_stopChunk (k : StatefulSecretKey) (past : Trace)
    (site : Stateless.Site) (root : OriginNode) (rest : List OriginNode)
    (valid : ∀ n ∈ root :: rest, n.Valid k past)
    (slot : Nat) (hslot : slot < (root :: rest).length) (h35 : slot < 35) :
    ((root :: rest)[slot]'hslot).value ∈
      stopChunks ((forsRootsFromOriginsExpr site (root :: rest)).eval k past) := by
  have heval := (fors_roots_from_origins_sound k past site root rest valid).2.2
  have hpre : (paddedSeed k.publicKey.seed ++
      statelessAddressBytes site.position (.forsRoots site.keypair.toUInt32)).length = 86 := by
    have hp : (paddedSeed k.publicKey.seed).length = 64 := by
      simp [paddedSeed,k.publicKey.seed.property]
    have ha : (statelessAddressBytes site.position (.forsRoots site.keypair.toUInt32)).length = 22 := rfl
    simp [hp,ha]
  apply mem_stopChunks_of_offset _ _ (86 + 16 * slot) (Or.inr ⟨slot,h35,rfl⟩)
  rw [heval]
  have hlen : slot < ((root :: rest).map OriginNode.value).length := by simpa using hslot
  have hslice := node_list_aligned_slice ((root :: rest).map OriginNode.value) slot hlen
  have hdrop := addressed_node_slice
    (paddedSeed k.publicKey.seed ++
      statelessAddressBytes site.position (.forsRoots site.keypair.toUInt32))
    (((root :: rest).map OriginNode.value).flatMap Subtype.val) slot hpre
  have hrew : paddedSeed k.publicKey.seed ++
      statelessAddressBytes site.position (.forsRoots site.keypair.toUInt32) ++
      ((root :: rest).flatMap fun node => node.value.val) =
      (paddedSeed k.publicKey.seed ++
        statelessAddressBytes site.position (.forsRoots site.keypair.toUInt32)) ++
        (((root :: rest).map OriginNode.value).flatMap Subtype.val) := by
    simp [List.flatMap_map,List.append_assoc]
  rw [hrew,hdrop]
  have hget : ((root :: rest).map OriginNode.value)[slot]'hlen =
      ((root :: rest)[slot]'hslot).value := List.getElem_map ..
  rw [hget] at hslice
  exact hslice

theorem sfLeaf_stopChunk (k : StatefulSecretKey) (past : Trace)
    (p : Position) (tip : OriginNode) (rest : List OriginNode)
    (valid : AllValidOriginNodes k past (tip :: rest))
    (slot : Nat) (hslot : slot < (tip :: rest).length) (h35 : slot < 35) :
    ((tip :: rest)[slot]'hslot).value ∈
      stopChunks ((sfLeafFromOriginsExpr p (tip :: rest)).eval k past) := by
  have heval := (sf_leaf_from_origins_sound k past p tip rest valid).2.1
  have hpre : (paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk).length = 86 := by
    have hp : (paddedSeed k.publicKey.seed).length = 64 := by
      simp [paddedSeed,k.publicKey.seed.property]
    have ha : (addressBytes p .wotsPk).length = 22 := rfl
    simp [hp,ha]
  apply mem_stopChunks_of_offset _ _ (86 + 16 * slot) (Or.inr ⟨slot,h35,rfl⟩)
  rw [heval]
  have hlen : slot < ((tip :: rest).map OriginNode.value).length := by simpa using hslot
  have hslice := node_list_aligned_slice ((tip :: rest).map OriginNode.value) slot hlen
  have hdrop := addressed_node_slice
    (paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk)
    (((tip :: rest).map OriginNode.value).flatMap Subtype.val) slot hpre
  have hrew : paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk ++
      ((tip :: rest).flatMap fun node => node.value.val) =
      (paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk) ++
        (((tip :: rest).map OriginNode.value).flatMap Subtype.val) := by
    simp [List.flatMap_map,List.append_assoc]
  rw [hrew,hdrop]
  have hget : ((tip :: rest).map OriginNode.value)[slot]'hlen =
      ((tip :: rest)[slot]'hslot).value := List.getElem_map ..
  rw [hget] at hslice
  exact hslice

theorem slLeaf_stopChunk (k : StatefulSecretKey) (past : Trace)
    (p : Position) (keypair : Nat) (tip : OriginNode) (rest : List OriginNode)
    (valid : AllValidOriginNodes k past (tip :: rest))
    (slot : Nat) (hslot : slot < (tip :: rest).length) (h35 : slot < 35) :
    ((tip :: rest)[slot]'hslot).value ∈
      stopChunks ((slLeafFromOriginsExpr p keypair (tip :: rest)).eval k past) := by
  have heval := (sl_leaf_from_origins_sound k past p keypair tip rest valid).2.1
  have hpre : (paddedSeed k.publicKey.seed ++
      statelessAddressBytes p (.wotsPk keypair.toUInt32)).length = 86 := by
    have hp : (paddedSeed k.publicKey.seed).length = 64 := by
      simp [paddedSeed,k.publicKey.seed.property]
    have ha : (statelessAddressBytes p (.wotsPk keypair.toUInt32)).length = 22 := rfl
    simp [hp,ha]
  apply mem_stopChunks_of_offset _ _ (86 + 16 * slot) (Or.inr ⟨slot,h35,rfl⟩)
  rw [heval]
  have hlen : slot < ((tip :: rest).map OriginNode.value).length := by simpa using hslot
  have hslice := node_list_aligned_slice ((tip :: rest).map OriginNode.value) slot hlen
  have hdrop := addressed_node_slice
    (paddedSeed k.publicKey.seed ++ statelessAddressBytes p (.wotsPk keypair.toUInt32))
    (((tip :: rest).map OriginNode.value).flatMap Subtype.val) slot hpre
  have hrew : paddedSeed k.publicKey.seed ++
      statelessAddressBytes p (.wotsPk keypair.toUInt32) ++
      ((tip :: rest).flatMap fun node => node.value.val) =
      (paddedSeed k.publicKey.seed ++ statelessAddressBytes p (.wotsPk keypair.toUInt32)) ++
        (((tip :: rest).map OriginNode.value).flatMap Subtype.val) := by
    simp [List.flatMap_map,List.append_assoc]
  rw [hrew,hdrop]
  have hget : ((tip :: rest).map OriginNode.value)[slot]'hlen =
      ((tip :: rest)[slot]'hslot).value := List.getElem_map ..
  rw [hget] at hslice
  exact hslice

end Shrincs.Security.ROM.FirstHidden
