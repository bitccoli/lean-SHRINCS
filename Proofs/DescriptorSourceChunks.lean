import Proofs.StopChunks
import Proofs.OriginSignerPrefix
import Proofs.OriginStatelessPrefix

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000

/-- The HMAC randomizer occupies descriptor offset zero in the stateful
    message-hash input. -/
theorem sf_msg_first_descriptor_chunk
    (k : StatefulSecretKey) (past : Trace)
    (randomizer : OriginNode) (p : Position) (bound : Bytes)
    (valid : randomizer.Valid k past) :
    randomizer.value ∈ descriptorChunks
      ((sfMsgFirstOrigin k randomizer p bound).eval k past) := by
  have exact := (sf_msg_first_sound k past randomizer p bound valid).2.2
  rw [exact]
  apply descriptor_node_at _ randomizer.value 0 (by simp)
  simp only [List.drop_zero,List.append_assoc]
  have hlen : 16 ≤ randomizer.value.val.length :=
    Nat.le_of_eq randomizer.value.property.symm
  calc
    _ = randomizer.value.val.take 16 := List.take_append_of_le_length hlen
    _ = randomizer.value.val := List.take_of_length_le
      (Nat.le_of_eq randomizer.value.property)

theorem sf_msg_second_randomizer_chunk
    (k : StatefulSecretKey) (past : Trace) (r : Phase)
    (randomizer : OriginNode) (p : Position)
    (innerInput : Bytes) (inner : Digest)
    (valid : randomizer.Valid k past) :
    randomizer.value ∈ descriptorChunks
      ((sfMsgSecondOrigin randomizer past.length p).eval k
        (past ++ [⟨r,innerInput,inner⟩])) := by
  have exact := (sf_msg_second_sound k past r randomizer p innerInput inner valid).2.2
  rw [exact]
  apply descriptor_node_at _ randomizer.value 0 (by simp)
  simp only [List.drop_zero,List.append_assoc]
  have hlen : 16 ≤ randomizer.value.val.length :=
    Nat.le_of_eq randomizer.value.property.symm
  calc
    _ = randomizer.value.val.take 16 := List.take_append_of_le_length hlen
    _ = randomizer.value.val := List.take_of_length_le
      (Nat.le_of_eq randomizer.value.property)

theorem sf_msg_second_inner_chunk
    (k : StatefulSecretKey) (past : Trace) (r : Phase)
    (randomizer : OriginNode) (p : Position)
    (innerInput : Bytes) (inner : Digest)
    (valid : randomizer.Valid k past) :
    truncate16 inner ∈ descriptorChunks
      ((sfMsgSecondOrigin randomizer past.length p).eval k
        (past ++ [⟨r,innerInput,inner⟩])) := by
  have exact := (sf_msg_second_sound k past r randomizer p innerInput inner valid).2.2
  rw [exact]
  apply descriptor_digest_after_prefix
    (randomizer.value.val ++ k.publicKey.seed.val) p.bytes inner 32 (by simp)
  simp [randomizer.value.property,k.publicKey.seed.property]

theorem sl_select_first_descriptor_chunk
    (k : StatefulSecretKey) (past : Trace)
    (randomizer : OriginNode) (framed : Bytes)
    (valid : randomizer.Valid k past) :
    randomizer.value ∈ descriptorChunks
      ((slSelectFirstOrigin k randomizer framed).eval k past) := by
  have exact := (sl_select_first_sound k past randomizer framed valid).2.2
  rw [exact]
  apply descriptor_node_at _ randomizer.value 0 (by simp)
  simp only [List.drop_zero,List.append_assoc]
  have hlen : 16 ≤ randomizer.value.val.length :=
    Nat.le_of_eq randomizer.value.property.symm
  calc
    _ = randomizer.value.val.take 16 := List.take_append_of_le_length hlen
    _ = randomizer.value.val := List.take_of_length_le
      (Nat.le_of_eq randomizer.value.property)

theorem sl_select_second_inner_chunk
    (k : StatefulSecretKey) (past : Trace) (r : Phase)
    (randomizer : OriginNode) (innerInput : Bytes) (inner : Digest)
    (valid : randomizer.Valid k past) :
    truncate16 inner ∈ descriptorChunks
      ((slSelectSecondOrigin randomizer past.length).eval k
        (past ++ [⟨r,innerInput,inner⟩])) := by
  have exact := (sl_select_second_sound k past r randomizer innerInput inner valid).2.2
  rw [exact]
  apply descriptor_digest_after_prefix
    (randomizer.value.val ++ k.publicKey.seed.val) [0,0,0,0]
      inner 32 (by simp)
  simp [randomizer.value.property,k.publicKey.seed.property]

theorem sl_select_second_randomizer_chunk
    (k : StatefulSecretKey) (past : Trace) (r : Phase)
    (randomizer : OriginNode) (innerInput : Bytes) (inner : Digest)
    (valid : randomizer.Valid k past) :
    randomizer.value ∈ descriptorChunks
      ((slSelectSecondOrigin randomizer past.length).eval k
        (past ++ [⟨r,innerInput,inner⟩])) := by
  have exact := (sl_select_second_sound k past r randomizer innerInput inner valid).2.2
  rw [exact]
  apply descriptor_node_at _ randomizer.value 0 (by simp)
  simp only [List.drop_zero,List.append_assoc]
  have hlen : 16 ≤ randomizer.value.val.length :=
    Nat.le_of_eq randomizer.value.property.symm
  calc
    _ = randomizer.value.val.take 16 := List.take_append_of_le_length hlen
    _ = randomizer.value.val := List.take_of_length_le
      (Nat.le_of_eq randomizer.value.property)

theorem sf_grind_descriptor_chunk
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (digest : OriginDigest) (counter : UInt16)
    (valid : digest.Valid k past) :
    truncate16 digest.value ∈ descriptorChunks
      ((sfGrindOrigin k p digest counter).eval k past) := by
  have exact := (sf_grind_origin_sound k past p digest counter valid).2.2
  rw [exact]
  unfold grindInput
  have preLen : (paddedSeed k.publicKey.seed ++
      (addressBytes p .grind).take 10).length = 74 := by
    simp [paddedSeed,k.publicKey.seed.property]
  simpa only [List.append_assoc] using
    (descriptor_digest_after_prefix
      (paddedSeed k.publicKey.seed ++ (addressBytes p .grind).take 10)
      (List.replicate 8 (0 : UInt8) ++
        [(counter >>> 8).toUInt8,counter.toUInt8]) digest.value 74
      (by simp) preLen)

end Shrincs.Security.ROM.FirstHidden
