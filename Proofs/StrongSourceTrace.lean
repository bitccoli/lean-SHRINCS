import Proofs.SourceStrength

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

/-- Unlike `SupportedInput`, this requires a private-seed or earlier-reply byte
    to survive every truncation in the source expression. This is still a
    local byte certificate; uniform constructor selection remains to prove. -/
def ActiveSupportedInput (k : StatefulSecretKey) (past : Trace)
    (input : Bytes) : Prop :=
  (∃ e ∈ past, e.input = input) ∨
    ∃ expr : OriginExpr,
      expr.WellFormed past past.length ∧
      expr.eval k past = input ∧
      expr.HasActiveSource k past

/-- A matching byte alone does not identify the call-site constructor. An
    unrelated input containing one seed byte can be certified after the fact. -/
theorem active_input_spliced_seed (k : StatefulSecretKey)
    (past : Trace) (headBytes tailBytes : Bytes) :
    ActiveSupportedInput k past
      (headBytes ++ k.skSeed.val.take 1 ++ tailBytes) := by
  right
  let expr : OriginExpr :=
    .append (.literal headBytes)
      (.append (.take 1 .skSeed) (.literal tailBytes))
  refine ⟨expr,?_,?_,?_⟩
  · simp [expr,OriginExpr.WellFormed]
  · simp [expr,OriginExpr.eval,List.append_assoc]
  · change expr.sourceFootprint k past ≠ []
    simp [expr,OriginExpr.sourceFootprint,k.skSeed.property]

def ActiveTraceSourced (k : StatefulSecretKey) : Trace → Trace → Prop
  | _, [] => True
  | past, e::tail => ActiveSupportedInput k past e.input ∧
      ActiveTraceSourced k (past ++ [e]) tail

def ActiveQuerySourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (p : Query α) : Prop :=
  ActiveTraceSourced k past (p.audit H).2

theorem active_query_of_origin (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (input : Bytes) (expr : OriginExpr)
    (well : expr.WellFormed past past.length)
    (exactBytes : expr.eval k past = input)
    (active : expr.HasActiveSource k past) :
    ActiveQuerySourced k past H (query r input) :=
  ⟨Or.inr ⟨expr,well,exactBytes,active⟩,trivial⟩

theorem active_hmac (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (payload : Bytes) :
    ActiveQuerySourced k past H (Oracle.hmac (query r)
      (k.skPrf.val ++ List.replicate 48 255) payload) := by
  let key := k.skPrf.val ++ List.replicate 48 255
  let inner := key.map (· ^^^ 0x36) ++ payload
  let outer := key.map (· ^^^ 0x5c) ++ (H inner).val
  change ActiveTraceSourced k past
    [⟨r,inner,H inner⟩,⟨r,outer,H outer⟩]
  refine ⟨Or.inr ⟨hmacInnerOrigin payload,?_,?_,?_⟩,?_⟩
  · simp [hmacInnerOrigin,hmacKeyOrigin,OriginExpr.WellFormed]
  · exact hmac_inner_exact k past payload
  · exact hmac_inner_active k past payload
  · let before := past ++ [⟨r,inner,H inner⟩]
    refine ⟨Or.inr ⟨hmacOuterOrigin past.length,?_,?_,?_⟩,trivial⟩
    · simp [hmacOuterOrigin,hmacKeyOrigin,OriginExpr.WellFormed]
    · simp [hmacOuterOrigin,hmacKeyOrigin,OriginExpr.eval,outer,key]
    · exact hmac_outer_active k before past.length

theorem active_sf_secret (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (c : Nat) :
    ActiveQuerySourced k past H (Oracle.sfSecret (query r) k p c) := by
  apply active_query_of_origin k past H r _ (sfSecretOrigin k p c)
  · simp [sfSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed]
  · rfl
  · exact sf_secret_active k past p c

theorem active_sl_secret (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) (c : Nat) :
    ActiveQuerySourced k past H
      (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c) := by
  apply active_query_of_origin k past H r _ (slSecretOrigin s c)
  · simp [slSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed]
  · rfl
  · exact sl_secret_active k past s c

theorem active_sf_step (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (c j : Nat)
    (value : Node) (producer : Nat) (early : producer < past.length)
    (same : truncate16 past[producer].output = value) :
    ActiveQuerySourced k past H
      (Oracle.sfStep (query r) k.publicKey.seed p c j value) := by
  apply active_query_of_origin k past H r _
    (sfChainOrigin p c.toUInt32 j.toUInt32 producer)
  · exact sf_chain_well_formed past p c.toUInt32 j.toUInt32 producer
      past.length early early
  · rw [sf_chain_exact k past p c.toUInt32 j.toUInt32 producer early,same]
  · exact sf_chain_active k past p c.toUInt32 j.toUInt32 producer early

theorem active_sl_step (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) (c j : Nat)
    (value : Node) (producer : Nat) (early : producer < past.length)
    (same : truncate16 past[producer].output = value) :
    ActiveQuerySourced k past H
      (Oracle.slStep (query r) k.publicKey.seed s c j value) := by
  apply active_query_of_origin k past H r _ (slChainOrigin s c j producer)
  · simp [slChainOrigin,paddedPublicOrigin,OriginExpr.WellFormed,early]
  · rw [sl_chain_exact k past s c j producer early,same]
  · exact sl_chain_active k past s c j producer early

theorem active_sf_parent (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position)
    (left right : Node) (leftIndex rightIndex : Nat)
    (hl : leftIndex < past.length) (hr : rightIndex < past.length)
    (leftValue : truncate16 past[leftIndex].output = left)
    (rightValue : truncate16 past[rightIndex].output = right) :
    ActiveQuerySourced k past H
      (parentHash (query r) k.publicKey.seed p left right) := by
  apply active_query_of_origin k past H r _
    (sfParentOrigin p leftIndex rightIndex)
  · exact sf_parent_well_formed past p leftIndex rightIndex past.length hl hr hl hr
  · rw [sf_parent_exact k past p leftIndex rightIndex hl hr,leftValue,rightValue]
  · exact sf_parent_active k past p leftIndex rightIndex hl

theorem active_sl_parent (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (height index : Nat)
    (left right : Node) (leftIndex rightIndex : Nat)
    (hl : leftIndex < past.length) (hr : rightIndex < past.length)
    (leftValue : truncate16 past[leftIndex].output = left)
    (rightValue : truncate16 past[rightIndex].output = right) :
    ActiveQuerySourced k past H
      (Oracle.slParent (query r) k.publicKey.seed p height index left right) := by
  apply active_query_of_origin k past H r _
    (slParentOrigin p height index leftIndex rightIndex)
  · simp [slParentOrigin,paddedPublicOrigin,OriginExpr.WellFormed,hl,hr]
  · rw [sl_parent_exact k past p height index leftIndex rightIndex hl hr,leftValue,rightValue]
  · exact sl_parent_active k past p height index leftIndex rightIndex hl

end Shrincs.Security.ROM.FirstHidden
