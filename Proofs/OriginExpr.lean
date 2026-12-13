import Proofs.ActualProvenance

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- A byte expression that retains the source of masked seeds and hash replies.
    A trace reference is meaningful only with an index smaller than the call
    being justified; `WellFormed` records that separate obligation. -/
inductive OriginExpr where
  | literal (bytes : Bytes)
  | skSeed
  | skPrf
  | publicSeed
  | reply (index : Nat)
  | append (left right : OriginExpr)
  | xor (mask : UInt8) (value : OriginExpr)
  | take (count : Nat) (value : OriginExpr)
  deriving Repr

def OriginExpr.eval (k : StatefulSecretKey) (tr : Trace) : OriginExpr → Bytes
  | .literal bytes => bytes
  | .skSeed => k.skSeed.val
  | .skPrf => k.skPrf.val
  | .publicSeed => k.publicKey.seed.val
  | .reply i => ((tr[i]?).map Entry.output).map Subtype.val |>.getD []
  | .append left right => left.eval k tr ++ right.eval k tr
  | .xor mask value => (value.eval k tr).map (· ^^^ mask)
  | .take count value => (value.eval k tr).take count

def OriginExpr.WellFormed (tr : Trace) (before : Nat) : OriginExpr → Prop
  | .reply i => i < before ∧ i < tr.length
  | .append a b => a.WellFormed tr before ∧ b.WellFormed tr before
  | .xor _ a | .take _ a => a.WellFormed tr before
  | _ => True

def OriginExpr.secretSource : OriginExpr → Bool
  | .skSeed | .skPrf => true
  | .append a b => a.secretSource || b.secretSource
  | .xor _ a | .take _ a => a.secretSource
  | _ => false

/-- A selected source expression without private-seed references evaluates
    identically when the public seed and indexed oracle replies agree. -/
theorem OriginExpr.eval_eq_of_no_secret
    (expr : OriginExpr) (kL kR : StatefulSecretKey) (trL trR : Trace)
    (seed : kL.publicKey.seed = kR.publicKey.seed)
    (outputs : trL.map Entry.output = trR.map Entry.output)
    (noSecret : expr.secretSource = false) :
    expr.eval kL trL = expr.eval kR trR := by
  induction expr with
  | literal bytes => rfl
  | skSeed => simp [OriginExpr.secretSource] at noSecret
  | skPrf => simp [OriginExpr.secretSource] at noSecret
  | publicSeed => simp [OriginExpr.eval,seed]
  | reply i =>
      have atIndex := congrArg (·[i]?) outputs
      simpa [OriginExpr.eval,List.getElem?_map] using
        congrArg (fun d : Option Digest => (d.map Subtype.val).getD []) atIndex
  | append left right ihL ihR =>
      simp only [OriginExpr.secretSource,Bool.or_eq_false_iff] at noSecret
      simp [OriginExpr.eval,ihL noSecret.1,ihR noSecret.2]
  | xor mask inner ih =>
      simp only [OriginExpr.secretSource] at noSecret
      simp [OriginExpr.eval,ih noSecret]
  | take count inner ih =>
      simp only [OriginExpr.secretSource] at noSecret
      simp [OriginExpr.eval,ih noSecret]

def OriginExpr.replySources : OriginExpr → List Nat
  | .reply i => [i]
  | .append a b => a.replySources ++ b.replySources
  | .xor _ a | .take _ a => a.replySources
  | _ => []

theorem OriginExpr.reply_precedes {expr : OriginExpr} {tr : Trace} {before j : Nat}
    (well : expr.WellFormed tr before) (mem : j ∈ expr.replySources) : j < before := by
  induction expr with
  | literal _ | skSeed | skPrf | publicSeed => simp [replySources] at mem
  | reply i => simpa [replySources] using (List.mem_singleton.mp mem ▸ well.1)
  | append a b ihA ihB =>
      rcases List.mem_append.mp mem with h | h
      · exact ihA well.1 h
      · exact ihB well.2 h
  | xor _ a ih | take _ a ih => exact ih well mem

def hmacKeyOrigin : OriginExpr :=
  .append .skPrf (.literal (List.replicate 48 255))

def hmacInnerOrigin (payload : Bytes) : OriginExpr :=
  .append (.xor 0x36 hmacKeyOrigin) (.literal payload)

def hmacOuterOrigin (innerIndex : Nat) : OriginExpr :=
  .append (.xor 0x5c hmacKeyOrigin) (.reply innerIndex)

theorem hmac_inner_exact (k : StatefulSecretKey) (tr : Trace) (payload : Bytes) :
    (hmacInnerOrigin payload).eval k tr =
      (k.skPrf.val ++ List.replicate 48 255).map (· ^^^ 0x36) ++ payload := rfl

theorem hmac_outer_exact (k : StatefulSecretKey) (tr : Trace) (i : Nat)
    (hi : i < tr.length) :
    (hmacOuterOrigin i).eval k tr =
      (k.skPrf.val ++ List.replicate 48 255).map (· ^^^ 0x5c) ++ tr[i].output.val := by
  simp [hmacOuterOrigin,hmacKeyOrigin,OriginExpr.eval,List.getElem?_eq_getElem hi]

theorem hmac_inner_secret (payload : Bytes) :
    (hmacInnerOrigin payload).secretSource = true := rfl

theorem hmac_outer_secret (i : Nat) :
    (hmacOuterOrigin i).secretSource = true := rfl

theorem hmac_outer_reply (i : Nat) :
    (hmacOuterOrigin i).replySources = [i] := rfl

/-- The two source expressions coincide with the actual two-call HMAC trace,
    including the XOR mask on the secret key and the full inner digest. -/
theorem hmac_trace_sources (H : Bytes → Digest) (r : Phase)
    (k : StatefulSecretKey) (payload : Bytes) :
    let tr := (Oracle.hmac (query r)
      (k.skPrf.val ++ List.replicate 48 255) payload).audit H |>.2
    ∃ first second, tr = [first,second] ∧
      (hmacInnerOrigin payload).eval k tr = first.input ∧
      (hmacOuterOrigin 0).eval k tr = second.input := by
  let key := k.skPrf.val ++ List.replicate 48 255
  let inner := key.map (· ^^^ 0x36) ++ payload
  let outer := key.map (· ^^^ 0x5c) ++ (H inner).val
  have trace : ((Oracle.hmac (query r) key payload).audit H).2 =
      [⟨r,inner,H inner⟩,⟨r,outer,H outer⟩] := by
    rfl
  refine ⟨⟨r,inner,H inner⟩,⟨r,outer,H outer⟩,trace,?_,?_⟩
  · exact hmac_inner_exact k _ payload
  · change (hmacOuterOrigin 0).eval k
      [⟨r,inner,H inner⟩,⟨r,outer,H outer⟩] = outer
    rfl

def paddedPublicOrigin : OriginExpr :=
  .append .publicSeed (.literal (List.replicate 48 0))

def sfChainOrigin (p : Position) (chain step : UInt32) (previous : Nat) : OriginExpr :=
  .append (.append paddedPublicOrigin (.literal (addressBytes p (.chain chain step))))
    (.take 16 (.reply previous))

theorem sf_chain_exact (k : StatefulSecretKey) (tr : Trace) (p : Position)
    (chain step : UInt32) (previous : Nat) (hi : previous < tr.length) :
    (sfChainOrigin p chain step previous).eval k tr =
      paddedSeed k.publicKey.seed ++ addressBytes p (.chain chain step) ++
        (truncate16 tr[previous].output).val := by
  simp [sfChainOrigin,paddedPublicOrigin,OriginExpr.eval,paddedSeed,
    truncate16,List.getElem?_eq_getElem hi]

theorem sf_chain_reply (p : Position) (chain step : UInt32) (previous : Nat) :
    (sfChainOrigin p chain step previous).replySources = [previous] := rfl

theorem sf_chain_well_formed (tr : Trace) (p : Position)
    (chain step : UInt32) (previous before : Nat)
    (early : previous < before) (within : previous < tr.length) :
    (sfChainOrigin p chain step previous).WellFormed tr before := by
  simp [sfChainOrigin,paddedPublicOrigin,OriginExpr.WellFormed,early,within]

def sfParentOrigin (p : Position) (left right : Nat) : OriginExpr :=
  .append (.append paddedPublicOrigin (.literal (addressBytes p .tree)))
    (.append (.take 16 (.reply left)) (.take 16 (.reply right)))

theorem sf_parent_exact (k : StatefulSecretKey) (tr : Trace) (p : Position)
    (left right : Nat) (hl : left < tr.length) (hr : right < tr.length) :
    (sfParentOrigin p left right).eval k tr =
      paddedSeed k.publicKey.seed ++ addressBytes p .tree ++
        ((truncate16 tr[left].output).val ++ (truncate16 tr[right].output).val) := by
  simp [sfParentOrigin,paddedPublicOrigin,OriginExpr.eval,paddedSeed,
    truncate16,List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hr]

theorem sf_parent_replies (p : Position) (left right : Nat) :
    (sfParentOrigin p left right).replySources = [left,right] := rfl

theorem sf_parent_well_formed (tr : Trace) (p : Position)
    (left right before : Nat) (hl : left < before) (hr : right < before)
    (bl : left < tr.length) (br : right < tr.length) :
    (sfParentOrigin p left right).WellFormed tr before := by
  simp [sfParentOrigin,paddedPublicOrigin,OriginExpr.WellFormed,hl,hr,bl,br]

def slChainOrigin (s : Stateless.Site) (chain step previous : Nat) : OriginExpr :=
  .append (.append paddedPublicOrigin (.literal
    (statelessAddressBytes s.position
      (.chain s.keypair.toUInt32 chain.toUInt32 step.toUInt32))))
    (.take 16 (.reply previous))

theorem sl_chain_exact (k : StatefulSecretKey) (tr : Trace) (s : Stateless.Site)
    (chain step previous : Nat) (hi : previous < tr.length) :
    (slChainOrigin s chain step previous).eval k tr =
      paddedSeed k.publicKey.seed ++ statelessAddressBytes s.position
        (.chain s.keypair.toUInt32 chain.toUInt32 step.toUInt32) ++
        (truncate16 tr[previous].output).val := by
  simp [slChainOrigin,paddedPublicOrigin,OriginExpr.eval,paddedSeed,
    truncate16,List.getElem?_eq_getElem hi]

def slParentOrigin (p : Position) (height index left right : Nat) : OriginExpr :=
  .append (.append paddedPublicOrigin (.literal
    (statelessAddressBytes p (.xmss height.toUInt32 index.toUInt32))))
    (.append (.take 16 (.reply left)) (.take 16 (.reply right)))

theorem sl_parent_exact (k : StatefulSecretKey) (tr : Trace) (p : Position)
    (height index left right : Nat)
    (hl : left < tr.length) (hr : right < tr.length) :
    (slParentOrigin p height index left right).eval k tr =
      paddedSeed k.publicKey.seed ++ statelessAddressBytes p
        (.xmss height.toUInt32 index.toUInt32) ++
        ((truncate16 tr[left].output).val ++ (truncate16 tr[right].output).val) := by
  simp [slParentOrigin,paddedPublicOrigin,OriginExpr.eval,paddedSeed,
    truncate16,List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hr]

/-- A byte-level origin candidate. Exact equality and backward references do
    not yet prove causation: a constant may happen to equal a prior reply.
    The eventual certificate must come from a source-aware interpreter whose
    erasure is the original keygen/signing program. -/
def ByteOriginCandidate (k : StatefulSecretKey) (tr : Trace)
    (node : ProvenanceRow) : Prop :=
  node.cacheReplay = true ∨
    ∃ expr : OriginExpr,
      expr.WellFormed tr node.index ∧
      expr.eval k tr = node.entry.input ∧
      (expr.secretSource = true ∨ expr.replySources ≠ [])

/-- A diagnostic coverage predicate, not a security theorem. -/
def ByteOriginCoverage (k : StatefulSecretKey) (events : Schedule)
    (tr : Trace) : Prop :=
  ∀ node ∈ actualGraph k.publicKey events
    [k.skSeed,k.skPrf,k.publicKey.seed] tr,
    ordinary node.entry.phase = false → ByteOriginCandidate k tr node

theorem candidate_reply_precedes {tr : Trace} {node : ProvenanceRow}
    {expr : OriginExpr}
    (well : expr.WellFormed tr node.index) {j : Nat}
    (mem : j ∈ expr.replySources) : j < node.index :=
  OriginExpr.reply_precedes well mem

end Shrincs.Security.ROM.FirstHidden
