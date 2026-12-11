import Proofs.StrongGameSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- A hash program whose call sites carry the expression that constructs each
    raw input. The expression is fixed when the call is built, before the
    oracle answers that call. -/
inductive OriginQuery (α : Type) where
  | done (value : α)
  | ask (phase : Phase) (input : OriginExpr) (next : Digest → OriginQuery α)

/-- Erase origin annotations while evaluating their inputs on the already
    observed prefix. Later annotations may refer to the newly appended reply. -/
def OriginQuery.erase (k : StatefulSecretKey) (past : Trace) :
    OriginQuery α → Query α
  | .done value => .done value
  | .ask phase expr next =>
      let input := expr.eval k past
      .ask phase input fun d =>
        (next d).erase k (past ++ [⟨phase,input,d⟩])

/-- Every selected source must be live for every possible reply, rather than
    certified only after fixing a favorable hash tape. -/
def OriginQuery.SourceSound (k : StatefulSecretKey) (past : Trace) :
    OriginQuery α → Prop
  | .done _ => True
  | .ask phase expr next =>
      expr.WellFormed past past.length ∧
      expr.HasActiveSource k past ∧
      ∀ d, (next d).SourceSound k
        (past ++ [⟨phase,expr.eval k past,d⟩])

theorem OriginQuery.sound_active {k : StatefulSecretKey} {past : Trace}
    {program : OriginQuery α} (sound : program.SourceSound k past)
    (H : Bytes → Digest) :
    ActiveTraceSourced k past ((program.erase k past).audit H).2 := by
  induction program generalizing past with
  | done value => trivial
  | ask phase expr next ih =>
      rcases sound with ⟨well,active,tail⟩
      change ActiveSupportedInput k past (expr.eval k past) ∧
        ActiveTraceSourced k
          (past ++ [⟨phase,expr.eval k past,H (expr.eval k past)⟩])
          (((next (H (expr.eval k past))).erase k
            (past ++ [⟨phase,expr.eval k past,H (expr.eval k past)⟩])).audit H).2
      exact ⟨Or.inr ⟨expr,well,rfl,active⟩,
        ih (H (expr.eval k past)) (tail _)⟩

/-- The selected source for a stateful WOTS secret is independent of the hash
    tape, and erasure is the original BIP-shaped query. -/
def sfSecretOriginQuery (r : Phase) (k : StatefulSecretKey)
    (p : Position) (c : Nat) : OriginQuery Node :=
  .ask r (sfSecretOrigin k p c) fun d => .done (truncate16 d)

theorem sf_secret_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (c : Nat) :
    (sfSecretOriginQuery r k p c).SourceSound k past := by
  refine ⟨?_,sf_secret_active k past p c,?_⟩
  · simp [sfSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed]
  · intro d
    trivial

theorem sf_secret_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (c : Nat) :
    (sfSecretOriginQuery r k p c).erase k past =
      Oracle.sfSecret (query r) k p c := by
  rfl

def slSecretOriginQuery (r : Phase) (s : Stateless.Site)
    (c : Nat) : OriginQuery Node :=
  .ask r (slSecretOrigin s c) fun d => .done (truncate16 d)

theorem sl_secret_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (c : Nat) :
    (slSecretOriginQuery r s c).SourceSound k past := by
  refine ⟨?_,sl_secret_active k past s c,?_⟩
  · simp [slSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed]
  · intro d
    trivial

theorem sl_secret_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (c : Nat) :
    (slSecretOriginQuery r s c).erase k past =
      Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c := by
  rfl

/-- The second HMAC call selects the first call's reply by its fixed trace
    index. The two source expressions are chosen before their own replies. -/
def hmacOriginQuery (r : Phase) (past : Trace) (payload : Bytes) :
    OriginQuery Node :=
  .ask r (hmacInnerOrigin payload) fun _ =>
    .ask r (hmacOuterOrigin past.length) fun d =>
      .done (truncate16 d)

theorem hmac_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (payload : Bytes) :
    (hmacOriginQuery r past payload).SourceSound k past := by
  refine ⟨?_,hmac_inner_active k past payload,?_⟩
  · simp [hmacInnerOrigin,hmacKeyOrigin,OriginExpr.WellFormed]
  · intro d
    refine ⟨?_,hmac_outer_active k _ past.length,?_⟩
    · simp [hmacOuterOrigin,hmacKeyOrigin,OriginExpr.WellFormed]
    · intro d'
      trivial

theorem hmac_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (payload : Bytes) :
    (hmacOriginQuery r past payload).erase k past =
      Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 255) payload := by
  let key := k.skPrf.val ++ List.replicate 48 255
  let inner := key.map (· ^^^ 0x36) ++ payload
  change Query.ask r ((hmacInnerOrigin payload).eval k past)
      (fun d => Query.ask r
        ((hmacOuterOrigin past.length).eval k
          (past ++ [⟨r,(hmacInnerOrigin payload).eval k past,d⟩]))
        (fun out => .done (truncate16 out))) =
    Query.ask r inner (fun d => Query.ask r
      (key.map (· ^^^ 0x5c) ++ d.val)
      (fun out => .done (truncate16 out)))
  rw [hmac_inner_exact]
  congr 1
  funext d
  let e : Entry := ⟨r,inner,d⟩
  have early : past.length < (past ++ [e]).length := by simp
  have outer : (hmacOuterOrigin past.length).eval k (past ++ [e]) =
      key.map (· ^^^ 0x5c) ++ d.val := by
    rw [hmac_outer_exact k (past ++ [e]) past.length early]
    simp [e,key]
  exact congrArg (fun input => Query.ask r input
    (fun out => .done (truncate16 out))) outer

/-- A chain step uses the earlier producer's 16-byte reply at a fixed index. -/
def sfStepOriginQuery (r : Phase) (p : Position) (c j producer : Nat) :
    OriginQuery Node :=
  .ask r (sfChainOrigin p c.toUInt32 j.toUInt32 producer)
    fun d => .done (truncate16 d)

theorem sf_step_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (c j producer : Nat)
    (early : producer < past.length) :
    (sfStepOriginQuery r p c j producer).SourceSound k past := by
  refine ⟨sf_chain_well_formed past p c.toUInt32 j.toUInt32
    producer past.length early early,
    sf_chain_active k past p c.toUInt32 j.toUInt32 producer early,?_⟩
  intro d
  trivial

theorem sf_step_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (c j producer : Nat)
    (early : producer < past.length) :
    (sfStepOriginQuery r p c j producer).erase k past =
      Oracle.sfStep (query r) k.publicKey.seed p c j
        (truncate16 past[producer].output) := by
  change Query.ask r
    ((sfChainOrigin p c.toUInt32 j.toUInt32 producer).eval k past)
    (fun d => .done (truncate16 d)) =
    Query.ask r
      (paddedSeed k.publicKey.seed ++
        addressBytes p (.chain c.toUInt32 j.toUInt32) ++
          (truncate16 past[producer].output).val)
      (fun d => .done (truncate16 d))
  rw [sf_chain_exact k past p c.toUInt32 j.toUInt32 producer early]

def slStepOriginQuery (r : Phase) (s : Stateless.Site)
    (c j producer : Nat) : OriginQuery Node :=
  .ask r (slChainOrigin s c j producer)
    fun d => .done (truncate16 d)

theorem sl_step_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (c j producer : Nat)
    (early : producer < past.length) :
    (slStepOriginQuery r s c j producer).SourceSound k past := by
  refine ⟨?_,sl_chain_active k past s c j producer early,?_⟩
  · simp [slChainOrigin,paddedPublicOrigin,OriginExpr.WellFormed,early]
  · intro d
    trivial

theorem sl_step_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (c j producer : Nat)
    (early : producer < past.length) :
    (slStepOriginQuery r s c j producer).erase k past =
      Oracle.slStep (query r) k.publicKey.seed s c j
        (truncate16 past[producer].output) := by
  change Query.ask r
    ((slChainOrigin s c j producer).eval k past)
    (fun d => .done (truncate16 d)) =
    Query.ask r
      (paddedSeed k.publicKey.seed ++
        statelessAddressBytes s.position
          (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32) ++
          (truncate16 past[producer].output).val)
      (fun d => .done (truncate16 d))
  rw [sl_chain_exact k past s c j producer early]

def sfParentOriginQuery (r : Phase) (p : Position)
    (left right : Nat) : OriginQuery Node :=
  .ask r (sfParentOrigin p left right)
    fun d => .done (truncate16 d)

theorem sf_parent_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (left right : Nat)
    (hl : left < past.length) (hr : right < past.length) :
    (sfParentOriginQuery r p left right).SourceSound k past := by
  refine ⟨sf_parent_well_formed past p left right past.length hl hr hl hr,
    sf_parent_active k past p left right hl,?_⟩
  intro d
  trivial

theorem sf_parent_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (left right : Nat)
    (hl : left < past.length) (hr : right < past.length) :
    (sfParentOriginQuery r p left right).erase k past =
      parentHash (query r) k.publicKey.seed p
        (truncate16 past[left].output)
        (truncate16 past[right].output) := by
  change Query.ask r
    ((sfParentOrigin p left right).eval k past)
    (fun d => .done (truncate16 d)) =
    Query.ask r
      (paddedSeed k.publicKey.seed ++ addressBytes p .tree ++
        ((truncate16 past[left].output).val ++
          (truncate16 past[right].output).val))
      (fun d => .done (truncate16 d))
  rw [sf_parent_exact k past p left right hl hr]

def slParentOriginQuery (r : Phase) (p : Position)
    (height index left right : Nat) : OriginQuery Node :=
  .ask r (slParentOrigin p height index left right)
    fun d => .done (truncate16 d)

theorem sl_parent_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (height index left right : Nat)
    (hl : left < past.length) (hr : right < past.length) :
    (slParentOriginQuery r p height index left right).SourceSound k past := by
  refine ⟨?_,sl_parent_active k past p height index left right hl,?_⟩
  · simp [slParentOrigin,paddedPublicOrigin,OriginExpr.WellFormed,hl,hr]
  · intro d
    trivial

theorem sl_parent_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (height index left right : Nat)
    (hl : left < past.length) (hr : right < past.length) :
    (slParentOriginQuery r p height index left right).erase k past =
      Oracle.slParent (query r) k.publicKey.seed p height index
        (truncate16 past[left].output)
        (truncate16 past[right].output) := by
  change Query.ask r
    ((slParentOrigin p height index left right).eval k past)
    (fun d => .done (truncate16 d)) =
    Query.ask r
      (paddedSeed k.publicKey.seed ++
        statelessAddressBytes p (.xmss height.toUInt32 index.toUInt32) ++
        ((truncate16 past[left].output).val ++
          (truncate16 past[right].output).val))
      (fun d => .done (truncate16 d))
  rw [sl_parent_exact k past p height index left right hl hr]

end Shrincs.Security.ROM.FirstHidden
