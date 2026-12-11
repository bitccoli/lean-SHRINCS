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

/-- The stateful erasure returns the terminal trace prefix alongside the
    ordinary value. This makes source-aware sequential composition possible. -/
def OriginQuery.eraseState (k : StatefulSecretKey) (past : Trace) :
    OriginQuery α → Query (α × Trace)
  | .done value => .done (value,past)
  | .ask phase expr next =>
      let input := expr.eval k past
      .ask phase input fun d =>
        (next d).eraseState k (past ++ [⟨phase,input,d⟩])

/-- Build the continuation from the actual terminal prefix of the first
    source-aware program, rather than from a post-hoc transcript witness. -/
def OriginQuery.bindAt (k : StatefulSecretKey) (past : Trace)
    (program : OriginQuery α) (next : α → Trace → OriginQuery β) :
    OriginQuery β :=
  match program with
  | .done value => next value past
  | .ask phase expr cont =>
      .ask phase expr fun d =>
        (cont d).bindAt k (past ++ [⟨phase,expr.eval k past,d⟩]) next

/-- A property of every possible terminal value and prefix, including all
    adaptive oracle replies. This is stronger than checking one hash tape. -/
def OriginQuery.AllDoneAt (k : StatefulSecretKey) (past : Trace)
    (P : α → Trace → Prop) : OriginQuery α → Prop
  | .done value => P value past
  | .ask phase expr next =>
      ∀ d, (next d).AllDoneAt k
        (past ++ [⟨phase,expr.eval k past,d⟩]) P

theorem OriginQuery.allDoneAt_mono (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α)
    (P Q : α → Trace → Prop)
    (old : program.AllDoneAt k past P)
    (implies : ∀ value tr, P value tr → Q value tr) :
    program.AllDoneAt k past Q := by
  induction program generalizing past with
  | done value => exact implies value past old
  | ask phase expr next ih =>
      intro d
      exact ih d _ (old d)

theorem OriginQuery.allDoneAt_and (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α)
    (P Q : α → Trace → Prop)
    (left : program.AllDoneAt k past P)
    (right : program.AllDoneAt k past Q) :
    program.AllDoneAt k past (fun value tr => P value tr ∧ Q value tr) := by
  induction program generalizing past with
  | done value => exact ⟨left,right⟩
  | ask phase expr next ih =>
      intro d
      exact ih d _ (left d) (right d)

theorem OriginQuery.bindAt_allDoneAt (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α)
    (next : α → Trace → OriginQuery β) (P : β → Trace → Prop)
    (front : program.AllDoneAt k past
      (fun value tr => (next value tr).AllDoneAt k tr P)) :
    (program.bindAt k past next).AllDoneAt k past P := by
  induction program generalizing past with
  | done value => exact front
  | ask phase expr cont ih =>
      intro d
      exact ih d _ (front d)

theorem OriginQuery.bindAt_sound_reachable (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α)
    (next : α → Trace → OriginQuery β)
    (front : program.SourceSound k past)
    (back : program.AllDoneAt k past
      (fun value tr => (next value tr).SourceSound k tr)) :
    (program.bindAt k past next).SourceSound k past := by
  induction program generalizing past with
  | done value => exact back
  | ask phase expr cont ih =>
      rcases front with ⟨well,active,tail⟩
      exact ⟨well,active,fun d => ih d _ (tail d) (back d)⟩

theorem OriginQuery.allDoneAt_terminal (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α)
    (P : α → Trace → Prop)
    (all : program.AllDoneAt k past P)
    (H : Bytes → Digest) :
    let result := (program.eraseState k past).read H
    P result.1 result.2 := by
  induction program generalizing past with
  | done value => exact all
  | ask phase expr next ih =>
      exact ih (H (expr.eval k past)) _ (all _)

theorem OriginQuery.allDoneAt_extends (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α) :
    program.AllDoneAt k past (fun _ tr => ∃ suffix, tr = past ++ suffix) := by
  induction program generalizing past with
  | done value => exact ⟨[],by simp⟩
  | ask phase expr next ih =>
      intro d
      let row : Entry := ⟨phase,expr.eval k past,d⟩
      apply OriginQuery.allDoneAt_mono k (past ++ [row]) (next d)
        (fun _ tr => ∃ suffix, tr = (past ++ [row]) ++ suffix)
        (fun _ tr => ∃ suffix, tr = past ++ suffix)
        (ih d (past ++ [row]))
      intro value tr h
      obtain ⟨suffix,eq⟩ := h
      exact ⟨[row] ++ suffix,by
        rw [eq,List.append_assoc]⟩

theorem OriginQuery.allDoneAt_true (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α) :
    program.AllDoneAt k past (fun _ _ => True) := by
  induction program generalizing past with
  | done value => trivial
  | ask phase expr next ih =>
      intro d
      exact ih d _

theorem OriginQuery.bindAt_sound {k : StatefulSecretKey} {past : Trace}
    {program : OriginQuery α} {next : α → Trace → OriginQuery β}
    (front : program.SourceSound k past)
    (back : ∀ value tr, (next value tr).SourceSound k tr) :
    (program.bindAt k past next).SourceSound k past := by
  induction program generalizing past with
  | done value => exact back value past
  | ask phase expr cont ih =>
      rcases front with ⟨well,active,tail⟩
      exact ⟨well,active,fun d => ih d (tail d)⟩

theorem OriginQuery.eraseState_bindAt (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α)
    (next : α → Trace → OriginQuery β) :
    (program.bindAt k past next).eraseState k past =
      (program.eraseState k past) >>= fun (value,tr) =>
        (next value tr).eraseState k tr := by
  induction program generalizing past with
  | done value => rfl
  | ask phase expr cont ih =>
      change Query.ask phase (expr.eval k past)
          (fun d => ((cont d).bindAt k
            (past ++ [⟨phase,expr.eval k past,d⟩]) next).eraseState k
              (past ++ [⟨phase,expr.eval k past,d⟩])) =
        Query.ask phase (expr.eval k past)
          (fun d => (cont d).eraseState k
            (past ++ [⟨phase,expr.eval k past,d⟩]) >>=
              fun (value,tr) => (next value tr).eraseState k tr)
      exact congrArg (Query.ask phase (expr.eval k past))
        (funext fun d => ih d _)

/-- If each continuation erases to the same ordinary program for every
    terminal prefix, trace-aware composition erases to ordinary monadic bind. -/
theorem OriginQuery.erase_bindAt (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α)
    (next : α → Trace → OriginQuery β) (ordinary : α → Query β)
    (back : ∀ value tr, (next value tr).erase k tr = ordinary value) :
    (program.bindAt k past next).erase k past =
      program.erase k past >>= ordinary := by
  induction program generalizing past with
  | done value => exact back value past
  | ask phase expr cont ih =>
      change Query.ask phase (expr.eval k past)
          (fun d => ((cont d).bindAt k
            (past ++ [⟨phase,expr.eval k past,d⟩]) next).erase k
              (past ++ [⟨phase,expr.eval k past,d⟩])) =
        Query.ask phase (expr.eval k past)
          (fun d => (cont d).erase k
            (past ++ [⟨phase,expr.eval k past,d⟩]) >>= ordinary)
      exact congrArg (Query.ask phase (expr.eval k past))
        (funext fun d => ih d _)

/-- Projection of a trace-aware continuation may erase to a fixed ordinary
    program even when its unprojected provenance annotations depend on the
    terminal trace. -/
theorem OriginQuery.erase_bindAt_map (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α)
    (next : α → Trace → OriginQuery β) (project : β → γ)
    (ordinary : α → Query γ)
    (back : ∀ value tr,
      ((next value tr).erase k tr >>= fun result => pure (project result)) =
        ordinary value) :
    ((program.bindAt k past next).erase k past >>=
      fun result => pure (project result)) =
      program.erase k past >>= ordinary := by
  induction program generalizing past with
  | done value => exact back value past
  | ask phase expr cont ih =>
      change Query.ask phase (expr.eval k past)
          (fun d => ((cont d).bindAt k
            (past ++ [⟨phase,expr.eval k past,d⟩]) next).erase k
              (past ++ [⟨phase,expr.eval k past,d⟩]) >>=
                fun result => pure (project result)) =
        Query.ask phase (expr.eval k past)
          (fun d => (cont d).erase k
            (past ++ [⟨phase,expr.eval k past,d⟩]) >>= ordinary)
      exact congrArg (Query.ask phase (expr.eval k past))
        (funext fun d => ih d _)

theorem OriginQuery.erase_bindAt_map_reachable (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α)
    (next : α → Trace → OriginQuery β) (project : β → γ)
    (ordinary : α → Query γ)
    (back : program.AllDoneAt k past
      (fun value tr =>
        ((next value tr).erase k tr >>= fun result => pure (project result)) =
          ordinary value)) :
    ((program.bindAt k past next).erase k past >>=
      fun result => pure (project result)) =
      program.erase k past >>= ordinary := by
  induction program generalizing past with
  | done value => exact back
  | ask phase expr cont ih =>
      change Query.ask phase (expr.eval k past)
          (fun d => ((cont d).bindAt k
            (past ++ [⟨phase,expr.eval k past,d⟩]) next).erase k
              (past ++ [⟨phase,expr.eval k past,d⟩]) >>=
                fun result => pure (project result)) =
        Query.ask phase (expr.eval k past)
          (fun d => (cont d).erase k
            (past ++ [⟨phase,expr.eval k past,d⟩]) >>= ordinary)
      exact congrArg (Query.ask phase (expr.eval k past))
        (funext fun d => ih d _ (back d))

theorem OriginQuery.eraseState_fst (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α) :
    (program.eraseState k past) >>= (fun result => .done result.1) =
      program.erase k past := by
  induction program generalizing past with
  | done value => rfl
  | ask phase expr cont ih =>
      change Query.ask phase (expr.eval k past)
          (fun d => (cont d).eraseState k
            (past ++ [⟨phase,expr.eval k past,d⟩]) >>=
              fun result => .done result.1) =
        Query.ask phase (expr.eval k past)
          (fun d => (cont d).erase k
            (past ++ [⟨phase,expr.eval k past,d⟩]))
      exact congrArg (Query.ask phase (expr.eval k past))
        (funext fun d => ih d _)

/-- The extra state returned by the annotated interpreter is exactly the
    input prefix followed by the ordinary hash-call trace. -/
theorem OriginQuery.eraseState_audit (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α) (H : Bytes → Digest) :
    (program.eraseState k past).audit H =
      ((((program.erase k past).audit H).1,
        past ++ ((program.erase k past).audit H).2),
        ((program.erase k past).audit H).2) := by
  induction program generalizing past with
  | done value => simp [OriginQuery.eraseState,OriginQuery.erase,Query.audit]
  | ask phase expr cont ih =>
      let row : Entry := ⟨phase,expr.eval k past,H (expr.eval k past)⟩
      have child := ih (H (expr.eval k past)) (past ++ [row])
      have value := congrArg Prod.fst child
      have trace := congrArg Prod.snd child
      simp only [OriginQuery.eraseState,OriginQuery.erase,Query.audit]
      rw [value,trace]
      simp [row,List.append_assoc]

theorem OriginQuery.eraseState_trace (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α) (H : Bytes → Digest) :
    ((program.eraseState k past).read H).2 =
      past ++ ((program.erase k past).audit H).2 := by
  simpa only [Shared.audit_read] using
    congrArg (fun result : (α × Trace) × Trace => result.1.2)
      (program.eraseState_audit k past H)

theorem OriginQuery.eraseState_read_bindAt (k : StatefulSecretKey)
    (past : Trace) (program : OriginQuery α)
    (next : α → Trace → OriginQuery β) (H : Bytes → Digest) :
    ((program.bindAt k past next).eraseState k past).read H =
      let first := (program.eraseState k past).read H
      ((next first.1 first.2).eraseState k first.2).read H := by
  rw [OriginQuery.eraseState_bindAt]
  rw [Shared.read_bind]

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

/-- The first WOTS+C chain step obtains its predecessor from the immediately
    preceding secret-PRF reply. `bindAt` selects that reply index while the
    program is built, before the chain-step oracle answer. -/
def sfFirstStepOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (c : Nat) : OriginQuery Node :=
  (sfSecretOriginQuery r k p c).bindAt k past fun _ tr =>
    sfStepOriginQuery r p c 0 (tr.length - 1)

theorem sf_first_step_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (c : Nat) :
    (sfFirstStepOriginQuery r k past p c).SourceSound k past := by
  change (OriginQuery.ask r (sfSecretOrigin k p c)
    (fun d => sfStepOriginQuery r p c 0
      ((past ++ [(⟨r,(sfSecretOrigin k p c).eval k past,d⟩ : Entry)]).length - 1))).SourceSound k past
  refine ⟨?_,sf_secret_active k past p c,?_⟩
  · simp [sfSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed]
  · intro d
    let row : Entry := ⟨r,(sfSecretOrigin k p c).eval k past,d⟩
    have early : past.length < (past ++ [row]).length := by simp
    simpa using sf_step_origin_sound r k
      (past ++ [row])
      p c 0 past.length early

theorem sf_first_step_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (c : Nat) :
    (sfFirstStepOriginQuery r k past p c).erase k past =
      (Oracle.sfSecret (query r) k p c >>= fun value =>
        Oracle.sfStep (query r) k.publicKey.seed p c 0 value) := by
  let input := (sfSecretOrigin k p c).eval k past
  simp only [sfFirstStepOriginQuery,OriginQuery.bindAt,
    sfSecretOriginQuery,OriginQuery.erase]
  change Query.ask r input (fun d =>
      (sfStepOriginQuery r p c 0
        ((past ++ [(⟨r,input,d⟩ : Entry)]).length - 1)).erase k
        (past ++ [⟨r,input,d⟩])) =
    Query.ask r input (fun d =>
      Oracle.sfStep (query r) k.publicKey.seed p c 0 (truncate16 d))
  congr 1
  funext d
  have length : (past ++ [(⟨r,input,d⟩ : Entry)]).length - 1 = past.length := by simp
  rw [length]
  have early : past.length < (past ++ [(⟨r,input,d⟩ : Entry)]).length := by simp
  have step := sf_step_origin_erases r k
    (past ++ [⟨r,input,d⟩]) p c 0 past.length early
  simpa [List.getElem_append_right] using step

def slFirstStepOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (c : Nat) : OriginQuery Node :=
  (slSecretOriginQuery r s c).bindAt k past fun _ tr =>
    slStepOriginQuery r s c 0 (tr.length - 1)

theorem sl_first_step_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (c : Nat) :
    (slFirstStepOriginQuery r k past s c).SourceSound k past := by
  change (OriginQuery.ask r (slSecretOrigin s c)
    (fun d => slStepOriginQuery r s c 0
      ((past ++ [(⟨r,(slSecretOrigin s c).eval k past,d⟩ : Entry)]).length - 1))).SourceSound k past
  refine ⟨?_,sl_secret_active k past s c,?_⟩
  · simp [slSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed]
  · intro d
    let row : Entry := ⟨r,(slSecretOrigin s c).eval k past,d⟩
    have early : past.length < (past ++ [row]).length := by simp
    simpa using sl_step_origin_sound r k (past ++ [row])
      s c 0 past.length early

theorem sl_first_step_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (c : Nat) :
    (slFirstStepOriginQuery r k past s c).erase k past =
      (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c >>= fun value =>
        Oracle.slStep (query r) k.publicKey.seed s c 0 value) := by
  let input := (slSecretOrigin s c).eval k past
  simp only [slFirstStepOriginQuery,OriginQuery.bindAt,
    slSecretOriginQuery,OriginQuery.erase]
  change Query.ask r input (fun d =>
      (slStepOriginQuery r s c 0
        ((past ++ [(⟨r,input,d⟩ : Entry)]).length - 1)).erase k
        (past ++ [⟨r,input,d⟩])) =
    Query.ask r input (fun d =>
      Oracle.slStep (query r) k.publicKey.seed s c 0 (truncate16 d))
  congr 1
  funext d
  have length : (past ++ [(⟨r,input,d⟩ : Entry)]).length - 1 = past.length := by simp
  rw [length]
  have early : past.length < (past ++ [(⟨r,input,d⟩ : Entry)]).length := by simp
  have step := sl_step_origin_erases r k
    (past ++ [⟨r,input,d⟩]) s c 0 past.length early
  simpa [List.getElem_append_right] using step

end Shrincs.Security.ROM.FirstHidden
