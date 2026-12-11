import Proofs.StrongCombinators

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

theorem OriginExpr.sourceFootprint_same_material {a b : StatefulSecretKey}
    (same : SameMaterial a b) (tr : Trace) (expr : OriginExpr) :
    expr.sourceFootprint a tr = expr.sourceFootprint b tr := by
  induction expr with
  | literal _ | publicSeed | reply _ => rfl
  | skSeed => simp [OriginExpr.sourceFootprint,same.skSeed]
  | skPrf => simp [OriginExpr.sourceFootprint,same.skPrf]
  | append left right ihL ihR =>
    simp only [OriginExpr.sourceFootprint,ihL,ihR,
      OriginExpr.eval_same_material same tr left]
  | xor _ value ih => exact ih
  | take _ value ih => exact congrArg (List.filter _) ih

theorem active_supported_same_material {a b : StatefulSecretKey}
    (same : SameMaterial a b) (past : Trace) (input : Bytes)
    (source : ActiveSupportedInput a past input) :
    ActiveSupportedInput b past input := by
  rcases source with replay | ⟨expr,well,bytes,active⟩
  · exact Or.inl replay
  · refine Or.inr ⟨expr,well,?_,?_⟩
    · exact (expr.eval_same_material same past).symm.trans bytes
    · change expr.sourceFootprint b past ≠ []
      rw [← expr.sourceFootprint_same_material same past]
      exact active

theorem active_trace_same_material {a b : StatefulSecretKey}
    (same : SameMaterial a b) :
    ∀ past tr, ActiveTraceSourced a past tr → ActiveTraceSourced b past tr
  | _, [], _ => trivial
  | past, _::tail, ⟨source,rest⟩ =>
      ⟨active_supported_same_material same past _ source,
        active_trace_same_material same (past ++ [_]) tail rest⟩

theorem active_query_same_material {a b : StatefulSecretKey}
    (same : SameMaterial a b) (past : Trace) (H : Bytes → Digest)
    (p : Query α) (source : ActiveQuerySourced a past H p) :
    ActiveQuerySourced b past H p :=
  active_trace_same_material same past (p.audit H).2 source

theorem active_keygenAtHeight (H : Bytes → Digest) (r : Phase)
    (sk prf seed : Node) (layout : Layout) (height : Nat) :
    let slQ := Oracle.tree
      (Oracle.slLeaf (query r) seed sk ⟨4,0⟩)
      (Oracle.slParent (query r) seed ⟨4,0⟩) height 0
    let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,slQ.read H,seed⟩⟩
    ActiveQuerySourced base [] H (keygenAtHeight height r sk prf seed layout) := by
  let slQ := Oracle.tree
    (Oracle.slLeaf (query r) seed sk ⟨4,0⟩)
    (Oracle.slParent (query r) seed ⟨4,0⟩) height 0
  let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,slQ.read H,seed⟩⟩
  let sfQ := Oracle.fxValue (query r) base Fxmss.root layout.depth
  have sl := active_sl_tree_produces base H r ⟨4,0⟩ height 0 []
  have sf := active_sf_tree_produces base H r layout.depth Fxmss.root (slQ.audit H).2
  have sfThen : ActiveQuerySourced base (slQ.audit H).2 H
      (sfQ >>= fun root => pure {base with publicKey := ⟨seed,slQ.read H,root⟩}) := by
    apply active_bind base (slQ.audit H).2 H sfQ _ sf.1
    exact active_pure base _ H _
  change ActiveQuerySourced base [] H
    (slQ >>= fun sl =>
      let key : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl,seed⟩⟩
      Oracle.fxValue (query r) key Fxmss.root layout.depth >>= fun sf =>
        pure {key with publicKey := ⟨seed,sl,sf⟩})
  exact active_bind base [] H slQ _ sl.1 sfThen

theorem active_keygenAtHeight_returned (H : Bytes → Digest) (r : Phase)
    (sk prf seed : Node) (layout : Layout) (height : Nat) :
    let program := keygenAtHeight height r sk prf seed layout
    ActiveQuerySourced (program.read H) [] H program := by
  exact active_query_same_material
    (keygenAtHeight_material H r sk prf seed layout height) [] H _
    (active_keygenAtHeight H r sk prf seed layout height)

theorem sampled_active_keygenAtHeight
    {height : Nat} {sk prf seed : Node} {layout : Layout} {r : Phase}
    {ds : List Digest} {out : StatefulSecretKey} {tr : Trace} {last : Table}
    (run : (keygenAtHeight height r sk prf seed layout).sample ⟨[],ds⟩ =
      some (out,tr,last)) : ActiveTraceSourced out [] tr := by
  let p := keygenAtHeight height r sk prf seed layout
  have sourced := active_keygenAtHeight_returned
    (world last).digest r sk prf seed layout height
  have audited := sampled_audit run
  have output : p.read (world last).digest = out := by
    exact (audit_read (world last).digest p).symm.trans
      (congrArg Prod.fst audited)
  change ActiveTraceSourced (p.read (world last).digest) []
    (p.audit (world last).digest).2 at sourced
  rw [audited,output] at sourced
  exact sourced

theorem sampled_active_pinned_keygen
    {sk prf seed : Node} {layout : Layout} {r : Phase}
    {ds : List Digest} {out : StatefulSecretKey} {tr : Trace} {last : Table}
    (run : (Oracle.generateKey (query r) sk prf seed layout).sample ⟨[],ds⟩ =
      some (out,tr,last)) : ActiveTraceSourced out [] tr := by
  have same : keygenAtHeight symbolicHeight r sk prf seed layout =
      Oracle.generateKey (query r) sk prf seed layout := by
    rw [symbolicHeight_eq,keygenAtHeight_pinned]
  have run' : (keygenAtHeight symbolicHeight r sk prf seed layout).sample ⟨[],ds⟩ =
      some (out,tr,last) := by simpa only [same] using run
  exact sampled_active_keygenAtHeight run'

theorem sampled_game_active_keygen_prefix
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last)) :
    let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
    let gen := Oracle.generateKey (query .keygen)
      (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
    ∃ key front middle suffix,
      gen.sample ⟨[],ds⟩ = some (key,front,middle) ∧
      tr = front ++ suffix ∧ ActiveTraceSourced key [] front := by
  let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
  let gen := Oracle.generateKey (query .keygen)
    (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
  change (gen >>= fun key =>
    interact key b (b.stateful+b.stateless+b.hash+1) {}
      (A r key.publicKey.bytes) >>= fun result =>
        finish key.publicKey result).sample ⟨[],ds⟩ = some (out,tr,last) at run
  rw [sample_bind_trace] at run
  cases frontRun : gen.sample ⟨[],ds⟩ with
  | none => simp [frontRun] at run
  | some result =>
    obtain ⟨key,front,middle⟩ := result
    simp [frontRun] at run
    cases back : (interact key b (b.stateful+b.stateless+b.hash+1) {}
      (A r key.publicKey.bytes) >>= fun result =>
        finish key.publicKey result).sample middle with
    | none => simp [back] at run
    | some result =>
      obtain ⟨value,suffix,finalTable⟩ := result
      simp [back] at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      exact ⟨key,front,middle,suffix,frontRun,rfl,
        sampled_active_pinned_keygen frontRun⟩

end Shrincs.Security.ROM.FirstHidden
