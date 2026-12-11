import Proofs.SourceTrace

namespace Shrincs.Security.ROM.FirstHidden
open Shared

set_option maxRecDepth 4096

structure SameMaterial (a b : StatefulSecretKey) : Prop where
  skSeed : a.skSeed = b.skSeed
  skPrf : a.skPrf = b.skPrf
  publicSeed : a.publicKey.seed = b.publicKey.seed

theorem OriginExpr.eval_same_material {a b : StatefulSecretKey}
    (same : SameMaterial a b) (tr : Trace) (expr : OriginExpr) :
    expr.eval a tr = expr.eval b tr := by
  induction expr with
  | literal _ | reply _ => rfl
  | skSeed => exact congrArg Subtype.val same.skSeed
  | skPrf => exact congrArg Subtype.val same.skPrf
  | publicSeed => exact congrArg Subtype.val same.publicSeed
  | append left right ihL ihR => simp only [OriginExpr.eval,ihL,ihR]
  | xor _ value ih => exact congrArg (List.map _) ih
  | take _ value ih => exact congrArg (List.take _) ih

theorem supported_same_material {a b : StatefulSecretKey}
    (same : SameMaterial a b) (past : Trace) (input : Bytes)
    (h : SupportedInput a past input) : SupportedInput b past input := by
  rcases h with replay | ⟨expr,well,bytes,source⟩
  · exact Or.inl replay
  · exact Or.inr ⟨expr,well,(expr.eval_same_material same past).symm.trans bytes,source⟩

theorem trace_same_material {a b : StatefulSecretKey}
    (same : SameMaterial a b) :
    ∀ past tr, TraceSourced a past tr → TraceSourced b past tr
  | _, [], _ => trivial
  | past, _::tail, ⟨source,rest⟩ =>
      ⟨supported_same_material same past _ source,
        trace_same_material same (past ++ [_]) tail rest⟩

theorem query_same_material {a b : StatefulSecretKey}
    (same : SameMaterial a b) (past : Trace) (H : Bytes → Digest)
    (p : Query α) (h : QuerySourced a past H p) : QuerySourced b past H p :=
  trace_same_material same past (p.audit H).2 h

private theorem read_map_query (H : Bytes → Digest) (p : Query α)
    (f : α → β) : (f <$> p).read H = f (p.read H) := by
  change (p >>= fun value => pure (f value)).read H = _
  rw [Shared.read_bind]
  rfl

def keygenAtHeight (height : Nat) (r : Phase) (sk prf seed : Node)
    (layout : Layout) : Query StatefulSecretKey := do
  let sl ← Oracle.tree
    (Oracle.slLeaf (query r) seed sk ⟨4,0⟩)
    (Oracle.slParent (query r) seed ⟨4,0⟩) height 0
  let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl,seed⟩⟩
  let sf ← Oracle.fxValue (query r) base Fxmss.root layout.depth
  return {base with publicKey := ⟨seed,sl,sf⟩}

theorem keygenAtHeight_pinned (r : Phase) (sk prf seed : Node)
    (layout : Layout) :
    keygenAtHeight Params.xmssHeight r sk prf seed layout =
      Oracle.generateKey (query r) sk prf seed layout := rfl

theorem keygenAtHeight_sourced (H : Bytes → Digest) (r : Phase)
    (sk prf seed : Node) (layout : Layout) (height : Nat) :
    let slQ := Oracle.tree
      (Oracle.slLeaf (query r) seed sk ⟨4,0⟩)
      (Oracle.slParent (query r) seed ⟨4,0⟩) height 0
    let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,slQ.read H,seed⟩⟩
    QuerySourced base [] H (keygenAtHeight height r sk prf seed layout) := by
  let slQ := Oracle.tree
    (Oracle.slLeaf (query r) seed sk ⟨4,0⟩)
    (Oracle.slParent (query r) seed ⟨4,0⟩) height 0
  let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,slQ.read H,seed⟩⟩
  let sfQ := Oracle.fxValue (query r) base Fxmss.root layout.depth
  have sl := sl_tree_sourced_produces base H r ⟨4,0⟩ height 0 []
  have sf := sf_tree_sourced_produces base H r layout.depth Fxmss.root (slQ.audit H).2
  have sfThen : QuerySourced base (slQ.audit H).2 H
      (sfQ >>= fun root => pure {base with publicKey := ⟨seed,slQ.read H,root⟩}) := by
    apply sourced_bind base (slQ.audit H).2 H sfQ _ sf.1
    exact sourced_pure base _ H _
  change QuerySourced base [] H
    (slQ >>= fun sl =>
      let key : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl,seed⟩⟩
      Oracle.fxValue (query r) key Fxmss.root layout.depth >>= fun sf =>
        pure {key with publicKey := ⟨seed,sl,sf⟩})
  exact sourced_bind base [] H slQ _ sl.1 sfThen

theorem keygenAtHeight_material (H : Bytes → Digest) (r : Phase)
    (sk prf seed : Node) (layout : Layout) (height : Nat) :
    let slQ := Oracle.tree
      (Oracle.slLeaf (query r) seed sk ⟨4,0⟩)
      (Oracle.slParent (query r) seed ⟨4,0⟩) height 0
    let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,slQ.read H,seed⟩⟩
    SameMaterial base ((keygenAtHeight height r sk prf seed layout).read H) := by
  constructor <;> simp [keygenAtHeight,Shared.read_bind,read_map_query]

def symbolicHeight : Nat := Params.xmssHeight
theorem symbolicHeight_eq : symbolicHeight = Params.xmssHeight := rfl
attribute [irreducible] symbolicHeight

theorem pinned_keygen_sourced (H : Bytes → Digest) (r : Phase)
    (sk prf seed : Node) (layout : Layout) :
    let slQ := Oracle.tree
      (Oracle.slLeaf (query r) seed sk ⟨4,0⟩)
      (Oracle.slParent (query r) seed ⟨4,0⟩) symbolicHeight 0
    let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,slQ.read H,seed⟩⟩
    QuerySourced base [] H (Oracle.generateKey (query r) sk prf seed layout) := by
  have same : keygenAtHeight symbolicHeight r sk prf seed layout =
      Oracle.generateKey (query r) sk prf seed layout := by
    rw [symbolicHeight_eq,keygenAtHeight_pinned]
  rw [← same]
  exact keygenAtHeight_sourced H r sk prf seed layout symbolicHeight

theorem keygenAtHeight_returned_sourced (H : Bytes → Digest) (r : Phase)
    (sk prf seed : Node) (layout : Layout) (height : Nat) :
    let program := keygenAtHeight height r sk prf seed layout
    QuerySourced (program.read H) [] H program := by
  exact query_same_material
    (keygenAtHeight_material H r sk prf seed layout height) [] H _
    (keygenAtHeight_sourced H r sk prf seed layout height)

theorem sampled_keygenAtHeight_sourced {height : Nat} {sk prf seed : Node}
    {layout : Layout} {r : Phase} {ds : List Digest}
    {out : StatefulSecretKey} {tr : Trace} {last : Table}
    (run : (keygenAtHeight height r sk prf seed layout).sample ⟨[],ds⟩ =
      some (out,tr,last)) : TraceSourced out [] tr := by
  let p := keygenAtHeight height r sk prf seed layout
  have sourced := keygenAtHeight_returned_sourced (world last).digest r sk prf seed layout height
  have audited := sampled_audit run
  have output : p.read (world last).digest = out := by
    exact (audit_read (world last).digest p).symm.trans (congrArg Prod.fst audited)
  change TraceSourced (p.read (world last).digest) [] (p.audit (world last).digest).2 at sourced
  rw [audited,output] at sourced
  exact sourced

theorem sampled_pinned_keygen_sourced {sk prf seed : Node}
    {layout : Layout} {r : Phase} {ds : List Digest}
    {out : StatefulSecretKey} {tr : Trace} {last : Table}
    (run : (Oracle.generateKey (query r) sk prf seed layout).sample ⟨[],ds⟩ =
      some (out,tr,last)) : TraceSourced out [] tr := by
  have same : keygenAtHeight symbolicHeight r sk prf seed layout =
      Oracle.generateKey (query r) sk prf seed layout := by
    rw [symbolicHeight_eq,keygenAtHeight_pinned]
  have run' : (keygenAtHeight symbolicHeight r sk prf seed layout).sample ⟨[],ds⟩ =
      some (out,tr,last) := by simpa only [same] using run
  exact sampled_keygenAtHeight_sourced run'

theorem sample_bind_trace (p : Query α) (f : α → Query β) (start : Table) :
    (p >>= f).sample start = do
      let (value,front,middle) ← p.sample start
      let (result,back,last) ← (f value).sample middle
      return (result,front ++ back,last) := by
  induction p generalizing start with
  | done value =>
    change (f value).sample start =
      (do let (result,back,last) ← (f value).sample start
          return (result,[] ++ back,last))
    cases h : (f value).sample start with
    | none => rfl
    | some res => obtain ⟨result,back,last⟩ := res; rfl
  | ask role input next ih =>
    cases answer : start.answer input with
    | none =>
      change (Query.ask role input (fun d => next d >>= f)).sample start = _
      simp [Query.sample,answer]
    | some pair =>
      obtain ⟨digest,middle⟩ := pair
      change (Query.ask role input (fun d => next d >>= f)).sample start = _
      simp [Query.sample,answer,Option.bind]
      rw [ih digest middle]
      cases h : (next digest).sample middle with
      | none => simp
      | some res =>
        obtain ⟨value,front,lastMiddle⟩ := res
        cases final : (f value).sample lastMiddle with
        | none => simp [final]
        | some out =>
          obtain ⟨result,back,last⟩ := out
          simp [final,List.cons_append]

end Shrincs.Security.ROM.FirstHidden
