import Proofs.OriginExpr

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The local trace invariant used when composing honest hash programs. A
    source expression has to name a private seed or an earlier hash reply;
    a cache replay is tracked separately. Exact byte equality alone remains
    insufficient for a causal claim unless the invariant is proved by
    induction over the original program's call constructors. -/
def SupportedInput (k : StatefulSecretKey) (past : Trace) (input : Bytes) : Prop :=
  (∃ e ∈ past, e.input = input) ∨
    ∃ expr : OriginExpr,
      expr.WellFormed past past.length ∧
      expr.eval k past = input ∧
      (expr.secretSource = true ∨ expr.replySources ≠ [])

def TraceSourced (k : StatefulSecretKey) : Trace → Trace → Prop
  | _, [] => True
  | past, e::tail => SupportedInput k past e.input ∧
      TraceSourced k (past ++ [e]) tail

theorem traceSourced_append (k : StatefulSecretKey) (past first second : Trace)
    (head : TraceSourced k past first)
    (tail : TraceSourced k (past ++ first) second) :
    TraceSourced k past (first ++ second) := by
  induction first generalizing past with
  | nil => simpa using tail
  | cons e rest ih =>
    obtain ⟨source,remaining⟩ := head
    refine ⟨source,ih (past ++ [e]) remaining ?_⟩
    simpa [List.append_assoc] using tail

def QuerySourced (k : StatefulSecretKey) (past : Trace) (H : Bytes → Digest)
    (p : Query α) : Prop := TraceSourced k past (p.audit H).2

def PriorProduces (past : Trace) (value : Node) : Prop :=
  ∃ i, ∃ hi : i < past.length, truncate16 past[i].output = value

theorem prior_produces_append {past extra : Trace} {value : Node}
    (old : PriorProduces past value) : PriorProduces (past ++ extra) value := by
  obtain ⟨i,hi,same⟩ := old
  refine ⟨i,by simp; omega,?_⟩
  simpa [List.getElem_append_left hi] using same

theorem latest_produces (past : Trace) (entry : Entry) :
    PriorProduces (past ++ [entry]) (truncate16 entry.output) := by
  refine ⟨past.length,by simp,?_⟩
  simp [List.getElem_append_right]

theorem final_hash_produces (past : Trace) (H : Bytes → Digest)
    (r : Phase) (p : Query α) (input : α → Bytes) :
    let program := p >>= fun value => truncate16 <$> query r (input value)
    PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let a := input (p.read H)
  let entry : Entry := ⟨r,a,H a⟩
  have tailTrace : ((truncate16 <$> query r a).audit H).2 = [entry] := rfl
  have tailRead : (truncate16 <$> query r a).read H = truncate16 entry.output := rfl
  have produced := latest_produces (past ++ (p.audit H).2) entry
  change PriorProduces (past ++ ((p >>= fun value => truncate16 <$> query r (input value)).audit H).2)
    ((p >>= fun value => truncate16 <$> query r (input value)).read H)
  rw [Replay.audit_bind,Shared.read_bind]
  change PriorProduces (past ++ ((p.audit H).2 ++ [entry])) (truncate16 entry.output)
  simpa [List.append_assoc] using produced

theorem sourced_bind (k : StatefulSecretKey) (past : Trace) (H : Bytes → Digest)
    (p : Query α) (f : α → Query β)
    (front : QuerySourced k past H p)
    (back : QuerySourced k (past ++ (p.audit H).2) H (f (p.read H))) :
    QuerySourced k past H (p >>= f) := by
  simpa only [QuerySourced,Replay.audit_bind] using
    traceSourced_append k past (p.audit H).2 ((f (p.read H)).audit H).2 front back

theorem sourced_bind_produces (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (p : Query α) (f : α → Query Node)
    (front : QuerySourced k past H p)
    (back : QuerySourced k (past ++ (p.audit H).2) H (f (p.read H)) ∧
      PriorProduces ((past ++ (p.audit H).2) ++ ((f (p.read H)).audit H).2)
        ((f (p.read H)).read H)) :
    QuerySourced k past H (p >>= f) ∧
      PriorProduces (past ++ ((p >>= f).audit H).2) ((p >>= f).read H) := by
  constructor
  · exact sourced_bind k past H p f front back.1
  · simpa only [Replay.audit_bind,Shared.read_bind,List.append_assoc] using back.2

theorem audit_map_trace (H : Bytes → Digest) (p : Query α) (f : α → β) :
    ((f <$> p).audit H).2 = (p.audit H).2 := by
  change ((p >>= fun value => pure (f value)).audit H).2 = _
  rw [Replay.audit_bind]
  have pureAudit : ((pure (f (p.read H)) : Query β).audit H).2 = [] := rfl
  rw [pureAudit,List.append_nil]

theorem sourced_pure (k : StatefulSecretKey) (past : Trace) (H : Bytes → Digest)
    (v : α) : QuerySourced k past H (pure v : Query α) := trivial

theorem sourced_map (k : StatefulSecretKey) (past : Trace) (H : Bytes → Digest)
    (p : Query α) (f : α → β) (hp : QuerySourced k past H p) :
    QuerySourced k past H (f <$> p) := by
  simpa only [QuerySourced,audit_map_trace] using hp

theorem sourced_query_of_origin (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (input : Bytes) (expr : OriginExpr)
    (well : expr.WellFormed past past.length)
    (exactBytes : expr.eval k past = input)
    (source : expr.secretSource = true ∨ expr.replySources ≠ []) :
    QuerySourced k past H (query r input) := by
  change TraceSourced k past [⟨r,input,H input⟩]
  exact ⟨Or.inr ⟨expr,well,exactBytes,source⟩,trivial⟩

theorem sourced_mapM (k : StatefulSecretKey) (H : Bytes → Digest)
    (items : List α) (f : α → Query β)
    (each : ∀ item past, QuerySourced k past H (f item)) :
    ∀ past, QuerySourced k past H (items.mapM f) := by
  induction items with
  | nil => intro past; exact sourced_pure k past H []
  | cons item rest ih =>
    intro past
    simp only [List.mapM_cons]
    apply sourced_bind k past H (f item) _ (each item past)
    apply sourced_bind k (past ++ ((f item).audit H).2) H (rest.mapM f) _
    · exact ih _
    · exact sourced_pure k _ H _

theorem read_mapM_length (H : Bytes → Digest) (items : List α)
    (f : α → Query β) : ((items.mapM f).read H).length = items.length := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    have head : ((item::rest).mapM f).read H =
        (f item).read H :: (rest.mapM f).read H := by
      simp only [List.mapM_cons,Shared.read_bind]
      rfl
    change (((item::rest).mapM f).read H).length = (item::rest).length
    rw [head]
    simp [ih]

def AllProduced (past : Trace) (values : List Node) : Prop :=
  ∀ value ∈ values, PriorProduces past value

theorem sourced_mapM_produces (k : StatefulSecretKey) (H : Bytes → Digest)
    (items : List α) (f : α → Query Node)
    (each : ∀ item past, QuerySourced k past H (f item) ∧
      PriorProduces (past ++ ((f item).audit H).2) ((f item).read H)) :
    ∀ past, QuerySourced k past H (items.mapM f) ∧
      AllProduced (past ++ ((items.mapM f).audit H).2) ((items.mapM f).read H) := by
  induction items with
  | nil =>
    intro past
    refine ⟨sourced_pure k past H [],?_⟩
    change AllProduced (past ++ []) []
    simp [AllProduced]
  | cons item rest ih =>
    intro past
    let p := f item
    let q := rest.mapM f
    have front := each item past
    have tail := ih (past ++ (p.audit H).2)
    have sourced : QuerySourced k past H ((item::rest).mapM f) :=
      sourced_mapM k H (item::rest) f (fun x t => (each x t).1) past
    refine ⟨sourced,?_⟩
    intro value mem
    simp only [List.mapM_cons,Shared.read_bind,Shared.read_pure] at mem
    rcases List.mem_cons.mp mem with first | later
    · subst value
      have produced := prior_produces_append (extra := (q.audit H).2) front.2
      simpa [List.mapM_cons,Replay.audit_bind,audit_map_trace,
        Shared.read_bind,List.append_assoc,p,q] using produced
    · have produced := tail.2 _ later
      simpa [List.mapM_cons,Replay.audit_bind,audit_map_trace,
        Shared.read_bind,List.append_assoc,p,q] using produced

theorem produced_nodes_origin (k : StatefulSecretKey) (past : Trace)
    (nodes : List Node) (all : AllProduced past nodes) :
    ∃ expr : OriginExpr,
      expr.WellFormed past past.length ∧
      expr.eval k past = nodes.flatMap Subtype.val ∧
      (nodes ≠ [] → expr.replySources ≠ []) := by
  induction nodes with
  | nil =>
    exact ⟨.literal [],trivial,rfl,by simp⟩
  | cons head tail ih =>
    obtain ⟨i,hi,source⟩ := all head List.mem_cons_self
    have tailAll : AllProduced past tail := by
      intro v mem
      exact all v (List.mem_cons_of_mem _ mem)
    obtain ⟨tailExpr,wellTail,evalTail,_⟩ := ih tailAll
    refine ⟨.append (.take 16 (.reply i)) tailExpr,?_,?_,?_⟩
    · exact ⟨⟨hi,hi⟩,wellTail⟩
    · simp [OriginExpr.eval,List.getElem?_eq_getElem hi,truncate16,← source,evalTail]
    · simp [OriginExpr.replySources]

theorem hmac_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (payload : Bytes) :
    QuerySourced k past H (Oracle.hmac (query r)
      (k.skPrf.val ++ List.replicate 48 255) payload) := by
  let key := k.skPrf.val ++ List.replicate 48 255
  let inner := key.map (· ^^^ 0x36) ++ payload
  let outer := key.map (· ^^^ 0x5c) ++ (H inner).val
  have trace : ((Oracle.hmac (query r) key payload).audit H).2 =
      [⟨r,inner,H inner⟩,⟨r,outer,H outer⟩] := rfl
  change TraceSourced k past ((Oracle.hmac (query r) key payload).audit H).2
  rw [trace]
  constructor
  · right
    refine ⟨hmacInnerOrigin payload,by simp [hmacInnerOrigin,hmacKeyOrigin,OriginExpr.WellFormed],
      hmac_inner_exact k past payload,Or.inl (hmac_inner_secret payload)⟩
  · constructor
    · right
      let before := past ++ [⟨r,inner,H inner⟩]
      have index : before[past.length]? = some ⟨r,inner,H inner⟩ := by
        simp [before]
      refine ⟨hmacOuterOrigin past.length,?_,?_,Or.inl (hmac_outer_secret _)⟩
      · simp [hmacOuterOrigin,hmacKeyOrigin,OriginExpr.WellFormed]
      · simp [hmacOuterOrigin,hmacKeyOrigin,OriginExpr.eval,outer,key]
    · trivial

def sfSecretOrigin (k : StatefulSecretKey) (p : Position) (c : Nat) : OriginExpr :=
  .append (.append paddedPublicOrigin (.literal
    (addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32)))) .skSeed

theorem sf_secret_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (c : Nat) :
    QuerySourced k past H (Oracle.sfSecret (query r) k p c) := by
  let input := paddedSeed k.publicKey.seed ++
    addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32) ++ k.skSeed.val
  have trace : ((Oracle.sfSecret (query r) k p c).audit H).2 = [⟨r,input,H input⟩] := rfl
  change TraceSourced k past ((Oracle.sfSecret (query r) k p c).audit H).2
  rw [trace]
  refine ⟨Or.inr ⟨sfSecretOrigin k p c,by simp [sfSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed],?_,Or.inl rfl⟩,trivial⟩
  rfl

def slSecretOrigin (s : Stateless.Site) (c : Nat) : OriginExpr :=
  .append (.append paddedPublicOrigin (.literal
    (statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 c.toUInt32)))) .skSeed

theorem sl_secret_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) (c : Nat) :
    QuerySourced k past H
      (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c) := by
  let input := paddedSeed k.publicKey.seed ++
    statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 c.toUInt32) ++ k.skSeed.val
  have trace : ((Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c).audit H).2 =
      [⟨r,input,H input⟩] := rfl
  change TraceSourced k past
    ((Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c).audit H).2
  rw [trace]
  refine ⟨Or.inr ⟨slSecretOrigin s c,by simp [slSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed],?_,Or.inl rfl⟩,trivial⟩
  rfl

theorem sf_step_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (c j : Nat)
    (value : Node) (producer : Nat) (early : producer < past.length)
    (same : truncate16 past[producer].output = value) :
    QuerySourced k past H
      (Oracle.sfStep (query r) k.publicKey.seed p c j value) := by
  let input := paddedSeed k.publicKey.seed ++
    addressBytes p (.chain c.toUInt32 j.toUInt32) ++ value.val
  have trace : ((Oracle.sfStep (query r) k.publicKey.seed p c j value).audit H).2 =
      [⟨r,input,H input⟩] := rfl
  change TraceSourced k past
    ((Oracle.sfStep (query r) k.publicKey.seed p c j value).audit H).2
  rw [trace]
  refine ⟨Or.inr ⟨sfChainOrigin p c.toUInt32 j.toUInt32 producer,
    sf_chain_well_formed past p c.toUInt32 j.toUInt32 producer past.length early early,?_,Or.inr ?_⟩,trivial⟩
  · rw [sf_chain_exact k past p c.toUInt32 j.toUInt32 producer early,same]
  · simp [sf_chain_reply]

theorem sl_step_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) (c j : Nat)
    (value : Node) (producer : Nat) (early : producer < past.length)
    (same : truncate16 past[producer].output = value) :
    QuerySourced k past H
      (Oracle.slStep (query r) k.publicKey.seed s c j value) := by
  let input := paddedSeed k.publicKey.seed ++
    statelessAddressBytes s.position
      (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32) ++ value.val
  have trace : ((Oracle.slStep (query r) k.publicKey.seed s c j value).audit H).2 =
      [⟨r,input,H input⟩] := rfl
  change TraceSourced k past
    ((Oracle.slStep (query r) k.publicKey.seed s c j value).audit H).2
  rw [trace]
  refine ⟨Or.inr ⟨slChainOrigin s c j producer,?_,?_,Or.inr ?_⟩,trivial⟩
  · simp [slChainOrigin,paddedPublicOrigin,OriginExpr.WellFormed,early]
  · rw [sl_chain_exact k past s c j producer early,same]
  · simp [slChainOrigin,OriginExpr.replySources]

theorem sf_parent_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position)
    (left right : Node) (leftIndex rightIndex : Nat)
    (hl : leftIndex < past.length) (hr : rightIndex < past.length)
    (leftValue : truncate16 past[leftIndex].output = left)
    (rightValue : truncate16 past[rightIndex].output = right) :
    QuerySourced k past H
      (parentHash (query r) k.publicKey.seed p left right) := by
  let input := paddedSeed k.publicKey.seed ++ addressBytes p .tree ++
    (left.val ++ right.val)
  have trace : ((parentHash (query r) k.publicKey.seed p left right).audit H).2 =
      [⟨r,input,H input⟩] := rfl
  change TraceSourced k past
    ((parentHash (query r) k.publicKey.seed p left right).audit H).2
  rw [trace]
  refine ⟨Or.inr ⟨sfParentOrigin p leftIndex rightIndex,
    sf_parent_well_formed past p leftIndex rightIndex past.length hl hr hl hr,?_,Or.inr ?_⟩,trivial⟩
  · rw [sf_parent_exact k past p leftIndex rightIndex hl hr,leftValue,rightValue]
  · simp [sf_parent_replies]

theorem sl_parent_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (height index : Nat)
    (left right : Node) (leftIndex rightIndex : Nat)
    (hl : leftIndex < past.length) (hr : rightIndex < past.length)
    (leftValue : truncate16 past[leftIndex].output = left)
    (rightValue : truncate16 past[rightIndex].output = right) :
    QuerySourced k past H
      (Oracle.slParent (query r) k.publicKey.seed p height index left right) := by
  let input := paddedSeed k.publicKey.seed ++
    statelessAddressBytes p (.xmss height.toUInt32 index.toUInt32) ++
      (left.val ++ right.val)
  have trace : ((Oracle.slParent (query r) k.publicKey.seed p height index left right).audit H).2 =
      [⟨r,input,H input⟩] := rfl
  change TraceSourced k past
    ((Oracle.slParent (query r) k.publicKey.seed p height index left right).audit H).2
  rw [trace]
  refine ⟨Or.inr ⟨slParentOrigin p height index leftIndex rightIndex,?_,?_,Or.inr ?_⟩,trivial⟩
  · simp [slParentOrigin,paddedPublicOrigin,OriginExpr.WellFormed,hl,hr]
  · rw [sl_parent_exact k past p height index leftIndex rightIndex hl hr,leftValue,rightValue]
  · simp [slParentOrigin,OriginExpr.replySources]

theorem sf_parent_sourced_produces (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position)
    (left right : Node) (leftSource : PriorProduces past left)
    (rightSource : PriorProduces past right) :
    let program := parentHash (query r) k.publicKey.seed p left right
    QuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  obtain ⟨li,hl,lv⟩ := leftSource
  obtain ⟨ri,hr,rv⟩ := rightSource
  refine ⟨sf_parent_sourced k past H r p left right li ri hl hr lv rv,?_⟩
  let input := paddedSeed k.publicKey.seed ++ addressBytes p .tree ++
    (left.val ++ right.val)
  let entry : Entry := ⟨r,input,H input⟩
  have trace : ((parentHash (query r) k.publicKey.seed p left right).audit H).2 =
      [entry] := rfl
  have value : (parentHash (query r) k.publicKey.seed p left right).read H =
      truncate16 entry.output := rfl
  rw [trace,value]
  exact latest_produces past entry

theorem sl_parent_sourced_produces (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (height index : Nat)
    (left right : Node) (leftSource : PriorProduces past left)
    (rightSource : PriorProduces past right) :
    let program := Oracle.slParent (query r) k.publicKey.seed p height index left right
    QuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  obtain ⟨li,hl,lv⟩ := leftSource
  obtain ⟨ri,hr,rv⟩ := rightSource
  refine ⟨sl_parent_sourced k past H r p height index left right li ri hl hr lv rv,?_⟩
  let input := paddedSeed k.publicKey.seed ++
    statelessAddressBytes p (.xmss height.toUInt32 index.toUInt32) ++
    (left.val ++ right.val)
  let entry : Entry := ⟨r,input,H input⟩
  have trace : ((Oracle.slParent (query r) k.publicKey.seed p height index left right).audit H).2 =
      [entry] := rfl
  have value : (Oracle.slParent (query r) k.publicKey.seed p height index left right).read H =
      truncate16 entry.output := rfl
  rw [trace,value]
  exact latest_produces past entry

theorem sf_walk_sourced (k : StatefulSecretKey) (H : Bytes → Digest)
    (r : Phase) (p : Position) (chain : Nat) (n : Nat) :
    ∀ (start : Nat) (value : Node) (past : Trace),
      PriorProduces past value →
      let program := WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p chain)
        start value n
      QuerySourced k past H program ∧
        PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  induction n with
  | zero =>
    intro start value past produced
    change QuerySourced k past H (pure value : Query Node) ∧
      PriorProduces (past ++ []) value
    exact ⟨trivial,by simpa using produced⟩
  | succ n ih =>
    intro start value past produced
    let step := Oracle.sfStep (query r) k.publicKey.seed p chain start value
    let input := paddedSeed k.publicKey.seed ++
      addressBytes p (.chain chain.toUInt32 start.toUInt32) ++ value.val
    let row : Entry := ⟨r,input,H input⟩
    have stepTrace : (step.audit H).2 = [row] := rfl
    have stepRead : step.read H = truncate16 row.output := rfl
    obtain ⟨producer,early,same⟩ := produced
    have front : QuerySourced k past H step :=
      sf_step_sourced k past H r p chain start value producer early same
    have nextProduced : PriorProduces (past ++ (step.audit H).2) (step.read H) := by
      rw [stepTrace,stepRead]
      exact latest_produces past row
    have next := ih (start+1) (step.read H) (past ++ (step.audit H).2) nextProduced
    change QuerySourced k past H
      (step >>= fun v => WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p chain)
        (start+1) v n) ∧
      PriorProduces (past ++ ((step >>= fun v => WotsC.walk
        (Oracle.sfStep (query r) k.publicKey.seed p chain) (start+1) v n).audit H).2)
        ((step >>= fun v => WotsC.walk
          (Oracle.sfStep (query r) k.publicKey.seed p chain) (start+1) v n).read H)
    constructor
    · exact sourced_bind k past H step _ front next.1
    · simpa only [Replay.audit_bind,Shared.read_bind,List.append_assoc] using next.2

theorem sl_walk_sourced (k : StatefulSecretKey) (H : Bytes → Digest)
    (r : Phase) (s : Stateless.Site) (chain : Nat) (n : Nat) :
    ∀ (start : Nat) (value : Node) (past : Trace),
      PriorProduces past value →
      let program := WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s chain)
        start value n
      QuerySourced k past H program ∧
        PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  induction n with
  | zero =>
    intro start value past produced
    change QuerySourced k past H (pure value : Query Node) ∧
      PriorProduces (past ++ []) value
    exact ⟨trivial,by simpa using produced⟩
  | succ n ih =>
    intro start value past produced
    let step := Oracle.slStep (query r) k.publicKey.seed s chain start value
    let input := paddedSeed k.publicKey.seed ++
      statelessAddressBytes s.position
        (.chain s.keypair.toUInt32 chain.toUInt32 start.toUInt32) ++ value.val
    let row : Entry := ⟨r,input,H input⟩
    have stepTrace : (step.audit H).2 = [row] := rfl
    have stepRead : step.read H = truncate16 row.output := rfl
    obtain ⟨producer,early,same⟩ := produced
    have front : QuerySourced k past H step :=
      sl_step_sourced k past H r s chain start value producer early same
    have nextProduced : PriorProduces (past ++ (step.audit H).2) (step.read H) := by
      rw [stepTrace,stepRead]
      exact latest_produces past row
    have next := ih (start+1) (step.read H) (past ++ (step.audit H).2) nextProduced
    change QuerySourced k past H
      (step >>= fun v => WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s chain)
        (start+1) v n) ∧
      PriorProduces (past ++ ((step >>= fun v => WotsC.walk
        (Oracle.slStep (query r) k.publicKey.seed s chain) (start+1) v n).audit H).2)
        ((step >>= fun v => WotsC.walk
          (Oracle.slStep (query r) k.publicKey.seed s chain) (start+1) v n).read H)
    constructor
    · exact sourced_bind k past H step _ front next.1
    · simpa only [Replay.audit_bind,Shared.read_bind,List.append_assoc] using next.2

theorem sf_full_chain_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (chain : Nat) :
    let program := Oracle.sfSecret (query r) k p chain >>= fun value =>
      WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p chain) 0 value 15
    QuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let secret := Oracle.sfSecret (query r) k p chain
  let input := paddedSeed k.publicKey.seed ++
    addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 chain.toUInt32) ++ k.skSeed.val
  let row : Entry := ⟨r,input,H input⟩
  have secretTrace : (secret.audit H).2 = [row] := rfl
  have secretRead : secret.read H = truncate16 row.output := rfl
  have source : QuerySourced k past H secret := sf_secret_sourced k past H r p chain
  have produced : PriorProduces (past ++ (secret.audit H).2) (secret.read H) := by
    rw [secretTrace,secretRead]
    exact latest_produces past row
  have walk := sf_walk_sourced k H r p chain 15 0 (secret.read H)
    (past ++ (secret.audit H).2) produced
  constructor
  · exact sourced_bind k past H secret _ source walk.1
  · simpa only [Replay.audit_bind,Shared.read_bind,List.append_assoc] using walk.2

theorem sl_full_chain_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) (chain : Nat) :
    let program := Oracle.slSecret (query r) k.publicKey.seed k.skSeed s chain >>= fun value =>
      WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s chain) 0 value 15
    QuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let secret := Oracle.slSecret (query r) k.publicKey.seed k.skSeed s chain
  let input := paddedSeed k.publicKey.seed ++
    statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 chain.toUInt32) ++ k.skSeed.val
  let row : Entry := ⟨r,input,H input⟩
  have secretTrace : (secret.audit H).2 = [row] := rfl
  have secretRead : secret.read H = truncate16 row.output := rfl
  have source : QuerySourced k past H secret := sl_secret_sourced k past H r s chain
  have produced : PriorProduces (past ++ (secret.audit H).2) (secret.read H) := by
    rw [secretTrace,secretRead]
    exact latest_produces past row
  have walk := sl_walk_sourced k H r s chain 15 0 (secret.read H)
    (past ++ (secret.audit H).2) produced
  constructor
  · exact sourced_bind k past H secret _ source walk.1
  · simpa only [Replay.audit_bind,Shared.read_bind,List.append_assoc] using walk.2

theorem sf_tips_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) :
    QuerySourced k past H ((List.range 32).mapM fun c => do
      return ← WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p c) 0
        (← Oracle.sfSecret (query r) k p c) 15) := by
  apply sourced_mapM k H (List.range 32)
  intro c before
  exact (sf_full_chain_sourced k before H r p c).1

theorem sl_tips_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (i : Nat) :
    QuerySourced k past H ((List.range 35).mapM fun c => do
      let s : Stateless.Site := ⟨p,i⟩
      return ← WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s c) 0
        (← Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c) 15) := by
  apply sourced_mapM k H (List.range 35)
  intro c before
  exact (sl_full_chain_sourced k before H r ⟨p,i⟩ c).1

theorem sf_tips_produced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) :
    let program := (List.range 32).mapM fun c => do
      return ← WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p c) 0
        (← Oracle.sfSecret (query r) k p c) 15
    QuerySourced k past H program ∧
      AllProduced (past ++ (program.audit H).2) (program.read H) := by
  apply sourced_mapM_produces k H (List.range 32)
  intro c before
  exact sf_full_chain_sourced k before H r p c

theorem sl_tips_produced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (i : Nat) :
    let program := (List.range 35).mapM fun c => do
      let s : Stateless.Site := ⟨p,i⟩
      return ← WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s c) 0
        (← Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c) 15
    QuerySourced k past H program ∧
      AllProduced (past ++ (program.audit H).2) (program.read H) := by
  apply sourced_mapM_produces k H (List.range 35)
  intro c before
  exact sl_full_chain_sourced k before H r ⟨p,i⟩ c

theorem sf_leaf_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (loc : Location) :
    QuerySourced k past H (Oracle.sfLeaf (query r) k loc) := by
  let p := loc.position
  let tipsQ : Query (List Node) := (List.range 32).mapM fun c => do
    return ← WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p c) 0
      (← Oracle.sfSecret (query r) k p c) 15
  let tips := tipsQ.read H
  let before := past ++ (tipsQ.audit H).2
  have group : QuerySourced k past H tipsQ ∧ AllProduced before tips :=
    sf_tips_produced k past H r p
  obtain ⟨tipExpr,well,eval,hasReply⟩ := produced_nodes_origin k before tips group.2
  have nonempty : tips ≠ [] := by
    have size := read_mapM_length H (List.range 32) (fun c => do
      return ← WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p c) 0
        (← Oracle.sfSecret (query r) k p c) 15)
    change tips.length = 32 at size
    intro empty
    simp [empty] at size
  let input := paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk ++
    tips.flatMap Subtype.val
  let expr : OriginExpr :=
    .append (.append paddedPublicOrigin (.literal (addressBytes p .wotsPk))) tipExpr
  have final : QuerySourced k before H (truncate16 <$> query r input) := by
    apply sourced_map k before H (query r input) truncate16
    apply sourced_query_of_origin k before H r input expr
    · exact ⟨⟨by simp [paddedPublicOrigin,OriginExpr.WellFormed],trivial⟩,well⟩
    · simp [expr,paddedPublicOrigin,OriginExpr.eval,paddedSeed,eval,input]
    · right
      simpa [expr,paddedPublicOrigin,OriginExpr.replySources] using hasReply nonempty
  change QuerySourced k past H (tipsQ >>= fun tips =>
    truncate16 <$> query r (paddedSeed k.publicKey.seed ++
      addressBytes p .wotsPk ++ tips.flatMap Subtype.val))
  exact sourced_bind k past H tipsQ _ group.1 final

theorem sl_leaf_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (leafIndex : Nat) :
    QuerySourced k past H
      (Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p leafIndex) := by
  let s : Stateless.Site := ⟨p,leafIndex⟩
  let tipsQ : Query (List Node) := (List.range 35).mapM fun c => do
    return ← WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s c) 0
      (← Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c) 15
  let tips := tipsQ.read H
  let before := past ++ (tipsQ.audit H).2
  have group : QuerySourced k past H tipsQ ∧ AllProduced before tips :=
    sl_tips_produced k past H r p leafIndex
  obtain ⟨tipExpr,well,eval,hasReply⟩ := produced_nodes_origin k before tips group.2
  have nonempty : tips ≠ [] := by
    have size := read_mapM_length H (List.range 35) (fun c => do
      return ← WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s c) 0
        (← Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c) 15)
    change tips.length = 35 at size
    intro empty
    simp [empty] at size
  let address := statelessAddressBytes p (.wotsPk leafIndex.toUInt32)
  let input := paddedSeed k.publicKey.seed ++ address ++ tips.flatMap Subtype.val
  let expr : OriginExpr :=
    .append (.append paddedPublicOrigin (.literal address)) tipExpr
  have final : QuerySourced k before H (truncate16 <$> query r input) := by
    apply sourced_map k before H (query r input) truncate16
    apply sourced_query_of_origin k before H r input expr
    · exact ⟨⟨by simp [paddedPublicOrigin,OriginExpr.WellFormed],trivial⟩,well⟩
    · simp [expr,paddedPublicOrigin,OriginExpr.eval,paddedSeed,eval,input]
    · right
      simpa [expr,paddedPublicOrigin,OriginExpr.replySources] using hasReply nonempty
  change QuerySourced k past H (tipsQ >>= fun tips =>
    truncate16 <$> query r (paddedSeed k.publicKey.seed ++ address ++
      tips.flatMap Subtype.val))
  exact sourced_bind k past H tipsQ _ group.1 final

theorem sf_leaf_sourced_produces (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (loc : Location) :
    QuerySourced k past H (Oracle.sfLeaf (query r) k loc) ∧
      PriorProduces (past ++ ((Oracle.sfLeaf (query r) k loc).audit H).2)
        ((Oracle.sfLeaf (query r) k loc).read H) := by
  refine ⟨sf_leaf_sourced k past H r loc,?_⟩
  let p := loc.position
  let tipsQ : Query (List Node) := (List.range 32).mapM fun c => do
    return ← WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p c) 0
      (← Oracle.sfSecret (query r) k p c) 15
  change PriorProduces (past ++ ((tipsQ >>= fun tips =>
    truncate16 <$> query r (paddedSeed k.publicKey.seed ++
      addressBytes p .wotsPk ++ tips.flatMap Subtype.val)).audit H).2)
    ((tipsQ >>= fun tips => truncate16 <$> query r
      (paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk ++
        tips.flatMap Subtype.val)).read H)
  exact final_hash_produces past H r tipsQ _

theorem sl_leaf_sourced_produces (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (leafIndex : Nat) :
    let program := Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p leafIndex
    QuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  refine ⟨sl_leaf_sourced k past H r p leafIndex,?_⟩
  let s : Stateless.Site := ⟨p,leafIndex⟩
  let tipsQ : Query (List Node) := (List.range 35).mapM fun c => do
    return ← WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s c) 0
      (← Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c) 15
  change PriorProduces (past ++ ((tipsQ >>= fun tips =>
    truncate16 <$> query r (paddedSeed k.publicKey.seed ++
      statelessAddressBytes p (.wotsPk leafIndex.toUInt32) ++
      tips.flatMap Subtype.val)).audit H).2)
    ((tipsQ >>= fun tips => truncate16 <$> query r
      (paddedSeed k.publicKey.seed ++ statelessAddressBytes p
        (.wotsPk leafIndex.toUInt32) ++ tips.flatMap Subtype.val)).read H)
  exact final_hash_produces past H r tipsQ _

theorem sf_tree_sourced_produces (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (n : Nat) :
    ∀ (p : Location) (past : Trace),
      let program := Oracle.fxValue (query r) k p n
      QuerySourced k past H program ∧
        PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  induction n with
  | zero =>
    intro p past
    exact sf_leaf_sourced_produces k past H r p
  | succ n ih =>
    intro p past
    by_cases terminal : k.layout.shape = .ux ∧ p.index = 1
    · simpa [Oracle.fxValue,terminal] using sf_leaf_sourced_produces k past H r p
    · let leftQ := Oracle.fxValue (query r) k (Fxmss.child p 0) n
      let rightQ := Oracle.fxValue (query r) k (Fxmss.child p 1) n
      have left := ih (Fxmss.child p 0) past
      have right := ih (Fxmss.child p 1) (past ++ (leftQ.audit H).2)
      let bothPast := (past ++ (leftQ.audit H).2) ++ (rightQ.audit H).2
      have leftAtBoth : PriorProduces bothPast (leftQ.read H) :=
        prior_produces_append left.2
      have parent := sf_parent_sourced_produces k bothPast H r p.position
        (leftQ.read H) (rightQ.read H) leftAtBoth right.2
      have tail := sourced_bind_produces k (past ++ (leftQ.audit H).2) H rightQ
        (fun right => parentHash (query r) k.publicKey.seed p.position (leftQ.read H) right)
        right.1 parent
      have whole := sourced_bind_produces k past H leftQ
        (fun left => rightQ >>= fun right =>
          parentHash (query r) k.publicKey.seed p.position left right)
        left.1 tail
      simpa [Oracle.fxValue,terminal,leftQ,rightQ] using whole

theorem sl_tree_sourced_produces (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (p : Position) (height : Nat) :
    ∀ (index : Nat) (past : Trace),
      let program := Oracle.tree
        (Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p)
        (Oracle.slParent (query r) k.publicKey.seed p) height index
      QuerySourced k past H program ∧
        PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  induction height with
  | zero =>
    intro index past
    exact sl_leaf_sourced_produces k past H r p index
  | succ height ih =>
    intro index past
    let leaf := Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p
    let branch := Oracle.slParent (query r) k.publicKey.seed p
    let leftQ := Oracle.tree leaf branch height (2*index)
    let rightQ := Oracle.tree leaf branch height (2*index+1)
    have left := ih (2*index) past
    have right := ih (2*index+1) (past ++ (leftQ.audit H).2)
    let bothPast := (past ++ (leftQ.audit H).2) ++ (rightQ.audit H).2
    have leftAtBoth : PriorProduces bothPast (leftQ.read H) :=
      prior_produces_append left.2
    have parent := sl_parent_sourced_produces k bothPast H r p
      (height+1) index (leftQ.read H) (rightQ.read H) leftAtBoth right.2
    have tail := sourced_bind_produces k (past ++ (leftQ.audit H).2) H rightQ
      (fun right => branch (height+1) index (leftQ.read H) right) right.1 parent
    have whole := sourced_bind_produces k past H leftQ
      (fun left => rightQ >>= fun right => branch (height+1) index left right)
      left.1 tail
    simpa [Oracle.tree,leaf,branch,leftQ,rightQ] using whole

theorem keygen_components_sourced (k : StatefulSecretKey)
    (H : Bytes → Digest) (slQ : Query Node) (sfQ : Node → Query Node)
    (finish : Node → Node → StatefulSecretKey)
    (slSource : QuerySourced k [] H slQ)
    (sfSource : QuerySourced k (slQ.audit H).2 H (sfQ (slQ.read H))) :
    QuerySourced k [] H
      (slQ >>= fun sl => sfQ sl >>= fun sf => pure (finish sl sf)) := by
  apply sourced_bind k [] H slQ _ slSource
  apply sourced_bind k ((slQ.audit H).2) H (sfQ (slQ.read H)) _ sfSource
  exact sourced_pure k _ H _

theorem generateKey_shape (r : Phase) (sk prf seed : Node)
    (layout : Layout) :
    Oracle.generateKey (query r) sk prf seed layout =
      (Oracle.tree
        (Oracle.slLeaf (query r) seed sk ⟨4,0⟩)
        (Oracle.slParent (query r) seed ⟨4,0⟩) Params.xmssHeight 0 >>= fun sl =>
        let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl,seed⟩⟩
        Oracle.fxValue (query r) base Fxmss.root layout.depth >>= fun sf =>
          pure {base with publicKey := ⟨seed,sl,sf⟩}) := rfl

end Shrincs.Security.ROM.FirstHidden
