import Proofs.StrongSourceTrace

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem active_trace_append (k : StatefulSecretKey)
    (past first second : Trace)
    (front : ActiveTraceSourced k past first)
    (back : ActiveTraceSourced k (past ++ first) second) :
    ActiveTraceSourced k past (first ++ second) := by
  induction first generalizing past with
  | nil => simpa using back
  | cons entry rest ih =>
    obtain ⟨source,remaining⟩ := front
    refine ⟨source,ih (past ++ [entry]) remaining ?_⟩
    simpa [List.append_assoc] using back

theorem active_bind (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (p : Query α) (f : α → Query β)
    (front : ActiveQuerySourced k past H p)
    (back : ActiveQuerySourced k (past ++ (p.audit H).2) H (f (p.read H))) :
    ActiveQuerySourced k past H (p >>= f) := by
  simpa only [ActiveQuerySourced,Replay.audit_bind] using
    active_trace_append k past (p.audit H).2
      ((f (p.read H)).audit H).2 front back

theorem active_bind_produces (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (p : Query α) (f : α → Query Node)
    (front : ActiveQuerySourced k past H p)
    (back : ActiveQuerySourced k (past ++ (p.audit H).2) H (f (p.read H)) ∧
      PriorProduces ((past ++ (p.audit H).2) ++ ((f (p.read H)).audit H).2)
        ((f (p.read H)).read H)) :
    ActiveQuerySourced k past H (p >>= f) ∧
      PriorProduces (past ++ ((p >>= f).audit H).2) ((p >>= f).read H) := by
  constructor
  · exact active_bind k past H p f front back.1
  · simpa only [Replay.audit_bind,Shared.read_bind,List.append_assoc] using back.2

theorem active_pure (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (v : α) :
    ActiveQuerySourced k past H (pure v : Query α) := trivial

theorem active_map (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (p : Query α) (f : α → β)
    (source : ActiveQuerySourced k past H p) :
    ActiveQuerySourced k past H (f <$> p) := by
  simpa only [ActiveQuerySourced,audit_map_trace] using source

theorem active_mapM (k : StatefulSecretKey) (H : Bytes → Digest)
    (items : List α) (f : α → Query β)
    (each : ∀ item past, ActiveQuerySourced k past H (f item)) :
    ∀ past, ActiveQuerySourced k past H (items.mapM f) := by
  induction items with
  | nil => intro past; exact active_pure k past H []
  | cons item rest ih =>
    intro past
    simp only [List.mapM_cons]
    apply active_bind k past H (f item) _ (each item past)
    apply active_bind k (past ++ ((f item).audit H).2) H (rest.mapM f) _
    · exact ih _
    · exact active_pure k _ H _

theorem active_mapM_produces (k : StatefulSecretKey) (H : Bytes → Digest)
    (items : List α) (f : α → Query Node)
    (each : ∀ item past, ActiveQuerySourced k past H (f item) ∧
      PriorProduces (past ++ ((f item).audit H).2) ((f item).read H)) :
    ∀ past, ActiveQuerySourced k past H (items.mapM f) ∧
      AllProduced (past ++ ((items.mapM f).audit H).2) ((items.mapM f).read H) := by
  induction items with
  | nil =>
    intro past
    refine ⟨active_pure k past H [],?_⟩
    change AllProduced (past ++ []) []
    simp [AllProduced]
  | cons item rest ih =>
    intro past
    let p := f item
    let q := rest.mapM f
    have front := each item past
    have tail := ih (past ++ (p.audit H).2)
    have sourced : ActiveQuerySourced k past H ((item::rest).mapM f) :=
      active_mapM k H (item::rest) f (fun x t => (each x t).1) past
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

theorem active_sf_parent_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase) (p : Position)
    (left right : Node) (leftSource : PriorProduces past left)
    (rightSource : PriorProduces past right) :
    let program := parentHash (query r) k.publicKey.seed p left right
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  obtain ⟨li,hl,lv⟩ := leftSource
  obtain ⟨ri,hr,rv⟩ := rightSource
  refine ⟨active_sf_parent k past H r p left right li ri hl hr lv rv,?_⟩
  let input := paddedSeed k.publicKey.seed ++ addressBytes p .tree ++
    (left.val ++ right.val)
  let entry : Entry := ⟨r,input,H input⟩
  change PriorProduces (past ++ [entry]) (truncate16 entry.output)
  exact latest_produces past entry

theorem active_sl_parent_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (p : Position) (height index : Nat)
    (left right : Node) (leftSource : PriorProduces past left)
    (rightSource : PriorProduces past right) :
    let program := Oracle.slParent (query r) k.publicKey.seed p height index left right
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  obtain ⟨li,hl,lv⟩ := leftSource
  obtain ⟨ri,hr,rv⟩ := rightSource
  refine ⟨active_sl_parent k past H r p height index left right li ri hl hr lv rv,?_⟩
  let input := paddedSeed k.publicKey.seed ++
    statelessAddressBytes p (.xmss height.toUInt32 index.toUInt32) ++
    (left.val ++ right.val)
  let entry : Entry := ⟨r,input,H input⟩
  change PriorProduces (past ++ [entry]) (truncate16 entry.output)
  exact latest_produces past entry

theorem active_sf_step_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (p : Position) (chain start : Nat) (value : Node)
    (source : PriorProduces past value) :
    let program := Oracle.sfStep (query r) k.publicKey.seed p chain start value
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  obtain ⟨i,hi,same⟩ := source
  refine ⟨active_sf_step k past H r p chain start value i hi same,?_⟩
  let input := paddedSeed k.publicKey.seed ++
    addressBytes p (.chain chain.toUInt32 start.toUInt32) ++ value.val
  let entry : Entry := ⟨r,input,H input⟩
  change PriorProduces (past ++ [entry]) (truncate16 entry.output)
  exact latest_produces past entry

theorem active_sl_step_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (chain start : Nat) (value : Node)
    (source : PriorProduces past value) :
    let program := Oracle.slStep (query r) k.publicKey.seed s chain start value
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  obtain ⟨i,hi,same⟩ := source
  refine ⟨active_sl_step k past H r s chain start value i hi same,?_⟩
  let input := paddedSeed k.publicKey.seed ++
    statelessAddressBytes s.position
      (.chain s.keypair.toUInt32 chain.toUInt32 start.toUInt32) ++ value.val
  let entry : Entry := ⟨r,input,H input⟩
  change PriorProduces (past ++ [entry]) (truncate16 entry.output)
  exact latest_produces past entry

theorem active_walk (k : StatefulSecretKey) (H : Bytes → Digest)
    (step : Nat → Node → Query Node)
    (one : ∀ start value past, PriorProduces past value →
      ActiveQuerySourced k past H (step start value) ∧
      PriorProduces (past ++ ((step start value).audit H).2)
        ((step start value).read H)) (n : Nat) :
    ∀ start value past, PriorProduces past value →
      let program := WotsC.walk step start value n
      ActiveQuerySourced k past H program ∧
        PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  induction n with
  | zero =>
    intro start value past produced
    change ActiveQuerySourced k past H (pure value : Query Node) ∧
      PriorProduces (past ++ []) value
    exact ⟨active_pure k past H value,by simpa using produced⟩
  | succ n ih =>
    intro start value past produced
    let first := step start value
    have front := one start value past produced
    have tail := ih (start+1) (first.read H)
      (past ++ (first.audit H).2) front.2
    change ActiveQuerySourced k past H
      (first >>= fun next => WotsC.walk step (start+1) next n) ∧
      PriorProduces (past ++ ((first >>= fun next =>
        WotsC.walk step (start+1) next n).audit H).2)
        ((first >>= fun next => WotsC.walk step (start+1) next n).read H)
    constructor
    · exact active_bind k past H first _ front.1 tail.1
    · simpa only [Replay.audit_bind,Shared.read_bind,List.append_assoc] using tail.2

theorem active_sf_walk (k : StatefulSecretKey) (H : Bytes → Digest)
    (r : Phase) (p : Position) (chain start n : Nat)
    (value : Node) (past : Trace) (produced : PriorProduces past value) :
    let program := WotsC.walk
      (Oracle.sfStep (query r) k.publicKey.seed p chain) start value n
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  exact active_walk k H
    (Oracle.sfStep (query r) k.publicKey.seed p chain)
    (fun j v before source =>
      active_sf_step_produces k before H r p chain j v source)
    n start value past produced

theorem active_sl_walk (k : StatefulSecretKey) (H : Bytes → Digest)
    (r : Phase) (s : Stateless.Site) (chain start n : Nat)
    (value : Node) (past : Trace) (produced : PriorProduces past value) :
    let program := WotsC.walk
      (Oracle.slStep (query r) k.publicKey.seed s chain) start value n
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  exact active_walk k H
    (Oracle.slStep (query r) k.publicKey.seed s chain)
    (fun j v before source =>
      active_sl_step_produces k before H r s chain j v source)
    n start value past produced

theorem active_sf_full_chain (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (chain : Nat) :
    let program := Oracle.sfSecret (query r) k p chain >>= fun value =>
      WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p chain) 0 value 15
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let secret := Oracle.sfSecret (query r) k p chain
  let input := paddedSeed k.publicKey.seed ++
    addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 chain.toUInt32) ++
      k.skSeed.val
  let row : Entry := ⟨r,input,H input⟩
  have front : ActiveQuerySourced k past H secret :=
    active_sf_secret k past H r p chain
  have produced : PriorProduces (past ++ (secret.audit H).2) (secret.read H) := by
    change PriorProduces (past ++ [row]) (truncate16 row.output)
    exact latest_produces past row
  have tail := active_sf_walk k H r p chain 0 15 (secret.read H)
    (past ++ (secret.audit H).2) produced
  constructor
  · exact active_bind k past H secret _ front tail.1
  · simpa only [Replay.audit_bind,Shared.read_bind,List.append_assoc] using tail.2

theorem active_sl_full_chain (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) (chain : Nat) :
    let program := Oracle.slSecret (query r) k.publicKey.seed k.skSeed s chain >>= fun value =>
      WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s chain) 0 value 15
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let secret := Oracle.slSecret (query r) k.publicKey.seed k.skSeed s chain
  let input := paddedSeed k.publicKey.seed ++
    statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 chain.toUInt32) ++
      k.skSeed.val
  let row : Entry := ⟨r,input,H input⟩
  have front : ActiveQuerySourced k past H secret :=
    active_sl_secret k past H r s chain
  have produced : PriorProduces (past ++ (secret.audit H).2) (secret.read H) := by
    change PriorProduces (past ++ [row]) (truncate16 row.output)
    exact latest_produces past row
  have tail := active_sl_walk k H r s chain 0 15 (secret.read H)
    (past ++ (secret.audit H).2) produced
  constructor
  · exact active_bind k past H secret _ front tail.1
  · simpa only [Replay.audit_bind,Shared.read_bind,List.append_assoc] using tail.2

/-- Build the entire concatenated node operand from earlier replies. A
    nonempty list has an active reply byte at its first position. -/
theorem produced_nodes_active_origin (k : StatefulSecretKey)
    (past : Trace) (nodes : List Node) (all : AllProduced past nodes) :
    ∃ expr : OriginExpr,
      expr.WellFormed past past.length ∧
      expr.eval k past = nodes.flatMap Subtype.val ∧
      (nodes ≠ [] → expr.HasActiveSource k past) := by
  induction nodes with
  | nil =>
    exact ⟨.literal [],trivial,rfl,by simp⟩
  | cons head tail ih =>
    obtain ⟨i,hi,source⟩ := all head List.mem_cons_self
    have tailAll : AllProduced past tail := by
      intro value mem
      exact all value (List.mem_cons_of_mem _ mem)
    obtain ⟨tailExpr,wellTail,evalTail,_⟩ := ih tailAll
    refine ⟨.append (.take 16 (.reply i)) tailExpr,?_,?_,?_⟩
    · exact ⟨⟨hi,hi⟩,wellTail⟩
    · simp [OriginExpr.eval,List.getElem?_eq_getElem hi,
        truncate16,← source,evalTail]
    · intro _
      exact OriginExpr.active_append_left k past _ _
        (OriginExpr.active_take16_reply k past i hi)

theorem active_sf_tips_produced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) :
    let program := (List.range 32).mapM fun c => do
      return ← WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p c) 0
        (← Oracle.sfSecret (query r) k p c) 15
    ActiveQuerySourced k past H program ∧
      AllProduced (past ++ (program.audit H).2) (program.read H) := by
  apply active_mapM_produces k H (List.range 32)
  intro c before
  exact active_sf_full_chain k before H r p c

theorem active_sl_tips_produced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (i : Nat) :
    let program := (List.range 35).mapM fun c => do
      let s : Stateless.Site := ⟨p,i⟩
      return ← WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s c) 0
        (← Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c) 15
    ActiveQuerySourced k past H program ∧
      AllProduced (past ++ (program.audit H).2) (program.read H) := by
  apply active_mapM_produces k H (List.range 35)
  intro c before
  exact active_sl_full_chain k before H r ⟨p,i⟩ c

theorem active_sf_leaf_produces (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (loc : Location) :
    let program := Oracle.sfLeaf (query r) k loc
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let p := loc.position
  let tipsQ : Query (List Node) := (List.range 32).mapM fun c => do
    return ← WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p c) 0
      (← Oracle.sfSecret (query r) k p c) 15
  let tips := tipsQ.read H
  let before := past ++ (tipsQ.audit H).2
  have group : ActiveQuerySourced k past H tipsQ ∧ AllProduced before tips :=
    active_sf_tips_produced k past H r p
  obtain ⟨tipExpr,well,eval,active⟩ :=
    produced_nodes_active_origin k before tips group.2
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
  have final : ActiveQuerySourced k before H (truncate16 <$> query r input) := by
    apply active_map k before H (query r input) truncate16
    apply active_query_of_origin k before H r input expr
    · exact ⟨⟨by simp [paddedPublicOrigin,OriginExpr.WellFormed],trivial⟩,well⟩
    · simp [expr,paddedPublicOrigin,OriginExpr.eval,paddedSeed,eval,input]
    · exact OriginExpr.active_append_right k before _ _ (active nonempty)
  have source : ActiveQuerySourced k past H (Oracle.sfLeaf (query r) k loc) := by
    change ActiveQuerySourced k past H
      (tipsQ >>= fun tips =>
        truncate16 <$> query r (paddedSeed k.publicKey.seed ++
          addressBytes p .wotsPk ++ tips.flatMap Subtype.val))
    exact active_bind k past H tipsQ _ group.1 final
  refine ⟨source,?_⟩
  change PriorProduces (past ++ ((tipsQ >>= fun tips =>
    truncate16 <$> query r (paddedSeed k.publicKey.seed ++
      addressBytes p .wotsPk ++ tips.flatMap Subtype.val)).audit H).2)
    ((tipsQ >>= fun tips => truncate16 <$> query r
      (paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk ++
        tips.flatMap Subtype.val)).read H)
  exact final_hash_produces past H r tipsQ _

theorem active_sl_leaf_produces (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (p : Position) (leafIndex : Nat) :
    let program := Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p leafIndex
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let s : Stateless.Site := ⟨p,leafIndex⟩
  let tipsQ : Query (List Node) := (List.range 35).mapM fun c => do
    return ← WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s c) 0
      (← Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c) 15
  let tips := tipsQ.read H
  let before := past ++ (tipsQ.audit H).2
  have group : ActiveQuerySourced k past H tipsQ ∧ AllProduced before tips :=
    active_sl_tips_produced k past H r p leafIndex
  obtain ⟨tipExpr,well,eval,active⟩ :=
    produced_nodes_active_origin k before tips group.2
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
  have final : ActiveQuerySourced k before H (truncate16 <$> query r input) := by
    apply active_map k before H (query r input) truncate16
    apply active_query_of_origin k before H r input expr
    · exact ⟨⟨by simp [paddedPublicOrigin,OriginExpr.WellFormed],trivial⟩,well⟩
    · simp [expr,paddedPublicOrigin,OriginExpr.eval,paddedSeed,eval,input]
    · exact OriginExpr.active_append_right k before _ _ (active nonempty)
  have source : ActiveQuerySourced k past H
      (Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p leafIndex) := by
    change ActiveQuerySourced k past H
      (tipsQ >>= fun tips =>
        truncate16 <$> query r (paddedSeed k.publicKey.seed ++ address ++
          tips.flatMap Subtype.val))
    exact active_bind k past H tipsQ _ group.1 final
  refine ⟨source,?_⟩
  change PriorProduces (past ++ ((tipsQ >>= fun tips =>
    truncate16 <$> query r (paddedSeed k.publicKey.seed ++
      statelessAddressBytes p (.wotsPk leafIndex.toUInt32) ++
      tips.flatMap Subtype.val)).audit H).2)
    ((tipsQ >>= fun tips => truncate16 <$> query r
      (paddedSeed k.publicKey.seed ++ statelessAddressBytes p
        (.wotsPk leafIndex.toUInt32) ++ tips.flatMap Subtype.val)).read H)
  exact final_hash_produces past H r tipsQ _

theorem active_sf_tree_produces (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (height : Nat) :
    ∀ (p : Location) (past : Trace),
      let program := Oracle.fxValue (query r) k p height
      ActiveQuerySourced k past H program ∧
        PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  induction height with
  | zero =>
    intro p past
    exact active_sf_leaf_produces k past H r p
  | succ height ih =>
    intro p past
    by_cases terminal : k.layout.shape = .ux ∧ p.index = 1
    · simpa [Oracle.fxValue,terminal] using active_sf_leaf_produces k past H r p
    · let leftQ := Oracle.fxValue (query r) k (Fxmss.child p 0) height
      let rightQ := Oracle.fxValue (query r) k (Fxmss.child p 1) height
      have left := ih (Fxmss.child p 0) past
      have right := ih (Fxmss.child p 1) (past ++ (leftQ.audit H).2)
      let bothPast := (past ++ (leftQ.audit H).2) ++ (rightQ.audit H).2
      have leftAtBoth : PriorProduces bothPast (leftQ.read H) :=
        prior_produces_append left.2
      have parent := active_sf_parent_produces k bothPast H r p.position
        (leftQ.read H) (rightQ.read H) leftAtBoth right.2
      have tail := active_bind_produces k (past ++ (leftQ.audit H).2) H rightQ
        (fun right => parentHash (query r) k.publicKey.seed p.position (leftQ.read H) right)
        right.1 parent
      have whole := active_bind_produces k past H leftQ
        (fun left => rightQ >>= fun right =>
          parentHash (query r) k.publicKey.seed p.position left right)
        left.1 tail
      simpa [Oracle.fxValue,terminal,leftQ,rightQ] using whole

theorem active_sl_tree_produces (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (p : Position) (height : Nat) :
    ∀ (index : Nat) (past : Trace),
      let program := Oracle.tree
        (Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p)
        (Oracle.slParent (query r) k.publicKey.seed p) height index
      ActiveQuerySourced k past H program ∧
        PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  induction height with
  | zero =>
    intro index past
    exact active_sl_leaf_produces k past H r p index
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
    have parent := active_sl_parent_produces k bothPast H r p
      (height+1) index (leftQ.read H) (rightQ.read H) leftAtBoth right.2
    have tail := active_bind_produces k (past ++ (leftQ.audit H).2) H rightQ
      (fun right => branch (height+1) index (leftQ.read H) right) right.1 parent
    have whole := active_bind_produces k past H leftQ
      (fun left => rightQ >>= fun right => branch (height+1) index left right)
      left.1 tail
    simpa [Oracle.tree,leaf,branch,leftQ,rightQ] using whole

end Shrincs.Security.ROM.FirstHidden
