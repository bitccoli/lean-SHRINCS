import Proofs.StrongStatelessPrefix
import Proofs.XmssSignerSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem active_sl_chain_length (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site)
    (chain length : Nat) :
    let program := Oracle.slSecret (query r) k.publicKey.seed k.skSeed s chain >>= fun value =>
      WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s chain) 0 value length
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let secret := Oracle.slSecret (query r) k.publicKey.seed k.skSeed s chain
  let input := paddedSeed k.publicKey.seed ++
    statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 chain.toUInt32) ++
      k.skSeed.val
  let row : Entry := ⟨r,input,H input⟩
  have source := active_sl_secret k past H r s chain
  have produced : PriorProduces (past ++ (secret.audit H).2) (secret.read H) := by
    change PriorProduces (past ++ [row]) (truncate16 row.output)
    exact latest_produces past row
  have walk := active_sl_walk k H r s chain 0 length
    (secret.read H) (past ++ (secret.audit H).2) produced
  exact active_bind_produces k past H secret _ source walk

theorem active_sl_chains (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) :
    ∀ ds c past,
      let program := Oracle.chains
        (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s)
        (Oracle.slStep (query r) k.publicKey.seed s) c ds
      ActiveQuerySourced k past H program ∧
        AllProduced (past ++ (program.audit H).2) (program.read H) := by
  intro ds
  induction ds with
  | nil =>
    intro c past
    change ActiveQuerySourced k past H (pure [] : Query (List Node)) ∧
      AllProduced (past ++ []) []
    exact ⟨active_pure k past H [],by simp [AllProduced]⟩
  | cons d ds ih =>
    intro c past
    let head := Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c >>= fun value =>
      WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s c) 0 value d
    let rest := Oracle.chains
      (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s)
      (Oracle.slStep (query r) k.publicKey.seed s) (c+1) ds
    have front := active_sl_chain_length k past H r s c d
    have back := ih (c+1) (past ++ (head.audit H).2)
    have source : ActiveQuerySourced k past H
        (Oracle.chains (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s)
          (Oracle.slStep (query r) k.publicKey.seed s) c (d::ds)) := by
      change ActiveQuerySourced k past H
        (head >>= fun value => rest >>= fun tail => pure (value :: tail))
      apply active_bind k past H head _ front.1
      apply active_bind k (past ++ (head.audit H).2) H rest _ back.1
      exact active_pure k _ H _
    exact ⟨source,(sl_chains_sourced_produces k H r s (d::ds) c past).2⟩

theorem active_sl_path (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (p : Position) :
    ∀ count level index past,
      let leaf := Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p
      let parent := Oracle.slParent (query r) k.publicKey.seed p
      let program := Oracle.path leaf parent level index count
      ActiveQuerySourced k past H program ∧
        AllProduced (past ++ (program.audit H).2) (program.read H) := by
  intro count
  induction count with
  | zero =>
    intro level index past
    change ActiveQuerySourced k past H (pure [] : Query (List Node)) ∧
      AllProduced (past ++ []) []
    exact ⟨active_pure k past H [],by simp [AllProduced]⟩
  | succ count ih =>
    intro level index past
    let leaf := Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p
    let parent := Oracle.slParent (query r) k.publicKey.seed p
    let sibling := if index%2 = 0 then index+1 else index-1
    let tree := Oracle.tree leaf parent level sibling
    let rest := Oracle.path leaf parent (level+1) (index/2) count
    have front := active_sl_tree_produces k H r p level sibling past
    have back := ih (level+1) (index/2) (past ++ (tree.audit H).2)
    have source : ActiveQuerySourced k past H
        (Oracle.path leaf parent level index (count+1)) := by
      change ActiveQuerySourced k past H
        (tree >>= fun value => rest >>= fun tail => pure (value :: tail))
      apply active_bind k past H tree _ front.1
      apply active_bind k (past ++ (tree.audit H).2) H rest _ back.1
      exact active_pure k _ H _
    exact ⟨source,(sl_path_sourced_produces k H r p
      (count+1) level index past).2⟩

theorem active_sl_climb (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (p : Position) :
    ∀ auth height index value past,
      PriorProduces past value → AllProduced past auth →
      let program := Oracle.climb
        (Oracle.slParent (query r) k.publicKey.seed p)
        height index value auth
      ActiveQuerySourced k past H program ∧
        PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  intro auth
  induction auth with
  | nil =>
    intro height index value past source _
    change ActiveQuerySourced k past H (pure value : Query Node) ∧
      PriorProduces (past ++ []) value
    exact ⟨active_pure k past H value,by simpa using source⟩
  | cons head tail ih =>
    intro height index value past source all
    have headSource := all head List.mem_cons_self
    have tailSource : AllProduced past tail := by
      intro v mem
      exact all v (List.mem_cons_of_mem _ mem)
    let parent := Oracle.slParent (query r) k.publicKey.seed p
    by_cases parity : index%2 = 0
    · let branch := parent (height+1) (index/2) value head
      have front := active_sl_parent_produces k past H r p
        (height+1) (index/2) value head source headSource
      have rest := ih (height+1) (index/2) (branch.read H)
        (past ++ (branch.audit H).2) front.2
        (all_produced_extend tailSource)
      have whole := active_bind_produces k past H branch
        (fun next => Oracle.climb parent (height+1) (index/2) next tail)
        front.1 rest
      simpa [Oracle.climb,parity,parent,branch] using whole
    · let branch := parent (height+1) (index/2) head value
      have front := active_sl_parent_produces k past H r p
        (height+1) (index/2) head value headSource source
      have rest := ih (height+1) (index/2) (branch.read H)
        (past ++ (branch.audit H).2) front.2
        (all_produced_extend tailSource)
      have whole := active_bind_produces k past H branch
        (fun next => Oracle.climb parent (height+1) (index/2) next tail)
        front.1 rest
      simpa [Oracle.climb,parity,parent,branch] using whole

theorem active_sl_endpoints (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) :
    ∀ digits values chain past, AllProduced past values →
      let program := WotsC.endpoints
        (Oracle.slStep (query r) k.publicKey.seed s) chain digits values
      ActiveQuerySourced k past H program ∧
        AllProduced (past ++ (program.audit H).2) (program.read H) := by
  intro digits
  induction digits with
  | nil =>
    intro values chain past _
    change ActiveQuerySourced k past H (pure [] : Query (List Node)) ∧
      AllProduced (past ++ []) []
    exact ⟨active_pure k past H [],by simp [AllProduced]⟩
  | cons digit digits ih =>
    intro values chain past all
    cases values with
    | nil =>
      change ActiveQuerySourced k past H (pure [] : Query (List Node)) ∧
        AllProduced (past ++ []) []
      exact ⟨active_pure k past H [],by simp [AllProduced]⟩
    | cons value rest =>
      have valueSource := all value List.mem_cons_self
      have restSource : AllProduced past rest := by
        intro x mem
        exact all x (List.mem_cons_of_mem _ mem)
      let walk := WotsC.walk
        (Oracle.slStep (query r) k.publicKey.seed s chain)
        digit value (WotsC.remaining digit)
      let tail := WotsC.endpoints
        (Oracle.slStep (query r) k.publicKey.seed s) (chain+1) digits rest
      have front := active_sl_walk k H r s chain digit
        (WotsC.remaining digit) value past valueSource
      have back := ih rest (chain+1) (past ++ (walk.audit H).2)
        (all_produced_extend restSource)
      have source : ActiveQuerySourced k past H
          (WotsC.endpoints (Oracle.slStep (query r) k.publicKey.seed s)
            chain (digit::digits) (value::rest)) := by
        change ActiveQuerySourced k past H
          (walk >>= fun v => tail >>= fun vs => pure (v::vs))
        apply active_bind k past H walk _ front.1
        apply active_bind k (past ++ (walk.audit H).2) H tail _ back.1
        exact active_pure k _ H _
      exact ⟨source,(sl_endpoints_sourced_produces k H r s
        (digit::digits) (value::rest) chain past all).2⟩

theorem active_sl_wots_pk_from_nodes (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (tips : List Node)
    (all : AllProduced past tips) (nonempty : tips ≠ []) :
    let program := Oracle.tweak (query r) k.publicKey.seed s.position
      (.wotsPk s.keypair.toUInt32) (tips.flatMap Subtype.val)
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  obtain ⟨tipExpr,well,eval,active⟩ :=
    produced_nodes_active_origin k past tips all
  let address := statelessAddressBytes s.position (.wotsPk s.keypair.toUInt32)
  let input := paddedSeed k.publicKey.seed ++ address ++ tips.flatMap Subtype.val
  let row : Entry := ⟨r,input,H input⟩
  let expr : OriginExpr :=
    .append (.append paddedPublicOrigin (.literal address)) tipExpr
  have source : ActiveQuerySourced k past H
      (Oracle.tweak (query r) k.publicKey.seed s.position
        (.wotsPk s.keypair.toUInt32) (tips.flatMap Subtype.val)) := by
    apply active_query_of_origin k past H r input expr
    · exact ⟨⟨by simp [paddedPublicOrigin,OriginExpr.WellFormed],trivial⟩,well⟩
    · change paddedSeed k.publicKey.seed ++ address ++
        tipExpr.eval k past = input
      rw [eval]
    · exact OriginExpr.active_append_right k past _ _ (active nonempty)
  refine ⟨source,?_⟩
  change PriorProduces (past ++ [row]) (truncate16 row.output)
  exact latest_produces past row

theorem active_xmss (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (msg : Node) (sig : List Node)
    (sigSource : AllProduced past sig)
    (tipsNonempty : (WotsC.endpoints
      (Oracle.slStep (query r) k.publicKey.seed s) 0
      (Stateless.twDigits msg) (sig.take 35)).read H ≠ []) :
    let program := Oracle.xmss (query r) k.publicKey.seed s msg sig
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let endpointsQ := WotsC.endpoints
    (Oracle.slStep (query r) k.publicKey.seed s) 0
    (Stateless.twDigits msg) (sig.take 35)
  let tips := endpointsQ.read H
  let before := past ++ (endpointsQ.audit H).2
  have endpointsSource := active_sl_endpoints k H r s
    (Stateless.twDigits msg) (sig.take 35) 0 past
    (all_produced_take sigSource 35)
  let leafQ (nodes : List Node) := Oracle.tweak (query r)
    k.publicKey.seed s.position (.wotsPk s.keypair.toUInt32)
    (nodes.flatMap Subtype.val)
  have leafSource := active_sl_wots_pk_from_nodes k before H r s
    tips endpointsSource.2 tipsNonempty
  let leafPast := before ++ ((leafQ tips).audit H).2
  let climbQ (v : Node) := Oracle.climb
    (Oracle.slParent (query r) k.publicKey.seed s.position)
    0 s.keypair v (sig.drop 35)
  have authSource : AllProduced leafPast (sig.drop 35) :=
    all_produced_extend (all_produced_extend (all_produced_drop sigSource 35))
  have climbSource := active_sl_climb k H r s.position
    (sig.drop 35) 0 s.keypair ((leafQ tips).read H)
    leafPast leafSource.2 authSource
  have tail := active_bind_produces k before H (leafQ tips)
    climbQ leafSource.1 climbSource
  have whole := active_bind_produces k past H endpointsQ
    (fun nodes => leafQ nodes >>= climbQ) endpointsSource.1 tail
  simpa [Oracle.xmss,endpointsQ,leafQ,climbQ] using whole

end Shrincs.Security.ROM.FirstHidden
