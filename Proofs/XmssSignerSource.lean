import Proofs.ForsNonempty

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096

theorem sl_chain_length_sourced (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site)
    (chain length : Nat) :
    let program := Oracle.slSecret (query r) k.publicKey.seed k.skSeed s chain >>= fun value =>
      WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s chain) 0 value length
    QuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let secret := Oracle.slSecret (query r) k.publicKey.seed k.skSeed s chain
  let input := paddedSeed k.publicKey.seed ++
    statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 chain.toUInt32) ++
      k.skSeed.val
  let row : Entry := ⟨r,input,H input⟩
  have secretTrace : (secret.audit H).2 = [row] := rfl
  have secretRead : secret.read H = truncate16 row.output := rfl
  have source := sl_secret_sourced k past H r s chain
  have produced : PriorProduces (past ++ (secret.audit H).2) (secret.read H) := by
    rw [secretTrace,secretRead]
    exact latest_produces past row
  have walk := sl_walk_sourced k H r s chain length 0
    (secret.read H) (past ++ (secret.audit H).2) produced
  exact sourced_bind_produces k past H secret _ source walk

theorem sl_chains_sourced_produces (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) :
    ∀ ds c past,
      let program := Oracle.chains
        (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s)
        (Oracle.slStep (query r) k.publicKey.seed s) c ds
      QuerySourced k past H program ∧
        AllProduced (past ++ (program.audit H).2) (program.read H) := by
  intro ds
  induction ds with
  | nil =>
    intro c past
    refine ⟨sourced_pure k past H [],?_⟩
    change AllProduced (past ++ []) []
    simp [AllProduced]
  | cons d ds ih =>
    intro c past
    let head := Oracle.slSecret (query r) k.publicKey.seed k.skSeed s c >>= fun value =>
      WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s c) 0 value d
    let rest := Oracle.chains
      (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s)
      (Oracle.slStep (query r) k.publicKey.seed s) (c+1) ds
    have front := sl_chain_length_sourced k past H r s c d
    have back := ih (c+1) (past ++ (head.audit H).2)
    have whole := sourced_cons_produces k past H head rest front back
    simpa [Oracle.chains,head,rest,bind_assoc] using whole

theorem sl_path_sourced_produces (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (p : Position) :
    ∀ count level index past,
      let leaf := Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p
      let parent := Oracle.slParent (query r) k.publicKey.seed p
      let program := Oracle.path leaf parent level index count
      QuerySourced k past H program ∧
        AllProduced (past ++ (program.audit H).2) (program.read H) := by
  intro count
  induction count with
  | zero =>
    intro level index past
    refine ⟨sourced_pure k past H [],?_⟩
    change AllProduced (past ++ []) []
    simp [AllProduced]
  | succ count ih =>
    intro level index past
    let leaf := Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p
    let parent := Oracle.slParent (query r) k.publicKey.seed p
    let sibling := if index%2 = 0 then index+1 else index-1
    let tree := Oracle.tree leaf parent level sibling
    let rest := Oracle.path leaf parent (level+1) (index/2) count
    have front := sl_tree_sourced_produces k H r p level sibling past
    have back := ih (level+1) (index/2) (past ++ (tree.audit H).2)
    have whole := sourced_cons_produces k past H tree rest front back
    simpa [Oracle.path,leaf,parent,sibling,tree,rest] using whole

theorem sl_climb_sourced_produces (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (p : Position) :
    ∀ auth height index value past,
      PriorProduces past value → AllProduced past auth →
      let program := Oracle.climb
        (Oracle.slParent (query r) k.publicKey.seed p)
        height index value auth
      QuerySourced k past H program ∧
        PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  intro auth
  induction auth with
  | nil =>
    intro height index value past source _
    change QuerySourced k past H (pure value : Query Node) ∧
      PriorProduces (past ++ []) value
    exact ⟨sourced_pure k past H value,by simpa using source⟩
  | cons head tail ih =>
    intro height index value past source all
    have headSource := all head List.mem_cons_self
    have tailSource : AllProduced past tail := by
      intro v mem
      exact all v (List.mem_cons_of_mem _ mem)
    let parent := Oracle.slParent (query r) k.publicKey.seed p
    by_cases parity : index%2 = 0
    · let branch := parent (height+1) (index/2) value head
      have front := sl_parent_sourced_produces k past H r p
        (height+1) (index/2) value head source headSource
      have rest := ih (height+1) (index/2) (branch.read H)
        (past ++ (branch.audit H).2) front.2
        (all_produced_extend tailSource)
      have whole := sourced_bind_produces k past H branch
        (fun next => Oracle.climb parent (height+1) (index/2) next tail)
        front.1 rest
      simpa [Oracle.climb,parity,parent,branch] using whole
    · let branch := parent (height+1) (index/2) head value
      have front := sl_parent_sourced_produces k past H r p
        (height+1) (index/2) head value headSource source
      have rest := ih (height+1) (index/2) (branch.read H)
        (past ++ (branch.audit H).2) front.2
        (all_produced_extend tailSource)
      have whole := sourced_bind_produces k past H branch
        (fun next => Oracle.climb parent (height+1) (index/2) next tail)
        front.1 rest
      simpa [Oracle.climb,parity,parent,branch] using whole

theorem sl_endpoints_sourced_produces (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) :
    ∀ digits values chain past, AllProduced past values →
      let program := WotsC.endpoints
        (Oracle.slStep (query r) k.publicKey.seed s) chain digits values
      QuerySourced k past H program ∧
        AllProduced (past ++ (program.audit H).2) (program.read H) := by
  intro digits
  induction digits with
  | nil =>
    intro values chain past _
    change QuerySourced k past H (pure [] : Query (List Node)) ∧
      AllProduced (past ++ []) []
    exact ⟨sourced_pure k past H [],by simp [AllProduced]⟩
  | cons digit digits ih =>
    intro values chain past all
    cases values with
    | nil =>
      change QuerySourced k past H (pure [] : Query (List Node)) ∧
        AllProduced (past ++ []) []
      exact ⟨sourced_pure k past H [],by simp [AllProduced]⟩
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
      have front := sl_walk_sourced k H r s chain
        (WotsC.remaining digit) digit value past valueSource
      have back := ih rest (chain+1) (past ++ (walk.audit H).2)
        (all_produced_extend restSource)
      have whole := sourced_cons_produces k past H walk tail front back
      simpa [WotsC.endpoints,walk,tail] using whole

theorem sl_wots_pk_from_nodes_sourced_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (tips : List Node)
    (all : AllProduced past tips) (nonempty : tips ≠ []) :
    let program := Oracle.tweak (query r) k.publicKey.seed s.position
      (.wotsPk s.keypair.toUInt32) (tips.flatMap Subtype.val)
    QuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  obtain ⟨tipExpr,well,eval,hasReply⟩ :=
    produced_nodes_origin k past tips all
  let address := statelessAddressBytes s.position (.wotsPk s.keypair.toUInt32)
  let input := paddedSeed k.publicKey.seed ++ address ++ tips.flatMap Subtype.val
  let row : Entry := ⟨r,input,H input⟩
  let expr : OriginExpr :=
    .append (.append paddedPublicOrigin (.literal address)) tipExpr
  have trace : ((Oracle.tweak (query r) k.publicKey.seed s.position
      (.wotsPk s.keypair.toUInt32) (tips.flatMap Subtype.val)).audit H).2 = [row] := rfl
  have result : (Oracle.tweak (query r) k.publicKey.seed s.position
      (.wotsPk s.keypair.toUInt32) (tips.flatMap Subtype.val)).read H =
      truncate16 row.output := rfl
  constructor
  · change TraceSourced k past ((Oracle.tweak (query r) k.publicKey.seed s.position
      (.wotsPk s.keypair.toUInt32) (tips.flatMap Subtype.val)).audit H).2
    rw [trace]
    refine ⟨Or.inr ⟨expr,?_,?_,Or.inr ?_⟩,trivial⟩
    · exact ⟨⟨by simp [paddedPublicOrigin,OriginExpr.WellFormed],trivial⟩,well⟩
    · change paddedSeed k.publicKey.seed ++ address ++
        tipExpr.eval k past = input
      rw [eval]
    · simpa [expr,paddedPublicOrigin,OriginExpr.replySources] using hasReply nonempty
  · rw [trace,result]
    exact latest_produces past row

theorem xmss_sourced_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (msg : Node) (sig : List Node)
    (sigSource : AllProduced past sig)
    (tipsNonempty : (WotsC.endpoints
      (Oracle.slStep (query r) k.publicKey.seed s) 0
      (Stateless.twDigits msg) (sig.take 35)).read H ≠ []) :
    let program := Oracle.xmss (query r) k.publicKey.seed s msg sig
    QuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let endpointsQ := WotsC.endpoints
    (Oracle.slStep (query r) k.publicKey.seed s) 0
    (Stateless.twDigits msg) (sig.take 35)
  let tips := endpointsQ.read H
  let before := past ++ (endpointsQ.audit H).2
  have endpointsSource := sl_endpoints_sourced_produces k H r s
    (Stateless.twDigits msg) (sig.take 35) 0 past
    (all_produced_take sigSource 35)
  let leafQ (nodes : List Node) := Oracle.tweak (query r)
    k.publicKey.seed s.position (.wotsPk s.keypair.toUInt32)
    (nodes.flatMap Subtype.val)
  have leafSource := sl_wots_pk_from_nodes_sourced_produces k before H r s
    tips endpointsSource.2 tipsNonempty
  let leafPast := before ++ ((leafQ tips).audit H).2
  let climbQ (v : Node) := Oracle.climb
    (Oracle.slParent (query r) k.publicKey.seed s.position)
    0 s.keypair v (sig.drop 35)
  have authSource : AllProduced leafPast (sig.drop 35) :=
    all_produced_extend (all_produced_extend (all_produced_drop sigSource 35))
  have climbSource := sl_climb_sourced_produces k H r s.position
    (sig.drop 35) 0 s.keypair ((leafQ tips).read H)
    leafPast leafSource.2 authSource
  have tail := sourced_bind_produces k before H (leafQ tips)
    climbQ leafSource.1 climbSource
  have whole := sourced_bind_produces k past H endpointsQ
    (fun nodes => leafQ nodes >>= climbQ) endpointsSource.1 tail
  simpa [Oracle.xmss,endpointsQ,leafQ,climbQ] using whole

theorem chain_read_length (H : Bytes → Digest)
    (secret : Nat → Query Node) (step : Nat → Nat → Node → Query Node)
    (digits : List Nat) (start : Nat) :
    ((Oracle.chains secret step start digits).read H).length = digits.length := by
  induction digits generalizing start with
  | nil => rfl
  | cons digit rest ih =>
    simp only [Oracle.chains,Shared.read_bind]
    change (_ :: (Oracle.chains secret step (start+1) rest).read H).length = _
    simp [ih]

theorem endpoints_read_nonempty (H : Bytes → Digest)
    (step : Nat → Nat → Node → Query Node) (chain : Nat)
    (digits : List Nat) (values : List Node)
    (digitsNonempty : digits ≠ []) (valuesNonempty : values ≠ []) :
    (WotsC.endpoints step chain digits values).read H ≠ [] := by
  cases digits with
  | nil => contradiction
  | cons digit rest =>
    cases values with
    | nil => contradiction
    | cons value tail =>
      simp only [WotsC.endpoints,Shared.read_bind]
      intro impossible
      cases impossible

theorem all_produced_concat {past : Trace} {front back : List Node}
    (first : AllProduced past front) (second : AllProduced past back) :
    AllProduced past (front ++ back) := by
  intro value mem
  rcases List.mem_append.mp mem with h | h
  · exact first value h
  · exact second value h

end Shrincs.Security.ROM.FirstHidden
