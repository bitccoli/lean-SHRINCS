import Proofs.ForsSignerSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096

theorem sourced_cons_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest)
    (head : Query Node) (tail : Query (List Node))
    (headSource : QuerySourced k past H head ∧
      PriorProduces (past ++ (head.audit H).2) (head.read H))
    (tailSource : QuerySourced k (past ++ (head.audit H).2) H tail ∧
      AllProduced ((past ++ (head.audit H).2) ++ (tail.audit H).2)
        (tail.read H)) :
    let program := head >>= fun value => tail >>= fun rest => pure (value :: rest)
    QuerySourced k past H program ∧
      AllProduced (past ++ (program.audit H).2) (program.read H) := by
  let program := head >>= fun value => tail >>= fun rest => pure (value :: rest)
  have sourced : QuerySourced k past H program := by
    apply sourced_bind k past H head _ headSource.1
    apply sourced_bind k (past ++ (head.audit H).2) H tail _ tailSource.1
    exact sourced_pure k _ H _
  refine ⟨sourced,?_⟩
  intro value mem
  have read : program.read H = head.read H :: tail.read H := by
    change (head >>= fun value => tail >>= fun rest => pure (value :: rest)).read H = _
    rw [Shared.read_bind,Shared.read_bind]
    rfl
  have trace : (program.audit H).2 = (head.audit H).2 ++ (tail.audit H).2 := by
    change ((head >>= fun value => tail >>= fun rest => pure (value :: rest)).audit H).2 = _
    rw [Replay.audit_bind,Replay.audit_bind]
    change (head.audit H).2 ++ ((tail.audit H).2 ++ []) = _
    simp
  rw [read] at mem
  rcases List.mem_cons.mp mem with first | later
  · subst value
    have old := prior_produces_append (extra := (tail.audit H).2) headSource.2
    change PriorProduces (past ++ (program.audit H).2) (head.read H)
    rw [trace]
    simpa [List.append_assoc] using old
  · have old := tailSource.2 value later
    change PriorProduces (past ++ (program.audit H).2) value
    rw [trace]
    simpa [List.append_assoc] using old

theorem fors_path_sourced_produces (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) :
    ∀ count level index past,
      let secret := fun j => Oracle.tweak (query r) k.publicKey.seed s.position
        (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
      let leaf := fun j => secret j >>= fun v =>
        Oracle.forsHash (query r) k.publicKey.seed s 0 j v.val
      let parent := Oracle.forsParent (query r) k.publicKey.seed s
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
    let secret := fun (j : Nat) => Oracle.tweak (query r) k.publicKey.seed s.position
      (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
    let leaf := fun j => secret j >>= fun v =>
      Oracle.forsHash (query r) k.publicKey.seed s 0 j v.val
    let parent := Oracle.forsParent (query r) k.publicKey.seed s
    let sibling := if index%2 = 0 then index+1 else index-1
    let tree := Oracle.tree leaf parent level sibling
    let rest := Oracle.path leaf parent (level+1) (index/2) count
    have front := fors_tree_sourced_produces k H r s level sibling past
    have back := ih (level+1) (index/2) (past ++ (tree.audit H).2)
    have whole := sourced_cons_produces k past H tree rest front back
    simpa [Oracle.path,secret,leaf,parent,sibling,tree,rest] using whole

theorem fors_open_at_height_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (index height : Nat) :
    let program := forsOpenAtHeight height r k s index
    QuerySourced k past H program ∧
      AllProduced (past ++ (program.audit H).2) (program.read H) := by
  let secret := fun (j : Nat) => Oracle.tweak (query r) k.publicKey.seed s.position
    (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
  let leaf := fun j => secret j >>= fun v =>
    Oracle.forsHash (query r) k.publicKey.seed s 0 j v.val
  let parent := Oracle.forsParent (query r) k.publicKey.seed s
  let path := Oracle.path leaf parent 0 index height
  have front := fors_secret_sourced_produces k past H r s index
  have back := fors_path_sourced_produces k H r s height 0 index
    (past ++ ((secret index).audit H).2)
  have whole := sourced_cons_produces k past H (secret index) path front back
  simpa [forsOpenAtHeight,secret,leaf,parent,path] using whole

theorem fors_open_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (index : Nat) :
    let program := Oracle.forsOpen (query r) k.publicKey.seed k.skSeed s index
    QuerySourced k past H program ∧
      AllProduced (past ++ (program.audit H).2) (program.read H) := by
  have same : forsOpenAtHeight symbolicForsHeight r k s index =
      Oracle.forsOpen (query r) k.publicKey.seed k.skSeed s index := by
    rw [symbolicForsHeight_eq,forsOpenAtHeight_pinned]
  rw [← same]
  exact fors_open_at_height_produces k past H r s index symbolicForsHeight

theorem sourced_mapM_lists_produces (k : StatefulSecretKey)
    (H : Bytes → Digest) (items : List α) (f : α → Query (List Node))
    (each : ∀ item past, QuerySourced k past H (f item) ∧
      AllProduced (past ++ ((f item).audit H).2) ((f item).read H)) :
    ∀ past, QuerySourced k past H (items.mapM f) ∧
      AllProduced (past ++ ((items.mapM f).audit H).2)
        ((items.mapM f).read H).flatten := by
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
    have sourced := sourced_mapM k H (item::rest) f
      (fun x before => (each x before).1) past
    refine ⟨sourced,?_⟩
    intro value mem
    have read : ((item::rest).mapM f).read H = p.read H :: q.read H := by
      simp only [List.mapM_cons,Shared.read_bind]
      rfl
    rw [read] at mem
    simp only [List.flatten_cons] at mem
    rcases List.mem_append.mp mem with first | later
    · have produced := front.2 value first
      have extended := prior_produces_append (extra := (q.audit H).2) produced
      simpa [List.mapM_cons,Replay.audit_bind,audit_map_trace,
        List.append_assoc,p,q] using extended
    · have produced := tail.2 value later
      simpa [List.mapM_cons,Replay.audit_bind,audit_map_trace,
        List.append_assoc,p,q] using produced

theorem fors_open_batch_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (sel : Stateless.Selection) :
    let program := sel.indices.mapM (Oracle.forsOpen (query r)
      k.publicKey.seed k.skSeed sel.bottom)
    QuerySourced k past H program ∧
      AllProduced (past ++ (program.audit H).2) (program.read H).flatten := by
  apply sourced_mapM_lists_produces k H sel.indices
  intro index before
  exact fors_open_produces k before H r sel.bottom index

theorem all_produced_extend {past extra : Trace} {values : List Node}
    (h : AllProduced past values) : AllProduced (past ++ extra) values := by
  intro value mem
  exact prior_produces_append (h value mem)

theorem all_produced_take {past : Trace} {values : List Node}
    (h : AllProduced past values) (count : Nat) :
    AllProduced past (values.take count) := by
  intro value mem
  exact h value (List.mem_of_mem_take mem)

theorem all_produced_drop {past : Trace} {values : List Node}
    (h : AllProduced past values) (count : Nat) :
    AllProduced past (values.drop count) := by
  intro value mem
  exact h value (List.mem_of_mem_drop mem)

theorem fors_climb_sourced_produces (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) :
    ∀ auth height index value past,
      PriorProduces past value → AllProduced past auth →
      let program := Oracle.climb
        (Oracle.forsParent (query r) k.publicKey.seed s)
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
    let parent := Oracle.forsParent (query r) k.publicKey.seed s
    by_cases parity : index%2 = 0
    · let branch := parent (height+1) (index/2) value head
      have front := fors_parent_sourced_produces k past H r s
        (height+1) (index/2) value head source headSource
      have rest := ih (height+1) (index/2) (branch.read H)
        (past ++ (branch.audit H).2) front.2
        (all_produced_extend tailSource)
      have whole := sourced_bind_produces k past H branch
        (fun next => Oracle.climb parent (height+1) (index/2) next tail)
        front.1 rest
      simpa [Oracle.climb,parity,parent,branch] using whole
    · let branch := parent (height+1) (index/2) head value
      have front := fors_parent_sourced_produces k past H r s
        (height+1) (index/2) head value headSource source
      have rest := ih (height+1) (index/2) (branch.read H)
        (past ++ (branch.audit H).2) front.2
        (all_produced_extend tailSource)
      have whole := sourced_bind_produces k past H branch
        (fun next => Oracle.climb parent (height+1) (index/2) next tail)
        front.1 rest
      simpa [Oracle.climb,parity,parent,branch] using whole

theorem fors_forest_sourced_produces (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) :
    ∀ indices (sig : List Node) past, AllProduced past sig →
      let program := Oracle.forest (query r) k.publicKey.seed s indices sig
      QuerySourced k past H program ∧
        AllProduced (past ++ (program.audit H).2) (program.read H) := by
  intro indices
  induction indices with
  | nil =>
    intro sig past _
    change QuerySourced k past H (pure [] : Query (List Node)) ∧
      AllProduced (past ++ []) []
    exact ⟨sourced_pure k past H [],by simp [AllProduced]⟩
  | cons index rest ih =>
    intro sig past all
    cases sig with
    | nil =>
      change QuerySourced k past H (pure [] : Query (List Node)) ∧
        AllProduced (past ++ []) []
      exact ⟨sourced_pure k past H [],by simp [AllProduced]⟩
    | cons value auth =>
      have valueSource := all value List.mem_cons_self
      have authSource : AllProduced past auth := by
        intro x mem
        exact all x (List.mem_cons_of_mem _ mem)
      let leaf := Oracle.forsHash (query r) k.publicKey.seed s 0 index value.val
      let parent := Oracle.forsParent (query r) k.publicKey.seed s
      let climb := fun v => Oracle.climb parent 0 index v
        (auth.take Params.forsHeight)
      let root := leaf >>= climb
      let tail := Oracle.forest (query r) k.publicKey.seed s rest
        (auth.drop Params.forsHeight)
      have first := fors_hash_from_node_sourced_produces k past H r s
        0 index value valueSource
      have second := fors_climb_sourced_produces k H r s
        (auth.take Params.forsHeight) 0 index (leaf.read H)
        (past ++ (leaf.audit H).2) first.2
        (all_produced_take (all_produced_extend authSource) Params.forsHeight)
      have rootSource := sourced_bind_produces k past H leaf climb first.1 second
      have back := ih (auth.drop Params.forsHeight)
        (past ++ (root.audit H).2)
        (all_produced_extend (all_produced_drop authSource Params.forsHeight))
      have whole := sourced_cons_produces k past H root tail rootSource back
      simpa [Oracle.forest,leaf,parent,climb,root,tail,bind_assoc] using whole

theorem recover_forest_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (sel : Stateless.Selection) (sig : List Node)
    (sigSource : AllProduced past sig)
    (nonempty : (Oracle.forest (query r) k.publicKey.seed sel.bottom
      sel.indices sig).read H ≠ []) :
    QuerySourced k past H
      (Oracle.recoverForest (query r) k.publicKey.seed sel sig) := by
  let forestQ := Oracle.forest (query r) k.publicKey.seed sel.bottom
    sel.indices sig
  let roots := forestQ.read H
  let before := past ++ (forestQ.audit H).2
  have forestSource := fors_forest_sourced_produces k H r sel.bottom
    sel.indices sig past sigSource
  obtain ⟨rootExpr,well,eval,reply⟩ :=
    produced_nodes_origin k before roots forestSource.2
  let address := statelessAddressBytes sel.bottom.position
    (.forsRoots sel.bottom.keypair.toUInt32)
  let input := paddedSeed k.publicKey.seed ++ address ++
    roots.flatMap Subtype.val
  let expr : OriginExpr :=
    .append (.append paddedPublicOrigin (.literal address)) rootExpr
  have final : QuerySourced k before H
      (Oracle.tweak (query r) k.publicKey.seed sel.bottom.position
        (.forsRoots sel.bottom.keypair.toUInt32) (roots.flatMap Subtype.val)) := by
    apply sourced_map k before H (query r input) truncate16
    apply sourced_query_of_origin k before H r input expr
    · exact ⟨⟨by simp [paddedPublicOrigin,OriginExpr.WellFormed],trivial⟩,well⟩
    · simp [expr,paddedPublicOrigin,OriginExpr.eval,paddedSeed,eval,input]
    · right
      simpa [expr,paddedPublicOrigin,OriginExpr.replySources] using reply nonempty
  change QuerySourced k past H
    (forestQ >>= fun roots => Oracle.tweak (query r) k.publicKey.seed
      sel.bottom.position (.forsRoots sel.bottom.keypair.toUInt32)
      (roots.flatMap Subtype.val))
  exact sourced_bind k past H forestQ _ forestSource.1 final

end Shrincs.Security.ROM.FirstHidden
