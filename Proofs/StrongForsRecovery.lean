import Proofs.StrongForsTree
import Proofs.ForsOutputSource
import Proofs.ForsNonempty

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem active_fors_open_batch_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (sel : Stateless.Selection) :
    let program := sel.indices.mapM (Oracle.forsOpen (query r)
      k.publicKey.seed k.skSeed sel.bottom)
    ActiveQuerySourced k past H program ∧
      AllProduced (past ++ (program.audit H).2) (program.read H).flatten :=
  ⟨active_fors_open_batch k past H r sel,
    (fors_open_batch_produces k past H r sel).2⟩

theorem active_fors_climb (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) :
    ∀ auth height index value past,
      PriorProduces past value → AllProduced past auth →
      let program := Oracle.climb
        (Oracle.forsParent (query r) k.publicKey.seed s)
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
    let parent := Oracle.forsParent (query r) k.publicKey.seed s
    by_cases parity : index%2 = 0
    · let branch := parent (height+1) (index/2) value head
      have front := active_fors_parent k past H r s
        (height+1) (index/2) value head source headSource
      have rest := ih (height+1) (index/2) (branch.read H)
        (past ++ (branch.audit H).2) front.2
        (all_produced_extend tailSource)
      have whole := active_bind_produces k past H branch
        (fun next => Oracle.climb parent (height+1) (index/2) next tail)
        front.1 rest
      simpa [Oracle.climb,parity,parent,branch] using whole
    · let branch := parent (height+1) (index/2) head value
      have front := active_fors_parent k past H r s
        (height+1) (index/2) head value headSource source
      have rest := ih (height+1) (index/2) (branch.read H)
        (past ++ (branch.audit H).2) front.2
        (all_produced_extend tailSource)
      have whole := active_bind_produces k past H branch
        (fun next => Oracle.climb parent (height+1) (index/2) next tail)
        front.1 rest
      simpa [Oracle.climb,parity,parent,branch] using whole

theorem active_fors_forest (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) :
    ∀ indices (sig : List Node) past, AllProduced past sig →
      let program := Oracle.forest (query r) k.publicKey.seed s indices sig
      ActiveQuerySourced k past H program ∧
        AllProduced (past ++ (program.audit H).2) (program.read H) := by
  intro indices
  induction indices with
  | nil =>
    intro sig past _
    change ActiveQuerySourced k past H (pure [] : Query (List Node)) ∧
      AllProduced (past ++ []) []
    exact ⟨active_pure k past H [],by simp [AllProduced]⟩
  | cons index rest ih =>
    intro sig past all
    cases sig with
    | nil =>
      change ActiveQuerySourced k past H (pure [] : Query (List Node)) ∧
        AllProduced (past ++ []) []
      exact ⟨active_pure k past H [],by simp [AllProduced]⟩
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
      have first := active_fors_hash_from_node k past H r s
        0 index value valueSource
      have second := active_fors_climb k H r s
        (auth.take Params.forsHeight) 0 index (leaf.read H)
        (past ++ (leaf.audit H).2) first.2
        (all_produced_take (all_produced_extend authSource) Params.forsHeight)
      have rootSource := active_bind_produces k past H leaf climb first.1 second
      have back := ih (auth.drop Params.forsHeight)
        (past ++ (root.audit H).2)
        (all_produced_extend (all_produced_drop authSource Params.forsHeight))
      have source : ActiveQuerySourced k past H
          (Oracle.forest (query r) k.publicKey.seed s (index::rest) (value::auth)) := by
        change ActiveQuerySourced k past H
          (root >>= fun v => tail >>= fun vs => pure (v::vs))
        apply active_bind k past H root _ rootSource.1
        apply active_bind k (past ++ (root.audit H).2) H tail _ back.1
        exact active_pure k _ H _
      exact ⟨source,(fors_forest_sourced_produces k H r s
        (index::rest) (value::auth) past all).2⟩

theorem active_recover_forest (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (sel : Stateless.Selection) (sig : List Node)
    (sigSource : AllProduced past sig)
    (nonempty : (Oracle.forest (query r) k.publicKey.seed sel.bottom
      sel.indices sig).read H ≠ []) :
    ActiveQuerySourced k past H
      (Oracle.recoverForest (query r) k.publicKey.seed sel sig) := by
  let forestQ := Oracle.forest (query r) k.publicKey.seed sel.bottom
    sel.indices sig
  let roots := forestQ.read H
  let before := past ++ (forestQ.audit H).2
  have forestSource := active_fors_forest k H r sel.bottom
    sel.indices sig past sigSource
  obtain ⟨rootExpr,well,eval,active⟩ :=
    produced_nodes_active_origin k before roots forestSource.2
  let address := statelessAddressBytes sel.bottom.position
    (.forsRoots sel.bottom.keypair.toUInt32)
  let input := paddedSeed k.publicKey.seed ++ address ++
    roots.flatMap Subtype.val
  let expr : OriginExpr :=
    .append (.append paddedPublicOrigin (.literal address)) rootExpr
  have final : ActiveQuerySourced k before H
      (Oracle.tweak (query r) k.publicKey.seed sel.bottom.position
        (.forsRoots sel.bottom.keypair.toUInt32) (roots.flatMap Subtype.val)) := by
    apply active_map k before H (query r input) truncate16
    apply active_query_of_origin k before H r input expr
    · exact ⟨⟨by simp [paddedPublicOrigin,OriginExpr.WellFormed],trivial⟩,well⟩
    · simp [expr,paddedPublicOrigin,OriginExpr.eval,paddedSeed,eval,input]
    · exact OriginExpr.active_append_right k before _ _ (active nonempty)
  change ActiveQuerySourced k past H
    (forestQ >>= fun roots => Oracle.tweak (query r) k.publicKey.seed
      sel.bottom.position (.forsRoots sel.bottom.keypair.toUInt32)
      (roots.flatMap Subtype.val))
  exact active_bind k past H forestQ _ forestSource.1 final

theorem active_recover_from_batch (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (sel : Stateless.Selection) (nonempty : sel.indices ≠ []) :
    let batch := sel.indices.mapM (Oracle.forsOpen (query r)
      k.publicKey.seed k.skSeed sel.bottom)
    ActiveQuerySourced k past H
      (batch >>= fun openings =>
        Oracle.recoverForest (query r) k.publicKey.seed sel openings.flatten) := by
  let batch := sel.indices.mapM (Oracle.forsOpen (query r)
    k.publicKey.seed k.skSeed sel.bottom)
  let sig := (batch.read H).flatten
  have front := active_fors_open_batch_produces k past H r sel
  have sigNonempty := fors_batch_flatten_nonempty H r k sel.bottom
    sel.indices nonempty
  have rootsNonempty := forest_read_nonempty H r k sel.bottom
    sel.indices sig nonempty sigNonempty
  have back := active_recover_forest k (past ++ (batch.audit H).2)
    H r sel sig front.2 rootsNonempty
  exact active_bind k past H batch _ front.1 back

end Shrincs.Security.ROM.FirstHidden
