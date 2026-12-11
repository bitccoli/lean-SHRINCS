import Proofs.StrongStatefulSigner
import Proofs.ForsSignerSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem active_fors_secret (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (j : Nat) :
    let program := Oracle.tweak (query r) k.publicKey.seed s.position
      (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let input := paddedSeed k.publicKey.seed ++
    statelessAddressBytes s.position (.forsPrf s.keypair.toUInt32 j.toUInt32) ++
      k.skSeed.val
  let row : Entry := ⟨r,input,H input⟩
  let expr := forsSecretOrigin s j
  have source : ActiveQuerySourced k past H
      (Oracle.tweak (query r) k.publicKey.seed s.position
        (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val) := by
    apply active_query_of_origin k past H r input expr
    · simp [expr,forsSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed]
    · rfl
    · exact OriginExpr.active_append_right k past _ _
        (sk_seed_has_footprint k past)
  refine ⟨source,?_⟩
  change PriorProduces (past ++ [row]) (truncate16 row.output)
  exact latest_produces past row

theorem active_fors_hash_from_node (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (height index : Nat) (value : Node)
    (source : PriorProduces past value) :
    let program := Oracle.forsHash (query r) k.publicKey.seed s
      height index value.val
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  obtain ⟨i,hi,same⟩ := source
  let input := paddedSeed k.publicKey.seed ++
    statelessAddressBytes s.position
      (.forsTree s.keypair.toUInt32 height.toUInt32 index.toUInt32) ++ value.val
  let row : Entry := ⟨r,input,H input⟩
  let expr : OriginExpr :=
    .append (.append paddedPublicOrigin (.literal
      (statelessAddressBytes s.position
        (.forsTree s.keypair.toUInt32 height.toUInt32 index.toUInt32))))
      (.take 16 (.reply i))
  have traced : ActiveQuerySourced k past H
      (Oracle.forsHash (query r) k.publicKey.seed s height index value.val) := by
    apply active_query_of_origin k past H r input expr
    · simp [expr,paddedPublicOrigin,OriginExpr.WellFormed,hi]
    · simp only [expr,paddedPublicOrigin,OriginExpr.eval]
      rw [List.getElem?_eq_getElem hi]
      simp only [Option.map_some,Option.getD_some]
      have sameBytes : past[i].output.val.take 16 = value.val := by
        simpa [truncate16] using congrArg Subtype.val same
      rw [sameBytes]
      rfl
    · exact OriginExpr.active_append_right k past _ _
        (OriginExpr.active_take16_reply k past i hi)
  refine ⟨traced,?_⟩
  change PriorProduces (past ++ [row]) (truncate16 row.output)
  exact latest_produces past row

theorem active_fors_leaf (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (j : Nat) :
    let secret := Oracle.tweak (query r) k.publicKey.seed s.position
      (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
    let program := secret >>= fun v =>
      Oracle.forsHash (query r) k.publicKey.seed s 0 j v.val
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let secret := Oracle.tweak (query r) k.publicKey.seed s.position
    (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
  have front := active_fors_secret k past H r s j
  have back := active_fors_hash_from_node k
    (past ++ (secret.audit H).2) H r s 0 j (secret.read H) front.2
  exact active_bind_produces k past H secret _ front.1 back

theorem active_fors_parent (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (height index : Nat)
    (left right : Node) (leftSource : PriorProduces past left)
    (rightSource : PriorProduces past right) :
    let program := Oracle.forsParent (query r) k.publicKey.seed s
      height index left right
    ActiveQuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  obtain ⟨li,hl,lv⟩ := leftSource
  obtain ⟨ri,hr,rv⟩ := rightSource
  let address := statelessAddressBytes s.position
    (.forsTree s.keypair.toUInt32 height.toUInt32 index.toUInt32)
  let input := paddedSeed k.publicKey.seed ++ address ++ (left.val ++ right.val)
  let row : Entry := ⟨r,input,H input⟩
  let expr : OriginExpr :=
    .append (.append paddedPublicOrigin (.literal address))
      (.append (.take 16 (.reply li)) (.take 16 (.reply ri)))
  have traced : ActiveQuerySourced k past H
      (Oracle.forsParent (query r) k.publicKey.seed s height index left right) := by
    apply active_query_of_origin k past H r input expr
    · simp [expr,paddedPublicOrigin,OriginExpr.WellFormed,hl,hr]
    · simp only [expr,paddedPublicOrigin,OriginExpr.eval]
      rw [List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hr]
      simp only [Option.map_some,Option.getD_some]
      have leftBytes : past[li].output.val.take 16 = left.val := by
        simpa [truncate16] using congrArg Subtype.val lv
      have rightBytes : past[ri].output.val.take 16 = right.val := by
        simpa [truncate16] using congrArg Subtype.val rv
      rw [leftBytes,rightBytes]
      rfl
    · apply OriginExpr.active_append_right
      apply OriginExpr.active_append_left
      exact OriginExpr.active_take16_reply k past li hl
  refine ⟨traced,?_⟩
  change PriorProduces (past ++ [row]) (truncate16 row.output)
  exact latest_produces past row

theorem active_fors_tree (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) :
    ∀ height index past,
      let secret := fun j => Oracle.tweak (query r) k.publicKey.seed s.position
        (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
      let leaf := fun j => secret j >>= fun v =>
        Oracle.forsHash (query r) k.publicKey.seed s 0 j v.val
      let parent := Oracle.forsParent (query r) k.publicKey.seed s
      let program := Oracle.tree leaf parent height index
      ActiveQuerySourced k past H program ∧
        PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  intro height
  induction height with
  | zero =>
    intro index past
    exact active_fors_leaf k past H r s index
  | succ height ih =>
    intro index past
    let secret := fun (j : Nat) => Oracle.tweak (query r) k.publicKey.seed s.position
      (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
    let leaf := fun j => secret j >>= fun v =>
      Oracle.forsHash (query r) k.publicKey.seed s 0 j v.val
    let parent := Oracle.forsParent (query r) k.publicKey.seed s
    let leftQ := Oracle.tree leaf parent height (2*index)
    let rightQ := Oracle.tree leaf parent height (2*index+1)
    have left := ih (2*index) past
    have right := ih (2*index+1) (past ++ (leftQ.audit H).2)
    let bothPast := (past ++ (leftQ.audit H).2) ++ (rightQ.audit H).2
    have leftAtBoth : PriorProduces bothPast (leftQ.read H) :=
      prior_produces_append left.2
    have branch := active_fors_parent k bothPast H r s
      (height+1) index (leftQ.read H) (rightQ.read H) leftAtBoth right.2
    have tail := active_bind_produces k (past ++ (leftQ.audit H).2) H rightQ
      (fun right => parent (height+1) index (leftQ.read H) right) right.1 branch
    have whole := active_bind_produces k past H leftQ
      (fun left => rightQ >>= fun right => parent (height+1) index left right)
      left.1 tail
    simpa [Oracle.tree,secret,leaf,parent,leftQ,rightQ] using whole

theorem active_fors_path (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) :
    ∀ count level index past,
      let secret := fun j => Oracle.tweak (query r) k.publicKey.seed s.position
        (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
      let leaf := fun j => secret j >>= fun v =>
        Oracle.forsHash (query r) k.publicKey.seed s 0 j v.val
      let parent := Oracle.forsParent (query r) k.publicKey.seed s
      ActiveQuerySourced k past H (Oracle.path leaf parent level index count) := by
  intro count
  induction count with
  | zero => intro level index past; exact active_pure k past H []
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
    have front := (active_fors_tree k H r s level sibling past).1
    have back := ih (level+1) (index/2) (past ++ (tree.audit H).2)
    change ActiveQuerySourced k past H
      (tree >>= fun value => rest >>= fun tail => pure (value :: tail))
    apply active_bind k past H tree _ front
    apply active_bind k (past ++ (tree.audit H).2) H rest _ back
    exact active_pure k _ H _

theorem active_fors_open_at_height (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (index height : Nat) :
    ActiveQuerySourced k past H (forsOpenAtHeight height r k s index) := by
  let secret := fun (j : Nat) => Oracle.tweak (query r) k.publicKey.seed s.position
    (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
  let leaf := fun j => secret j >>= fun v =>
    Oracle.forsHash (query r) k.publicKey.seed s 0 j v.val
  let parent := Oracle.forsParent (query r) k.publicKey.seed s
  let path := Oracle.path leaf parent 0 index height
  have front := (active_fors_secret k past H r s index).1
  have back := active_fors_path k H r s height 0 index
    (past ++ ((secret index).audit H).2)
  change ActiveQuerySourced k past H
    (secret index >>= fun value => path >>= fun auth => pure (value :: auth))
  apply active_bind k past H (secret index) _ front
  apply active_bind k (past ++ ((secret index).audit H).2) H path _ back
  exact active_pure k _ H _

theorem active_fors_open (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (index : Nat) :
    ActiveQuerySourced k past H
      (Oracle.forsOpen (query r) k.publicKey.seed k.skSeed s index) := by
  have same : forsOpenAtHeight symbolicForsHeight r k s index =
      Oracle.forsOpen (query r) k.publicKey.seed k.skSeed s index := by
    rw [symbolicForsHeight_eq,forsOpenAtHeight_pinned]
  rw [← same]
  exact active_fors_open_at_height k past H r s index symbolicForsHeight

attribute [local irreducible] Oracle.forsOpen

theorem active_fors_open_batch (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (sel : Stateless.Selection) :
    ActiveQuerySourced k past H
      (sel.indices.mapM (Oracle.forsOpen (query r)
        k.publicKey.seed k.skSeed sel.bottom)) := by
  apply active_mapM k H sel.indices
  intro index before
  exact active_fors_open k before H r sel.bottom index

end Shrincs.Security.ROM.FirstHidden
