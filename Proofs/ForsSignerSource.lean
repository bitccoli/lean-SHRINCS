import Proofs.StatefulSignerSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def forsSecretOrigin (s : Stateless.Site) (j : Nat) : OriginExpr :=
  .append (.append paddedPublicOrigin (.literal
    (statelessAddressBytes s.position
      (.forsPrf s.keypair.toUInt32 j.toUInt32)))) .skSeed

theorem fors_secret_sourced_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (j : Nat) :
    let program := Oracle.tweak (query r) k.publicKey.seed s.position
      (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
    QuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let input := paddedSeed k.publicKey.seed ++
    statelessAddressBytes s.position (.forsPrf s.keypair.toUInt32 j.toUInt32) ++
      k.skSeed.val
  let row : Entry := ⟨r,input,H input⟩
  have trace : ((Oracle.tweak (query r) k.publicKey.seed s.position
      (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val).audit H).2 = [row] := rfl
  have value : (Oracle.tweak (query r) k.publicKey.seed s.position
      (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val).read H =
      truncate16 row.output := rfl
  constructor
  · change TraceSourced k past ((Oracle.tweak (query r) k.publicKey.seed s.position
      (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val).audit H).2
    rw [trace]
    refine ⟨Or.inr ⟨forsSecretOrigin s j,?_,?_,Or.inl rfl⟩,trivial⟩
    · simp [forsSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed]
    · rfl
  · rw [trace,value]
    exact latest_produces past row

theorem fors_hash_from_node_sourced_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (height index : Nat) (value : Node)
    (source : PriorProduces past value) :
    let program := Oracle.forsHash (query r) k.publicKey.seed s
      height index value.val
    QuerySourced k past H program ∧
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
  have trace : ((Oracle.forsHash (query r) k.publicKey.seed s
      height index value.val).audit H).2 = [row] := rfl
  have result : (Oracle.forsHash (query r) k.publicKey.seed s
      height index value.val).read H = truncate16 row.output := rfl
  constructor
  · change TraceSourced k past ((Oracle.forsHash (query r) k.publicKey.seed s
      height index value.val).audit H).2
    rw [trace]
    refine ⟨Or.inr ⟨expr,?_,?_,Or.inr ?_⟩,trivial⟩
    · simp [expr,paddedPublicOrigin,OriginExpr.WellFormed,hi]
    · simp only [expr,paddedPublicOrigin,OriginExpr.eval]
      rw [List.getElem?_eq_getElem hi]
      simp only [Option.map_some,Option.getD_some]
      have sameBytes : past[i].output.val.take 16 = value.val := by
        simpa [truncate16] using congrArg Subtype.val same
      rw [sameBytes]
      rfl
    · simp [expr,paddedPublicOrigin,OriginExpr.replySources]
  · rw [trace,result]
    exact latest_produces past row

theorem fors_leaf_sourced_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (j : Nat) :
    let secret := Oracle.tweak (query r) k.publicKey.seed s.position
      (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
    let program := secret >>= fun v =>
      Oracle.forsHash (query r) k.publicKey.seed s 0 j v.val
    QuerySourced k past H program ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  let secret := Oracle.tweak (query r) k.publicKey.seed s.position
    (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
  have front := fors_secret_sourced_produces k past H r s j
  have back := fors_hash_from_node_sourced_produces k
    (past ++ (secret.audit H).2) H r s 0 j (secret.read H) front.2
  exact sourced_bind_produces k past H secret _ front.1 back

theorem fors_parent_sourced_produces (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (height index : Nat)
    (left right : Node) (leftSource : PriorProduces past left)
    (rightSource : PriorProduces past right) :
    let program := Oracle.forsParent (query r) k.publicKey.seed s
      height index left right
    QuerySourced k past H program ∧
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
  have trace : ((Oracle.forsParent (query r) k.publicKey.seed s
      height index left right).audit H).2 = [row] := rfl
  have result : (Oracle.forsParent (query r) k.publicKey.seed s
      height index left right).read H = truncate16 row.output := rfl
  constructor
  · change TraceSourced k past ((Oracle.forsParent (query r) k.publicKey.seed s
      height index left right).audit H).2
    rw [trace]
    refine ⟨Or.inr ⟨expr,?_,?_,Or.inr ?_⟩,trivial⟩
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
    · simp [expr,paddedPublicOrigin,OriginExpr.replySources]
  · rw [trace,result]
    exact latest_produces past row

theorem fors_tree_sourced_produces (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) :
    ∀ height index past,
      let secret := fun j => Oracle.tweak (query r) k.publicKey.seed s.position
        (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
      let leaf := fun j => secret j >>= fun v =>
        Oracle.forsHash (query r) k.publicKey.seed s 0 j v.val
      let parent := Oracle.forsParent (query r) k.publicKey.seed s
      let program := Oracle.tree leaf parent height index
      QuerySourced k past H program ∧
        PriorProduces (past ++ (program.audit H).2) (program.read H) := by
  intro height
  induction height with
  | zero =>
    intro index past
    exact fors_leaf_sourced_produces k past H r s index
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
    have branch := fors_parent_sourced_produces k bothPast H r s
      (height+1) index (leftQ.read H) (rightQ.read H) leftAtBoth right.2
    have tail := sourced_bind_produces k (past ++ (leftQ.audit H).2) H rightQ
      (fun right => parent (height+1) index (leftQ.read H) right) right.1 branch
    have whole := sourced_bind_produces k past H leftQ
      (fun left => rightQ >>= fun right => parent (height+1) index left right)
      left.1 tail
    simpa [Oracle.tree,secret,leaf,parent,leftQ,rightQ] using whole

theorem fors_path_sourced (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (s : Stateless.Site) :
    ∀ count level index past,
      let secret := fun j => Oracle.tweak (query r) k.publicKey.seed s.position
        (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
      let leaf := fun j => secret j >>= fun v =>
        Oracle.forsHash (query r) k.publicKey.seed s 0 j v.val
      let parent := Oracle.forsParent (query r) k.publicKey.seed s
      QuerySourced k past H (Oracle.path leaf parent level index count) := by
  intro count
  induction count with
  | zero => intro level index past; exact sourced_pure k past H []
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
    have front := (fors_tree_sourced_produces k H r s level sibling past).1
    have back := ih (level+1) (index/2) (past ++ (tree.audit H).2)
    change QuerySourced k past H
      (tree >>= fun value => rest >>= fun tail => pure (value :: tail))
    apply sourced_bind k past H tree _ front
    apply sourced_bind k (past ++ (tree.audit H).2) H rest _ back
    exact sourced_pure k _ H _

def forsOpenAtHeight (height : Nat) (r : Phase) (k : StatefulSecretKey)
    (s : Stateless.Site) (index : Nat) : Query (List Node) := do
  let secret := fun j : Nat => Oracle.tweak (query r) k.publicKey.seed s.position
    (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
  let v ← secret index
  let auth ← Oracle.path
    (fun j => do Oracle.forsHash (query r) k.publicKey.seed s 0 j (← secret j).val)
    (Oracle.forsParent (query r) k.publicKey.seed s) 0 index height
  return v :: auth

theorem forsOpenAtHeight_pinned (r : Phase) (k : StatefulSecretKey)
    (s : Stateless.Site) (index : Nat) :
    forsOpenAtHeight Params.forsHeight r k s index =
      Oracle.forsOpen (query r) k.publicKey.seed k.skSeed s index := rfl

theorem fors_open_at_height_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (index height : Nat) :
    QuerySourced k past H
      (forsOpenAtHeight height r k s index) := by
  let secret := fun (j : Nat) => Oracle.tweak (query r) k.publicKey.seed s.position
    (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val
  let leaf := fun j => secret j >>= fun v =>
    Oracle.forsHash (query r) k.publicKey.seed s 0 j v.val
  let parent := Oracle.forsParent (query r) k.publicKey.seed s
  let path := Oracle.path leaf parent 0 index height
  have front := (fors_secret_sourced_produces k past H r s index).1
  have back := fors_path_sourced k H r s height 0 index
    (past ++ ((secret index).audit H).2)
  change QuerySourced k past H
    (secret index >>= fun value => path >>= fun auth => pure (value :: auth))
  apply sourced_bind k past H (secret index) _ front
  apply sourced_bind k (past ++ ((secret index).audit H).2) H path _ back
  exact sourced_pure k _ H _

def symbolicForsHeight : Nat := Params.forsHeight
theorem symbolicForsHeight_eq : symbolicForsHeight = Params.forsHeight := rfl
attribute [irreducible] symbolicForsHeight

theorem fors_open_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (index : Nat) :
    QuerySourced k past H
      (Oracle.forsOpen (query r) k.publicKey.seed k.skSeed s index) := by
  have same : forsOpenAtHeight symbolicForsHeight r k s index =
      Oracle.forsOpen (query r) k.publicKey.seed k.skSeed s index := by
    rw [symbolicForsHeight_eq,forsOpenAtHeight_pinned]
  rw [← same]
  exact fors_open_at_height_sourced k past H r s index symbolicForsHeight

theorem fors_open_batch_at_height_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (sel : Stateless.Selection) (height : Nat) :
    QuerySourced k past H
      (sel.indices.mapM (forsOpenAtHeight height r k sel.bottom)) := by
  apply sourced_mapM k H sel.indices
  intro index before
  exact fors_open_at_height_sourced k before H r sel.bottom index height

theorem fors_open_batch_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (sel : Stateless.Selection) :
    QuerySourced k past H
      (sel.indices.mapM (Oracle.forsOpen (query r)
        k.publicKey.seed k.skSeed sel.bottom)) := by
  have same : sel.indices.mapM
      (forsOpenAtHeight symbolicForsHeight r k sel.bottom) =
      sel.indices.mapM (Oracle.forsOpen (query r)
        k.publicKey.seed k.skSeed sel.bottom) := by
    rw [symbolicForsHeight_eq]
    congr 1
  rw [← same]
  exact fors_open_batch_at_height_sourced k past H r sel symbolicForsHeight

theorem stateless_sign_through_fors_at_height_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (framed : Bytes) (rand : Option Node) (height : Nat) :
    QuerySourced k past H
      (Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 0)
        ((rand.getD k.publicKey.seed).val ++ framed) >>= fun randomizer =>
        Oracle.selection (query r) k.publicKey randomizer framed >>= fun sel =>
          sel.indices.mapM (forsOpenAtHeight height r k sel.bottom)) := by
  let hmacQ := Oracle.hmac (query r)
    (k.skPrf.val ++ List.replicate 48 0)
    ((rand.getD k.publicKey.seed).val ++ framed)
  have first := hmac_pad_sourced k past H r 0
    ((rand.getD k.publicKey.seed).val ++ framed)
  let selectionQ := Oracle.selection (query r) k.publicKey
    (hmacQ.read H) framed
  have second := selection_sourced k (past ++ (hmacQ.audit H).2)
    H r (hmacQ.read H)
    (hmac_pad_produces k past H r 0
      ((rand.getD k.publicKey.seed).val ++ framed)).2 framed
  have third := fors_open_batch_at_height_sourced k
    ((past ++ (hmacQ.audit H).2) ++ (selectionQ.audit H).2)
    H r (selectionQ.read H) height
  apply sourced_bind k past H hmacQ _ first
  exact sourced_bind k (past ++ (hmacQ.audit H).2) H selectionQ _ second third

theorem stateless_sign_through_fors_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (framed : Bytes) (rand : Option Node) :
    QuerySourced k past H
      (Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 0)
        ((rand.getD k.publicKey.seed).val ++ framed) >>= fun randomizer =>
        Oracle.selection (query r) k.publicKey randomizer framed >>= fun sel =>
          sel.indices.mapM (Oracle.forsOpen (query r)
            k.publicKey.seed k.skSeed sel.bottom)) := by
  have same :
      (Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 0)
        ((rand.getD k.publicKey.seed).val ++ framed) >>= fun randomizer =>
        Oracle.selection (query r) k.publicKey randomizer framed >>= fun sel =>
          sel.indices.mapM
            (forsOpenAtHeight symbolicForsHeight r k sel.bottom)) =
      (Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 0)
        ((rand.getD k.publicKey.seed).val ++ framed) >>= fun randomizer =>
        Oracle.selection (query r) k.publicKey randomizer framed >>= fun sel =>
          sel.indices.mapM (Oracle.forsOpen (query r)
            k.publicKey.seed k.skSeed sel.bottom)) := by
    rw [symbolicForsHeight_eq]
    congr 1
  rw [← same]
  exact stateless_sign_through_fors_at_height_sourced k past H r
    framed rand symbolicForsHeight


end Shrincs.Security.ROM.FirstHidden
