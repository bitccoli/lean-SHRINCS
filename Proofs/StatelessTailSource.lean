import Proofs.XmssLayersSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem stateless_tail_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (randomizer : Node) (sel : Stateless.Selection)
    (nonempty : sel.indices ≠ []) :
    QuerySourced k past H
      (sel.indices.mapM (Oracle.forsOpen (query r)
        k.publicKey.seed k.skSeed sel.bottom) >>= fun fs =>
        Oracle.recoverForest (query r) k.publicKey.seed sel fs.flatten >>= fun root =>
          Oracle.signLayers (query r) k.publicKey.seed k.skSeed root sel.sites >>= fun ht =>
            pure (255 :: (randomizer.val ++
              ((fs.flatten.flatMap Subtype.val) ++ ht.flatMap Subtype.val)))) := by
  let batch := sel.indices.mapM (Oracle.forsOpen (query r)
    k.publicKey.seed k.skSeed sel.bottom)
  let sig := (batch.read H).flatten
  have batchSource := fors_open_batch_produces k past H r sel
  have sigNonempty := fors_batch_flatten_nonempty H r k sel.bottom
    sel.indices nonempty
  let afterBatch := past ++ (batch.audit H).2
  let rootQ (nodes : List Node) := Oracle.recoverForest (query r)
    k.publicKey.seed sel nodes
  have rootsNonempty := forest_read_nonempty H r k sel.bottom
    sel.indices sig nonempty sigNonempty
  have rootSource := recover_forest_sourced k afterBatch H r sel sig
    batchSource.2 rootsNonempty
  let afterRoot := afterBatch ++ ((rootQ sig).audit H).2
  let layersQ (root : Node) := Oracle.signLayers (query r)
    k.publicKey.seed k.skSeed root sel.sites
  have layerSource := (pinned_sign_layers_sourced k afterRoot H r
    ((rootQ sig).read H) sel.sites).1
  apply sourced_bind k past H batch _ batchSource.1
  apply sourced_bind k afterBatch H (rootQ sig) _ rootSource
  apply sourced_bind k afterRoot H (layersQ ((rootQ sig).read H)) _ layerSource
  exact sourced_pure k _ H _

attribute [local irreducible] Oracle.selection Oracle.forsOpen
  Oracle.recoverForest Oracle.signLayers

theorem sl_sign_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (framed : Bytes) (rand : Option Node) :
    QuerySourced k past H (Oracle.slSign (query r) k framed rand) := by
  let hmacQ := Oracle.hmac (query r)
    (k.skPrf.val ++ List.replicate 48 0)
    ((rand.getD k.publicKey.seed).val ++ framed)
  have first := hmac_pad_produces k past H r 0
    ((rand.getD k.publicKey.seed).val ++ framed)
  let selectionQ (randomizer : Node) :=
    Oracle.selection (query r) k.publicKey randomizer framed
  have second := selection_sourced k (past ++ (hmacQ.audit H).2) H r
    (hmacQ.read H) first.2 framed
  have nonempty := selection_indices_nonempty H r k.publicKey
    (hmacQ.read H) framed
  have tail := stateless_tail_sourced k
    ((past ++ (hmacQ.audit H).2) ++
      ((selectionQ (hmacQ.read H)).audit H).2)
    H r (hmacQ.read H) ((selectionQ (hmacQ.read H)).read H) nonempty
  simp only [Oracle.slSign]
  apply sourced_bind k past H hmacQ _ first.1
  exact sourced_bind k (past ++ (hmacQ.audit H).2) H
    (selectionQ (hmacQ.read H)) _ second tail

theorem sampled_sl_sign_sourced {k : StatefulSecretKey} {past : Trace}
    {r : Phase} {framed : Bytes} {rand : Option Node}
    {start last : Table} {out : Bytes} {tr : Trace}
    (run : (Oracle.slSign (query r) k framed rand).sample start =
      some (out,tr,last)) : TraceSourced k past tr := by
  have sourced := sl_sign_sourced k past (world last).digest r framed rand
  change TraceSourced k past
    ((Oracle.slSign (query r) k framed rand).audit (world last).digest).2 at sourced
  rw [sampled_audit run] at sourced
  exact sourced

end Shrincs.Security.ROM.FirstHidden
