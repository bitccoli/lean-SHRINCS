import Proofs.StrongXmssLayers
import Proofs.StatelessTailSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem active_stateless_tail (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (randomizer : Node) (sel : Stateless.Selection)
    (nonempty : sel.indices ≠ []) :
    ActiveQuerySourced k past H
      (sel.indices.mapM (Oracle.forsOpen (query r)
        k.publicKey.seed k.skSeed sel.bottom) >>= fun fs =>
        Oracle.recoverForest (query r) k.publicKey.seed sel fs.flatten >>= fun root =>
          Oracle.signLayers (query r) k.publicKey.seed k.skSeed root sel.sites >>= fun ht =>
            pure (255 :: (randomizer.val ++
              ((fs.flatten.flatMap Subtype.val) ++ ht.flatMap Subtype.val)))) := by
  let batch := sel.indices.mapM (Oracle.forsOpen (query r)
    k.publicKey.seed k.skSeed sel.bottom)
  let sig := (batch.read H).flatten
  have batchSource := active_fors_open_batch_produces k past H r sel
  have sigNonempty := fors_batch_flatten_nonempty H r k sel.bottom
    sel.indices nonempty
  let afterBatch := past ++ (batch.audit H).2
  let rootQ (nodes : List Node) := Oracle.recoverForest (query r)
    k.publicKey.seed sel nodes
  have rootsNonempty := forest_read_nonempty H r k sel.bottom
    sel.indices sig nonempty sigNonempty
  have rootSource := active_recover_forest k afterBatch H r sel sig
    batchSource.2 rootsNonempty
  let afterRoot := afterBatch ++ ((rootQ sig).audit H).2
  let layersQ (root : Node) := Oracle.signLayers (query r)
    k.publicKey.seed k.skSeed root sel.sites
  have layerSource := (active_pinned_sign_layers k afterRoot H r
    ((rootQ sig).read H) sel.sites).1
  apply active_bind k past H batch _ batchSource.1
  apply active_bind k afterBatch H (rootQ sig) _ rootSource
  apply active_bind k afterRoot H (layersQ ((rootQ sig).read H)) _ layerSource
  exact active_pure k _ H _

attribute [local irreducible] Oracle.selection Oracle.forsOpen
  Oracle.recoverForest Oracle.signLayers

theorem active_sl_sign (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (framed : Bytes) (rand : Option Node) :
    ActiveQuerySourced k past H (Oracle.slSign (query r) k framed rand) := by
  let hmacQ := Oracle.hmac (query r)
    (k.skPrf.val ++ List.replicate 48 0)
    ((rand.getD k.publicKey.seed).val ++ framed)
  have first := active_hmac_pad k past H r 0
    ((rand.getD k.publicKey.seed).val ++ framed)
  let selectionQ (randomizer : Node) :=
    Oracle.selection (query r) k.publicKey randomizer framed
  have second := active_selection k (past ++ (hmacQ.audit H).2) H r
    (hmacQ.read H) first.2 framed
  have nonempty := selection_indices_nonempty H r k.publicKey
    (hmacQ.read H) framed
  have tail := active_stateless_tail k
    ((past ++ (hmacQ.audit H).2) ++
      ((selectionQ (hmacQ.read H)).audit H).2)
    H r (hmacQ.read H) ((selectionQ (hmacQ.read H)).read H) nonempty
  simp only [Oracle.slSign]
  apply active_bind k past H hmacQ _ first.1
  exact active_bind k (past ++ (hmacQ.audit H).2) H
    (selectionQ (hmacQ.read H)) _ second tail

theorem sampled_active_sl_sign {k : StatefulSecretKey} {past : Trace}
    {r : Phase} {framed : Bytes} {rand : Option Node}
    {start last : Table} {out : Bytes} {tr : Trace}
    (run : (Oracle.slSign (query r) k framed rand).sample start =
      some (out,tr,last)) : ActiveTraceSourced k past tr := by
  have sourced := active_sl_sign k past (world last).digest r framed rand
  change ActiveTraceSourced k past
    ((Oracle.slSign (query r) k framed rand).audit (world last).digest).2 at sourced
  rw [sampled_audit run] at sourced
  exact sourced

end Shrincs.Security.ROM.FirstHidden
