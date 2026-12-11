import Proofs.StrongXmssCore
import Proofs.XmssLayersSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem active_xmss_layer_block (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (msg : Node) (height : Nat) :
    let program := xmssLayerBlockAtHeight height r k s msg
    ActiveQuerySourced k past H program ∧
      AllProduced (past ++ (program.audit H).2) (program.read H).1 ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H).2 := by
  let chainsQ := Oracle.chains
    (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s)
    (Oracle.slStep (query r) k.publicKey.seed s) 0 (Stateless.twDigits msg)
  let vs := chainsQ.read H
  have chainsSource := active_sl_chains k H r s
    (Stateless.twDigits msg) 0 past
  let pathQ := Oracle.path
    (Oracle.slLeaf (query r) k.publicKey.seed k.skSeed s.position)
    (Oracle.slParent (query r) k.publicKey.seed s.position)
    0 s.keypair height
  let auth := pathQ.read H
  have pathSource := active_sl_path k H r s.position
    height 0 s.keypair (past ++ (chainsQ.audit H).2)
  let afterPath := (past ++ (chainsQ.audit H).2) ++ (pathQ.audit H).2
  have vsAll : AllProduced afterPath vs :=
    all_produced_extend chainsSource.2
  have sigAll : AllProduced afterPath (vs ++ auth) :=
    all_produced_concat vsAll pathSource.2
  have vsLength : vs.length = 35 := by
    simpa [vs] using chain_read_length H
      (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s)
      (Oracle.slStep (query r) k.publicKey.seed s)
      (Stateless.twDigits msg) 0
  have vsNonempty : vs ≠ [] := by
    intro empty
    simp [empty] at vsLength
  have digitsNonempty : Stateless.twDigits msg ≠ [] := by
    intro empty
    have size := Stateless.twDigits_length msg
    simp [empty] at size
  have sigTakeNonempty : (vs ++ auth).take 35 ≠ [] := by
    cases hvs : vs with
    | nil => exact (vsNonempty hvs).elim
    | cons v tail => simp
  have tipsNonempty := endpoints_read_nonempty H
    (Oracle.slStep (query r) k.publicKey.seed s) 0
    (Stateless.twDigits msg) ((vs ++ auth).take 35)
    digitsNonempty sigTakeNonempty
  let xmssQ := Oracle.xmss (query r) k.publicKey.seed s msg (vs ++ auth)
  have xmssSource := active_xmss k afterPath H r s msg
    (vs ++ auth) sigAll tipsNonempty
  let program := xmssLayerBlockAtHeight height r k s msg
  have source : ActiveQuerySourced k past H program := by
    change ActiveQuerySourced k past H
      (chainsQ >>= fun vs => pathQ >>= fun auth =>
        Oracle.xmss (query r) k.publicKey.seed s msg (vs ++ auth) >>= fun root =>
        pure (vs ++ auth,root))
    apply active_bind k past H chainsQ _ chainsSource.1
    apply active_bind k (past ++ (chainsQ.audit H).2) H pathQ _ pathSource.1
    apply active_bind k afterPath H xmssQ _ xmssSource.1
    exact active_pure k _ H _
  exact ⟨source,(xmss_layer_block_sourced k past H r s msg height).2⟩

theorem active_sign_layers_at_height (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (height : Nat) :
    ∀ sites msg past,
      let program := signLayersAtHeight height r k msg sites
      ActiveQuerySourced k past H program ∧
        AllProduced (past ++ (program.audit H).2) (program.read H) := by
  intro sites
  induction sites with
  | nil =>
    intro msg past
    change ActiveQuerySourced k past H (pure [] : Query (List Node)) ∧
      AllProduced (past ++ []) []
    exact ⟨active_pure k past H [],by simp [AllProduced]⟩
  | cons site rest ih =>
    intro msg past
    let block := xmssLayerBlockAtHeight height r k site msg
    let root := (block.read H).2
    let tail := signLayersAtHeight height r k root rest
    have front := active_xmss_layer_block k past H r site msg height
    have back := ih root (past ++ (block.audit H).2)
    have source : ActiveQuerySourced k past H
        (signLayersAtHeight height r k msg (site::rest)) := by
      change ActiveQuerySourced k past H
        (block >>= fun pair =>
          signLayersAtHeight height r k pair.2 rest >>= fun suffix =>
            pure (pair.1 ++ suffix))
      apply active_bind k past H block _ front.1
      apply active_bind k (past ++ (block.audit H).2) H tail _ back.1
      exact active_pure k _ H _
    exact ⟨source,(sign_layers_at_height_sourced k H r height
      (site::rest) msg past).2⟩

theorem active_pinned_sign_layers (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (msg : Node) (sites : List Stateless.Site) :
    let program := Oracle.signLayers (query r) k.publicKey.seed k.skSeed msg sites
    ActiveQuerySourced k past H program ∧
      AllProduced (past ++ (program.audit H).2) (program.read H) := by
  have same : signLayersAtHeight symbolicHeight r k msg sites =
      Oracle.signLayers (query r) k.publicKey.seed k.skSeed msg sites := by
    rw [symbolicHeight_eq]
    exact signLayersAtHeight_pinned r k sites msg
  rw [← same]
  exact active_sign_layers_at_height k H r symbolicHeight sites msg past

end Shrincs.Security.ROM.FirstHidden
