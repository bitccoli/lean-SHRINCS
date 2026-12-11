import Proofs.XmssLayerBlock

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def signLayersAtHeight (height : Nat) (r : Phase)
    (k : StatefulSecretKey) (msg : Node) :
    List Stateless.Site → Query (List Node)
  | [] => pure []
  | s::ss => do
    let (sig,root) ← xmssLayerBlockAtHeight height r k s msg
    let tail ← signLayersAtHeight height r k root ss
    return sig ++ tail

theorem sign_layers_at_height_sourced (k : StatefulSecretKey)
    (H : Bytes → Digest) (r : Phase) (height : Nat) :
    ∀ sites msg past,
      let program := signLayersAtHeight height r k msg sites
      QuerySourced k past H program ∧
        AllProduced (past ++ (program.audit H).2) (program.read H) := by
  intro sites
  induction sites with
  | nil =>
    intro msg past
    change QuerySourced k past H (pure [] : Query (List Node)) ∧
      AllProduced (past ++ []) []
    exact ⟨sourced_pure k past H [],by simp [AllProduced]⟩
  | cons site rest ih =>
    intro msg past
    let block := xmssLayerBlockAtHeight height r k site msg
    let sig := (block.read H).1
    let root := (block.read H).2
    let tail := signLayersAtHeight height r k root rest
    let program := signLayersAtHeight height r k msg (site::rest)
    have front := xmss_layer_block_sourced k past H r site msg height
    have back := ih root (past ++ (block.audit H).2)
    have sourced : QuerySourced k past H program := by
      change QuerySourced k past H
        (block >>= fun pair =>
          signLayersAtHeight height r k pair.2 rest >>= fun suffix =>
            pure (pair.1 ++ suffix))
      apply sourced_bind k past H block _ front.1
      apply sourced_bind k (past ++ (block.audit H).2) H tail _ back.1
      exact sourced_pure k _ H _
    have programRead : program.read H = sig ++ tail.read H := by
      change (block >>= fun pair =>
        signLayersAtHeight height r k pair.2 rest >>= fun suffix =>
          pure (pair.1 ++ suffix)).read H = _
      rw [Shared.read_bind,Shared.read_bind]
      rfl
    have programTrace : (program.audit H).2 =
        (block.audit H).2 ++ (tail.audit H).2 := by
      change ((block >>= fun pair =>
        signLayersAtHeight height r k pair.2 rest >>= fun suffix =>
          pure (pair.1 ++ suffix)).audit H).2 = _
      rw [Replay.audit_bind,Replay.audit_bind]
      change (block.audit H).2 ++ ((tail.audit H).2 ++ []) = _
      simp
    refine ⟨sourced,?_⟩
    intro value mem
    rw [programRead] at mem
    rcases List.mem_append.mp mem with first | second
    · have old := (all_produced_extend (extra := (tail.audit H).2) front.2.1)
        value first
      change PriorProduces (past ++ (program.audit H).2) value
      rw [programTrace]
      simpa [List.append_assoc] using old
    · have old := back.2 value second
      change PriorProduces (past ++ (program.audit H).2) value
      rw [programTrace]
      simpa [List.append_assoc] using old

theorem signLayersAtHeight_pinned (r : Phase) (k : StatefulSecretKey) :
    ∀ sites msg,
      signLayersAtHeight Params.xmssHeight r k msg sites =
        Oracle.signLayers (query r) k.publicKey.seed k.skSeed msg sites := by
  intro sites
  induction sites with
  | nil => intro msg; rfl
  | cons site rest ih =>
    intro msg
    simp only [signLayersAtHeight,Oracle.signLayers,xmssLayerBlockAtHeight,
      bind_assoc,ih,pure_bind]

theorem pinned_sign_layers_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (msg : Node) (sites : List Stateless.Site) :
    let program := Oracle.signLayers (query r) k.publicKey.seed k.skSeed msg sites
    QuerySourced k past H program ∧
      AllProduced (past ++ (program.audit H).2) (program.read H) := by
  have same : signLayersAtHeight symbolicHeight r k msg sites =
      Oracle.signLayers (query r) k.publicKey.seed k.skSeed msg sites := by
    rw [symbolicHeight_eq]
    exact signLayersAtHeight_pinned r k sites msg
  rw [← same]
  exact sign_layers_at_height_sourced k H r symbolicHeight sites msg past

end Shrincs.Security.ROM.FirstHidden
