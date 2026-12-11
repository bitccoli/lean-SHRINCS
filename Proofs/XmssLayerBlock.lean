import Proofs.XmssSignerSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096

def xmssLayerBlockAtHeight (height : Nat) (r : Phase)
    (k : StatefulSecretKey) (s : Stateless.Site) (msg : Node) :
    Query (List Node × Node) := do
  let vs ← Oracle.chains
    (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s)
    (Oracle.slStep (query r) k.publicKey.seed s) 0 (Stateless.twDigits msg)
  let auth ← Oracle.path
    (Oracle.slLeaf (query r) k.publicKey.seed k.skSeed s.position)
    (Oracle.slParent (query r) k.publicKey.seed s.position)
    0 s.keypair height
  let sig := vs ++ auth
  let root ← Oracle.xmss (query r) k.publicKey.seed s msg sig
  return (sig,root)

theorem xmss_layer_block_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (s : Stateless.Site) (msg : Node) (height : Nat) :
    let program := xmssLayerBlockAtHeight height r k s msg
    QuerySourced k past H program ∧
      AllProduced (past ++ (program.audit H).2) (program.read H).1 ∧
      PriorProduces (past ++ (program.audit H).2) (program.read H).2 := by
  let chainsQ := Oracle.chains
    (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s)
    (Oracle.slStep (query r) k.publicKey.seed s) 0 (Stateless.twDigits msg)
  let vs := chainsQ.read H
  have chainsSource := sl_chains_sourced_produces k H r s
    (Stateless.twDigits msg) 0 past
  let pathQ := Oracle.path
    (Oracle.slLeaf (query r) k.publicKey.seed k.skSeed s.position)
    (Oracle.slParent (query r) k.publicKey.seed s.position)
    0 s.keypair height
  let auth := pathQ.read H
  have pathSource := sl_path_sourced_produces k H r s.position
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
  let endpointsQ := WotsC.endpoints
    (Oracle.slStep (query r) k.publicKey.seed s) 0
    (Stateless.twDigits msg) ((vs ++ auth).take 35)
  have tipsNonempty := endpoints_read_nonempty H
    (Oracle.slStep (query r) k.publicKey.seed s) 0
    (Stateless.twDigits msg) ((vs ++ auth).take 35)
    digitsNonempty sigTakeNonempty
  let xmssQ := Oracle.xmss (query r) k.publicKey.seed s msg (vs ++ auth)
  have xmssSource := xmss_sourced_produces k afterPath H r s msg
    (vs ++ auth) sigAll tipsNonempty
  let program := xmssLayerBlockAtHeight height r k s msg
  have sourced : QuerySourced k past H program := by
    change QuerySourced k past H
      (chainsQ >>= fun vs => pathQ >>= fun auth =>
        Oracle.xmss (query r) k.publicKey.seed s msg (vs ++ auth) >>= fun root =>
        pure (vs ++ auth,root))
    apply sourced_bind k past H chainsQ _ chainsSource.1
    apply sourced_bind k (past ++ (chainsQ.audit H).2) H pathQ _ pathSource.1
    apply sourced_bind k afterPath H xmssQ _ xmssSource.1
    exact sourced_pure k _ H _
  have blockRead : program.read H = (vs ++ auth,xmssQ.read H) := by
    change (chainsQ >>= fun vs => pathQ >>= fun auth =>
      Oracle.xmss (query r) k.publicKey.seed s msg (vs ++ auth) >>= fun root =>
      pure (vs ++ auth,root)).read H = _
    rw [Shared.read_bind,Shared.read_bind,Shared.read_bind]
    rfl
  have blockTrace : (program.audit H).2 =
      ((chainsQ.audit H).2 ++ (pathQ.audit H).2) ++ (xmssQ.audit H).2 := by
    change ((chainsQ >>= fun vs => pathQ >>= fun auth =>
      Oracle.xmss (query r) k.publicKey.seed s msg (vs ++ auth) >>= fun root =>
      pure (vs ++ auth,root)).audit H).2 = _
    rw [Replay.audit_bind,Replay.audit_bind,Replay.audit_bind]
    change (chainsQ.audit H).2 ++ ((pathQ.audit H).2 ++
      ((xmssQ.audit H).2 ++ [])) = _
    simp [List.append_assoc]
  refine ⟨sourced,?_,?_⟩
  · rw [blockRead,blockTrace]
    simpa [afterPath,List.append_assoc] using
      (all_produced_extend (extra := (xmssQ.audit H).2) sigAll)
  · rw [blockRead,blockTrace]
    simpa [afterPath,List.append_assoc] using xmssSource.2

end Shrincs.Security.ROM.FirstHidden
