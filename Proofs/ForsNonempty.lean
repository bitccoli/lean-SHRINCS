import Proofs.ForsOutputSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared

private theorem read_map (H : Bytes → Digest) (p : Query α) (f : α → β) :
    (f <$> p).read H = f (p.read H) := by
  change (p >>= fun value => pure (f value)).read H = _
  rw [Shared.read_bind]
  rfl

theorem read_fors_open_at_height_cons (H : Bytes → Digest)
    (height : Nat) (r : Phase) (k : StatefulSecretKey)
    (s : Stateless.Site) (index : Nat) :
    ∃ value tail,
      (forsOpenAtHeight height r k s index).read H = value :: tail := by
  let secret := Oracle.tweak (query r) k.publicKey.seed s.position
    (.forsPrf s.keypair.toUInt32 index.toUInt32) k.skSeed.val
  let leaf := fun j : Nat => do
    Oracle.forsHash (query r) k.publicKey.seed s 0 j
      (← Oracle.tweak (query r) k.publicKey.seed s.position
        (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val).val
  let path := Oracle.path leaf
    (Oracle.forsParent (query r) k.publicKey.seed s) 0 index height
  refine ⟨secret.read H,path.read H,?_⟩
  simp only [forsOpenAtHeight,Shared.read_bind]
  rfl

theorem read_fors_open_cons (H : Bytes → Digest) (r : Phase)
    (k : StatefulSecretKey) (s : Stateless.Site) (index : Nat) :
    ∃ value tail,
      (Oracle.forsOpen (query r) k.publicKey.seed k.skSeed s index).read H =
        value :: tail := by
  have same := forsOpenAtHeight_pinned r k s index
  obtain ⟨value,tail,read⟩ :=
    read_fors_open_at_height_cons H symbolicForsHeight r k s index
  refine ⟨value,tail,?_⟩
  have pinned : forsOpenAtHeight symbolicForsHeight r k s index =
      Oracle.forsOpen (query r) k.publicKey.seed k.skSeed s index := by
    rw [symbolicForsHeight_eq,same]
  rw [← pinned]
  exact read

theorem read_mapM_cons (H : Bytes → Digest) (f : α → Query β)
    (item : α) (rest : List α) :
    ((item::rest).mapM f).read H = (f item).read H :: (rest.mapM f).read H := by
  simp only [List.mapM_cons,Shared.read_bind]
  rfl

theorem fors_batch_flatten_nonempty (H : Bytes → Digest)
    (r : Phase) (k : StatefulSecretKey) (s : Stateless.Site)
    (indices : List Nat) (nonempty : indices ≠ []) :
    ((indices.mapM (Oracle.forsOpen (query r)
      k.publicKey.seed k.skSeed s)).read H).flatten ≠ [] := by
  cases indices with
  | nil => contradiction
  | cons index rest =>
    obtain ⟨value,tail,openRead⟩ := read_fors_open_cons H r k s index
    rw [read_mapM_cons,openRead]
    simp

theorem forest_read_nonempty (H : Bytes → Digest) (r : Phase)
    (k : StatefulSecretKey) (s : Stateless.Site)
    (indices : List Nat) (sig : List Node)
    (indicesNonempty : indices ≠ []) (sigNonempty : sig ≠ []) :
    (Oracle.forest (query r) k.publicKey.seed s indices sig).read H ≠ [] := by
  cases indices with
  | nil => contradiction
  | cons index rest =>
    cases sig with
    | nil => contradiction
    | cons value auth =>
      simp only [Oracle.forest,Shared.read_bind]
      intro impossible
      cases impossible

theorem selection_indices_nonempty (H : Bytes → Digest) (r : Phase)
    (pk : StatefulPublicKey) (randomizer : Node) (framed : Bytes) :
    ((Oracle.selection (query r) pk randomizer framed).read H).indices ≠ [] := by
  have count : ((Oracle.selection (query r) pk randomizer framed).read H).indices.length = 10 := by
    simp only [Oracle.selection,Shared.read_bind,read_map,
      Stateless.selectDigest,List.length_mapIdx,Stateless.digits_length]
  intro empty
  simp [empty] at count

theorem recover_forest_from_batch_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (sel : Stateless.Selection) (nonempty : sel.indices ≠ []) :
    let batch := sel.indices.mapM (Oracle.forsOpen (query r)
      k.publicKey.seed k.skSeed sel.bottom)
    QuerySourced k past H
      (batch >>= fun openings =>
        Oracle.recoverForest (query r) k.publicKey.seed sel openings.flatten) := by
  let batch := sel.indices.mapM (Oracle.forsOpen (query r)
    k.publicKey.seed k.skSeed sel.bottom)
  let sig := (batch.read H).flatten
  have front := fors_open_batch_produces k past H r sel
  have sigNonempty := fors_batch_flatten_nonempty H r k sel.bottom
    sel.indices nonempty
  have rootsNonempty := forest_read_nonempty H r k sel.bottom
    sel.indices sig nonempty sigNonempty
  have back := recover_forest_sourced k (past ++ (batch.audit H).2)
    H r sel sig front.2 rootsNonempty
  exact sourced_bind k past H batch _ front.1 back

theorem selection_then_recovery_sourced (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (selectionQ : Query Stateless.Selection)
    (selectionSource : QuerySourced k past H selectionQ)
    (nonempty : (selectionQ.read H).indices ≠ []) :
    QuerySourced k past H
      (selectionQ >>= fun sel =>
        sel.indices.mapM (Oracle.forsOpen (query r)
          k.publicKey.seed k.skSeed sel.bottom) >>= fun openings =>
          Oracle.recoverForest (query r) k.publicKey.seed sel openings.flatten) := by
  have back := recover_forest_from_batch_sourced k
    (past ++ (selectionQ.audit H).2) H r (selectionQ.read H) nonempty
  exact sourced_bind k past H selectionQ _ selectionSource back

end Shrincs.Security.ROM.FirstHidden
