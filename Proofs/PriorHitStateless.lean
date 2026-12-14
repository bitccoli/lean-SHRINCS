import Proofs.PriorDrawFiber
import Proofs.CanonicalStatelessWord
import Proofs.PriorHitNotReleased

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Stateless

set_option maxHeartbeats 1000000

def canonicalForsRoots [HashSemantics] (seed sk : Node) (site : Site) : List Node :=
  (List.range 10).map fun j =>
    Merkle.value
      (fun i => forsLeafHash seed site i (forsSecret seed sk site i))
      (forsBranch seed site) Params.forsHeight j

/-- The only private input with a FORS-roots address has the canonical
    site-specific input nodes. -/
def ForsRootsSpec [HashSemantics] (k : StatefulSecretKey) (a : Bytes) : Prop :=
  ∀ (site : Site) (payload : Bytes), site.keypair < 2^32 →
    a = paddedSeed k.publicKey.seed ++
      statelessAddressBytes site.position (.forsRoots site.keypair.toUInt32) ++ payload →
    payload = (canonicalForsRoots k.publicKey.seed k.skSeed site).flatMap Subtype.val

theorem forsRootsSpec_of_padded_tag [HashSemantics]
    (k : StatefulSecretKey) {a addr payload : Bytes}
    (ha : a = paddedSeed k.publicKey.seed ++ addr ++ payload)
    (hlen : addr.length = 22) (htag : addr[9]? ≠ some 4) :
    ForsRootsSpec k a := by
  intro site pl _ heq
  exact False.elim (addr_tag_ne_of_padded hlen rfl
    (by simpa [statelessAddressBytes, packAddress_tag, StatelessRole.fields] using htag)
    (ha.symm.trans heq))

theorem forsRootsSpec_of_rSeed [HashSemantics]
    (k : StatefulSecretKey) (r : Node) (tail : Bytes)
    (hnz : k.publicKey.seed.val ≠ List.replicate 16 0) :
    ForsRootsSpec k (r.val ++ k.publicKey.seed.val ++ tail) := by
  intro site payload _ heq
  exact False.elim (ne_paddedSeed_of_rSeed hnz
    (by simpa only [List.append_assoc] using heq))

theorem forsRootsSpec_of_hmac [HashSemantics]
    (k : StatefulSecretKey) (prf : Node)
    (padByte xorByte : UInt8) (tail : Bytes)
    (hxor : padByte ^^^ xorByte ≠ 0) :
    ForsRootsSpec k
      (((prf.val ++ List.replicate 48 padByte).map (· ^^^ xorByte)) ++ tail) := by
  intro site payload _ heq
  exact False.elim (ne_hmacPad_of_paddedSeed hxor tail
    (statelessAddressBytes site.position (.forsRoots site.keypair.toUInt32) ++ payload)
    (by simpa only [List.append_assoc] using heq))

theorem forsHash_forsRootsSpec [HashSemantics]
    (k : StatefulSecretKey) (site : Site) (h i : Nat) (payload : Bytes) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.forsHash (query .signing) k.publicKey.seed site h i payload) := by
  unfold Oracle.forsHash Oracle.tweak
  exact ⟨fun _ => forsRootsSpec_of_padded_tag k rfl rfl
    (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩

/-- Every hash input produced while reconstructing the individual FORS trees
    has the `.forsTree` tag, so it cannot be a `.forsRoots` input. -/
private theorem forest_forsRootsSpec [HashSemantics]
    (k : StatefulSecretKey) (site : Site) :
    ∀ (indices : List Nat) (sig : List Node),
      AuditRowPred evalHash (fun _ => ForsRootsSpec k)
        (Oracle.forest (query .signing) k.publicKey.seed site indices sig)
  | [], _ => trivial
  | _ :: _, [] => trivial
  | i :: is, v :: vs => by
      simp only [Oracle.forest]
      apply auditRowPred_bind (forsHash_forsRootsSpec k site 0 i v.val)
      apply auditRowPred_bind
      · exact auditRowPred_climb_local
          (fun h j l r => forsHash_forsRootsSpec k site h j (l.val ++ r.val))
          (vs.take Params.forsHeight) 0 i _
      · apply auditRowPred_bind (forest_forsRootsSpec k site is (vs.drop Params.forsHeight))
        trivial

/-- Reading a FORS parent call uses the same node as the pure stateless spec. -/
private theorem read_fors_parent [HashSemantics]
    (seed : Node) (site : Site) (h i : Nat) (l r : Node) :
    (Oracle.forsParent (query .signing) seed site h i l r).read evalHash =
      forsBranch seed site h i l r := by
  rfl

private theorem read_fors_leaf [HashSemantics]
    (seed : Node) (site : Site) (i : Nat) (v : Node) :
    (Oracle.forsHash (query .signing) seed site 0 i v.val).read evalHash =
      forsLeafHash seed site i v := by
  rfl

private theorem read_fors_secret [HashSemantics]
    (seed sk : Node) (site : Site) (i : Nat) :
    (Oracle.tweak (query .signing) seed site.position
      (.forsPrf site.keypair.toUInt32 i.toUInt32) sk.val).read evalHash =
      forsSecret seed sk site i := by
  rfl

private theorem read_fors_tree [HashSemantics]
    (seed sk : Node) (site : Site) :
    ∀ (h i : Nat),
      (Oracle.tree
        (fun j => do
          let v ← Oracle.tweak (query .signing) seed site.position
            (.forsPrf site.keypair.toUInt32 j.toUInt32) sk.val
          Oracle.forsHash (query .signing) seed site 0 j v.val)
        (Oracle.forsParent (query .signing) seed site) h i).read evalHash =
      Merkle.value
        (fun j => forsLeafHash seed site j (forsSecret seed sk site j))
        (forsBranch seed site) h i
  | 0, i => by
      simp only [Oracle.tree, Merkle.value, Shared.read_bind,
        read_fors_secret, read_fors_leaf]
  | h + 1, i => by
      simp only [Oracle.tree, Merkle.value, Shared.read_bind,
        read_fors_tree, read_fors_parent]

private theorem read_fors_path [HashSemantics]
    (seed sk : Node) (site : Site) :
    ∀ (h i n : Nat),
      (Oracle.path
        (fun j => do
          let v ← Oracle.tweak (query .signing) seed site.position
            (.forsPrf site.keypair.toUInt32 j.toUInt32) sk.val
          Oracle.forsHash (query .signing) seed site 0 j v.val)
        (Oracle.forsParent (query .signing) seed site) h i n).read evalHash =
      Merkle.path
        (fun j => forsLeafHash seed site j (forsSecret seed sk site j))
        (forsBranch seed site) h i n
  | _, _, 0 => rfl
  | h, i, n + 1 => by
      simp only [Oracle.path, Merkle.path, Shared.read_bind,
        read_fors_tree, read_fors_path, Shared.read_pure]

/-- An honest query-level FORS opening reads the exact pure opening nodes. -/
theorem read_honest_fors_open [HashSemantics]
    (seed sk : Node) (site : Site) (i : Nat) :
    (Oracle.forsOpen (query .signing) seed sk site i).read evalHash =
      Stateless.forsOpen seed sk site i := by
  simp only [Oracle.forsOpen, Stateless.forsOpen, Shared.read_bind,
    Shared.read_pure, read_fors_secret, read_fors_path]

/-- Reading the verifier's FORS climb gives the pure Merkle climb. -/
private theorem read_fors_climb [HashSemantics]
    (seed : Node) (site : Site) :
    ∀ (h i : Nat) (v : Node) (path : List Node),
      (Oracle.climb (Oracle.forsParent (query .signing) seed site) h i v path).read evalHash =
        Merkle.climb (forsBranch seed site) h i v path
  | _, _, _, [] => rfl
  | h, i, v, _ :: rest => by
      simp only [Oracle.climb, Merkle.climb]
      split <;> simp only [Shared.read_bind, read_fors_parent, read_fors_climb]

/-- The actual FORS forest query reads the exact pure FORS-root list. -/
theorem read_fors_forest [HashSemantics]
    (seed : Node) (site : Site) :
    ∀ (indices : List Nat) (sig : List Node),
      (Oracle.forest (query .signing) seed site indices sig).read evalHash =
        Stateless.forsRoots seed site indices sig
  | [], _ => rfl
  | _ :: _, [] => rfl
  | i :: is, v :: vs => by
      simp only [Oracle.forest, Shared.read_bind, Shared.read_pure, Stateless.forsRoots,
        read_fors_leaf, read_fors_climb, read_fors_forest]

/-- The recovery program's only `.forsRoots` query has the supplied root list;
    all earlier forest queries use `.forsTree` addresses. -/
theorem recoverForest_forsRootsSpec [HashSemantics]
    (k : StatefulSecretKey) (sel : Selection) (sig : List Node)
    (hbot : sel.bottom.keypair < 2^32)
    (hroots :
      (Oracle.forest (query .signing) k.publicKey.seed sel.bottom sel.indices sig).read evalHash =
        canonicalForsRoots k.publicKey.seed k.skSeed sel.bottom) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.recoverForest (query .signing) k.publicKey.seed sel sig) := by
  unfold Oracle.recoverForest
  apply auditRowPred_bind (forest_forsRootsSpec k sel.bottom sel.indices sig)
  unfold Oracle.tweak
  refine ⟨fun _ site payload hsiteBound heq => ?_, trivial⟩
  obtain ⟨haddr, hpl⟩ := addr_eq_extract rfl rfl heq
  obtain ⟨hpos, _, hw1, _, _⟩ := statelessAddressBytes_injective haddr
  have hkp : sel.bottom.keypair = site.keypair := by
    simp only [StatelessRole.fields] at hw1
    have hn := congrArg UInt32.toNat hw1
    simp only [UInt32.toNat_ofNat'] at hn
    rw [Nat.mod_eq_of_lt hbot, Nat.mod_eq_of_lt hsiteBound] at hn
    exact hn
  have hs : sel.bottom = site := by
    cases sel with
    | mk indices tree leaf =>
        cases site with
        | mk pos kp =>
            simp only [Selection.bottom] at hpos hkp ⊢
            cases hpos
            cases hkp
            rfl
  subst site
  rw [← hpl, hroots]

private theorem read_honest_fors_openings [HashSemantics]
    (seed sk : Node) (site : Site) :
    ∀ indices : List Nat,
      (indices.mapM (Oracle.forsOpen (query .signing) seed sk site)).read evalHash =
        indices.map (Stateless.forsOpen seed sk site)
  | [] => rfl
  | _ :: rest => by
      simp only [List.mapM_cons, Shared.read_bind, Shared.read_pure,
        read_honest_fors_open, read_honest_fors_openings, List.map_cons]

/-- The ten nodes passed to the actual query-level FORS-roots hash are fixed
    by the signing site, even when the selected leaves differ. -/
theorem honest_fors_query_roots_fixed [HashSemantics]
    (seed sk : Node) (site : Site) (d : Digest) :
    let indices := (selectDigest d).indices
    let fs := (indices.mapM (Oracle.forsOpen (query .signing) seed sk site)).read evalHash
    (Oracle.forest (query .signing) seed site indices fs.flatten).read evalHash =
      (List.range 10).map fun j =>
        Merkle.value
          (fun i => forsLeafHash seed site i (forsSecret seed sk site i))
          (forsBranch seed site) Params.forsHeight j := by
  dsimp only
  rw [read_honest_fors_openings, read_fors_forest]
  simpa only [List.flatMap_def] using honest_fors_roots_fixed seed sk site d

/-- A signer-supplied FORS opening uses the canonical root payload. Keeping
    `fs` explicit prevents Lean from unfolding the full 10-tree program while
    matching the recovery query. -/
theorem recoverForest_of_honest_openings [HashSemantics]
    (k : StatefulSecretKey) (d : Digest) (fs : List (List Node))
    (hfs : fs = ((selectDigest d).indices.mapM
      (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed
        (selectDigest d).bottom)).read evalHash) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.recoverForest (query .signing) k.publicKey.seed
        (selectDigest d) fs.flatten) := by
  have hbot : (selectDigest d).bottom.keypair < 2^32 := by
    have hleaf : (selectDigest d).leaf < 512 := by
      unfold selectDigest
      exact Nat.mod_lt _ (by decide)
    simpa [Selection.bottom] using Nat.lt_trans hleaf (by decide : 512 < 2^32)
  have hroots :
      (Oracle.forest (query .signing) k.publicKey.seed (selectDigest d).bottom
        (selectDigest d).indices fs.flatten).read evalHash =
        canonicalForsRoots k.publicKey.seed k.skSeed (selectDigest d).bottom := by
    rw [hfs]
    exact honest_fors_query_roots_fixed k.publicKey.seed k.skSeed
      (selectDigest d).bottom d
  exact recoverForest_forsRootsSpec k (selectDigest d) fs.flatten hbot hroots

/-- The final FORS-roots hash input occurs in the audited recovery query. -/
theorem recoverForest_roots_input_mem_phase [HashSemantics]
    (phase : Phase) (seed : Node) (sel : Selection) (sig : List Node) :
    let roots := (Oracle.forest (query phase) seed sel.bottom sel.indices sig).read evalHash
    paddedSeed seed ++ statelessAddressBytes sel.bottom.position
      (.forsRoots sel.bottom.keypair.toUInt32) ++ roots.flatMap Subtype.val ∈
      inputs evalHash (Oracle.recoverForest (query phase) seed sel sig) := by
  dsimp only
  unfold Oracle.recoverForest Oracle.tweak
  rw [inputs_bind, inputs_map]
  exact List.mem_append_right _ (List.mem_singleton_self _)

theorem recoverForest_roots_input_mem [HashSemantics]
    (seed : Node) (sel : Selection) (sig : List Node) :
    let roots := (Oracle.forest (query .signing) seed sel.bottom sel.indices sig).read evalHash
    paddedSeed seed ++ statelessAddressBytes sel.bottom.position
      (.forsRoots sel.bottom.keypair.toUInt32) ++ roots.flatMap Subtype.val ∈
      inputs evalHash (Oracle.recoverForest (query .signing) seed sel sig) :=
  recoverForest_roots_input_mem_phase .signing seed sel sig

end Shrincs.Security.ROM.FirstHidden
