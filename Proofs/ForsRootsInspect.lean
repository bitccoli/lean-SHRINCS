import Proofs.PriorHitStatelessGame
import Proofs.VerifyInspectInputs

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Stateless

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- A stateless public replay necessarily hashes its ten recovered FORS
    nodes at the selected site's `.forsRoots` address. -/
theorem inspect_forsRoots_input_mem [HashSemantics]
    (pk : StatefulPublicKey) (x : Triple) (s : Stateless.Signature)
    (f : Bytes)
    (hdec : decodeSignature x.signature = some (.stateless s))
    (hframe : boundMessage x.context pk.sfRoot x.message = .ok f) :
    let sel := Stateless.select pk s.r f
    let roots := (Oracle.forest (query .verification) pk.seed sel.bottom
      sel.indices s.fors.val).read evalHash
    paddedSeed pk.seed ++ statelessAddressBytes sel.bottom.position
      (.forsRoots sel.bottom.keypair.toUInt32) ++ roots.flatMap Subtype.val ∈
      inputs evalHash (inspect pk x) := by
  dsimp only
  unfold inspect
  rw [hdec, hframe]
  simp only [inputs_bind]
  have hsel :
      (do
        let inner ← query .verification (ForestCoverage.inner pk s.r f)
        let d ← query .verification
          (s.r.val ++ pk.seed.val ++ inner.val ++ [0,0,0,0])
        pure (Stateless.selectDigest d)).read evalHash =
      Stateless.select pk s.r f := by
    simp [Stateless.select, ForestCoverage.inner, Shared.read_bind,
      Shared.read_map, Shared.read_query, List.append_assoc]
  have hroot := recoverForest_roots_input_mem_phase .verification pk.seed
    (Stateless.select pk s.r f) s.fors.val
  rw [slTree_query_eq_all]
  simp only [inputs_bind]
  simp only [Shared.read_bind, Shared.read_pure, Shared.read_query] at hsel
  simp only [Shared.read_query]
  rw [hsel]
  exact List.mem_append_right _
    (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_left _ hroot)))

/-- The public verifier uses the canonical site-specific FORS roots for an
    honestly produced stateless signature. -/
theorem honest_stateless_forsRoots_fixed [HashSemantics]
    (k : StatefulSecretKey) (framed : Bytes) (rand : Option Node) :
    let sig := Stateless.sign k framed rand
    let sel := Stateless.select k.publicKey sig.r framed
    Stateless.forsRoots k.publicKey.seed sel.bottom sel.indices sig.fors.val =
      canonicalForsRoots k.publicKey.seed k.skSeed sel.bottom := by
  let r := Stateless.randomizer k.skPrf (rand.getD k.publicKey.seed) framed
  let d := evalHash (r.val ++ k.publicKey.seed.val ++
    (evalHash (r.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ framed)).val ++
      [0, 0, 0, 0])
  have hsigR : (Stateless.sign k framed rand).r = r := rfl
  have hsel : Stateless.select k.publicKey (Stateless.sign k framed rand).r framed =
      Stateless.selectDigest d := by
    rw [hsigR]
    rfl
  have hfors : (Stateless.sign k framed rand).fors.val =
      (Stateless.selectDigest d).indices.flatMap
        (Stateless.forsOpen k.publicKey.seed k.skSeed (Stateless.selectDigest d).bottom) := by
    change (Stateless.select k.publicKey r framed).indices.flatMap
      (Stateless.forsOpen k.publicKey.seed k.skSeed
        (Stateless.select k.publicKey r framed).bottom) = _
    rw [show Stateless.select k.publicKey r framed = Stateless.selectDigest d by rfl]
  simp only [hsigR, hfors]
  exact honest_fors_roots_fixed k.publicKey.seed k.skSeed (Stateless.selectDigest d).bottom d

private theorem read_fors_climb_verification [HashSemantics]
    (seed : Node) (site : Site) :
    ∀ (h i : Nat) (v : Node) (path : List Node),
      (Oracle.climb (Oracle.forsParent (query .verification) seed site)
        h i v path).read evalHash =
      Merkle.climb (forsBranch seed site) h i v path
  | _, _, _, [] => rfl
  | h, i, v, _ :: rest => by
      simp only [Oracle.climb, Merkle.climb]
      split <;> simp only [Shared.read_bind, read_fors_climb_verification]
      all_goals rfl

theorem read_fors_forest_verification [HashSemantics]
    (seed : Node) (site : Site) :
    ∀ (indices : List Nat) (sig : List Node),
      (Oracle.forest (query .verification) seed site indices sig).read evalHash =
        Stateless.forsRoots seed site indices sig
  | [], _ => rfl
  | _ :: _, [] => rfl
  | i :: is, v :: vs => by
      simp only [Oracle.forest, Shared.read_bind, Shared.read_pure,
        Stateless.forsRoots, read_fors_forest_verification]
      congr 1
      change (Oracle.climb (Oracle.forsParent (query .verification) seed site)
        0 i (Oracle.forsHash (query .verification) seed site 0 i v.val |>.read evalHash)
          (vs.take Params.forsHeight)).read evalHash = _
      rw [show (Oracle.forsHash (query .verification) seed site 0 i v.val).read evalHash =
        forsLeafHash seed site i v by rfl]
      exact read_fors_climb_verification seed site 0 i _ (vs.take Params.forsHeight)

theorem honest_stateless_inspect_forsRoots_input [HashSemantics]
    (k : StatefulSecretKey) (z : Triple) (framed : Bytes) (rand : Option Node)
    (hframe : boundMessage z.context k.publicKey.sfRoot z.message = .ok framed)
    (hwire : z.signature = (Stateless.sign k framed rand).bytes) :
    let sig := Stateless.sign k framed rand
    let sel := Stateless.select k.publicKey sig.r framed
    paddedSeed k.publicKey.seed ++ statelessAddressBytes sel.bottom.position
      (.forsRoots sel.bottom.keypair.toUInt32) ++
      (canonicalForsRoots k.publicKey.seed k.skSeed sel.bottom).flatMap Subtype.val ∈
      inputs evalHash (inspect k.publicKey z) := by
  let sig := Stateless.sign k framed rand
  have hdec : decodeSignature z.signature = some (.stateless sig) := by
    rw [hwire]
    exact decode_encode (.stateless sig) trivial
  have hmem := inspect_forsRoots_input_mem k.publicKey z sig framed hdec hframe
  have hroots :
      (Oracle.forest (query .verification) k.publicKey.seed
        (Stateless.select k.publicKey sig.r framed).bottom
        (Stateless.select k.publicKey sig.r framed).indices sig.fors.val).read evalHash =
      canonicalForsRoots k.publicKey.seed k.skSeed
        (Stateless.select k.publicKey sig.r framed).bottom := by
    rw [read_fors_forest_verification]
    exact honest_stateless_forsRoots_fixed k framed rand
  dsimp only at hmem ⊢
  rw [hroots] at hmem
  exact hmem

/-- If the sampled private game hashed a FORS-roots input at the same site as
    an honest issued stateless signature, public inspection hashes that exact
    raw input. This handles repeated signatures and private cache replay. -/
theorem private_forsRoots_in_honest_inspect
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ =
      some ((pk, some (t, x, true)), tr, last))
    (hgood : goodSeedConst pk.seed)
    {row : Entry} (hrow : row ∈ tr) (hpriv : ordinary row.phase = false)
    (site : Site) (hsite : site.keypair < 2^32) (payload : Bytes)
    (heq : row.input = paddedSeed pk.seed ++
      statelessAddressBytes site.position (.forsRoots site.keypair.toUInt32) ++ payload)
    (z : Triple) (framed : Bytes) (rand : Option Node)
    (hframe : letI : HashSemantics := world last
      boundMessage z.context pk.sfRoot z.message = .ok framed)
    (hwire : letI : HashSemantics := world last
      z.signature = (Stateless.sign (keyFromTape l e) framed rand).bytes)
    (hsiteEq : letI : HashSemantics := world last
      site = (Stateless.select pk
        (Stateless.sign (keyFromTape l e) framed rand).r framed).bottom) :
    letI : HashSemantics := world last
    row.input ∈ inputs evalHash (inspect pk z) := by
  letI : HashSemantics := world last
  have hpk := sampled_game_public_key run
  have hpayload := sampled_forsRoots_payload_exact run hgood hrow hpriv
    site hsite payload heq
  have hframeK : boundMessage z.context (keyFromTape l e).publicKey.sfRoot
      z.message = .ok framed := by rwa [← hpk]
  have hpub := honest_stateless_inspect_forsRoots_input
    (keyFromTape l e) z framed rand hframeK hwire
  rw [← hpk] at hpub
  rw [hsiteEq] at heq hpayload
  rw [hpayload] at heq
  exact heq ▸ hpub

end Shrincs.Security.ROM.FirstHidden
