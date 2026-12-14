import Proofs.ForsRootsInspect
import Proofs.PriorHitNotReleased

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Stateless

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- The first XMSS layer's raw verification queries are a prefix of the
    complete hypertree verification trace. -/
theorem xmss_inputs_first_layer
    (H : Bytes → Digest) (seed msg : Node) (sig : List Node)
    (site : Site) (rest : List Site) :
    inputs H (Oracle.xmss (query .verification) seed site msg (sig.take 44)) ⊆
      inputs H (Oracle.layers (query .verification) seed msg sig (site :: rest)) := by
  intro a ha
  simp only [Oracle.layers, inputs_bind]
  exact List.mem_append_left _ ha

/-- Every site visited by the hypertree has an XMSS verifier subprogram in
    the public replay, with the message and signature slice selected by the
    preceding layers. -/
theorem xmss_inputs_of_visited_site
    (H : Bytes → Digest) (seed msg : Node) (sig : List Node)
    (sites : List Site) (target : Site) (visited : target ∈ sites) :
    ∃ layerMsg layerSig,
      inputs H (Oracle.xmss (query .verification) seed target layerMsg layerSig) ⊆
        inputs H (Oracle.layers (query .verification) seed msg sig sites) := by
  induction sites generalizing msg sig with
  | nil => cases visited
  | cons site rest ih =>
      rcases List.mem_cons.mp visited with rfl | later
      · exact ⟨msg, sig.take 44, xmss_inputs_first_layer H seed msg sig target rest⟩
      · obtain ⟨layerMsg, layerSig, sub⟩ :=
          ih ((Oracle.xmss (query .verification) seed site msg (sig.take 44)).read H)
            (sig.drop 44) later
        refine ⟨layerMsg, layerSig, ?_⟩
        intro a ha
        simp only [Oracle.layers, inputs_bind]
        exact List.mem_append_right _ (sub ha)

/-- A visited stateless WOTS site contributes its XMSS verifier queries to
    the serialized hypertree replay. -/
theorem slTree_contains_visited_xmss
    (H : Bytes → Digest) (seed : Node) (sel : Selection)
    (fors ht : List Node) (site : Site) (visited : site ∈ sel.sites) :
    ∃ layerMsg layerSig,
      inputs H (Oracle.xmss (query .verification) seed site layerMsg layerSig) ⊆
        inputs H (tree seed (slTree sel fors ht)) := by
  let root := (Oracle.recoverForest (query .verification) seed sel fors).read H
  obtain ⟨layerMsg, layerSig, sub⟩ :=
    xmss_inputs_of_visited_site H seed root ht sel.sites site visited
  refine ⟨layerMsg, layerSig, ?_⟩
  intro a ha
  rw [slTree_query_eq_all]
  simp only [inputs_bind]
  exact List.mem_append_right _ (sub ha)

/-- The stateless tree replay remains present in `inspect` after the
    randomizer and message-selection queries. -/
theorem inspect_contains_stateless_tree [HashSemantics]
    (pk : StatefulPublicKey) (z : Triple) (s : Stateless.Signature)
    (framed : Bytes)
    (parsed : decodeSignature z.signature = some (.stateless s))
    (frame : boundMessage z.context pk.sfRoot z.message = .ok framed) :
    let inner := evalHash (ForestCoverage.inner pk s.r framed)
    let selected := Stateless.selectDigest
      (evalHash (s.r.val ++ pk.seed.val ++ inner.val ++ [0,0,0,0]))
    inputs evalHash (tree pk.seed (slTree selected s.fors.val s.ht.val)) ⊆
      inputs evalHash (inspect pk z) := by
  dsimp only
  intro a ha
  simp only [inspect, parsed, frame, inputs_bind, read_query] at ⊢
  exact List.mem_append.mpr (Or.inr (List.mem_append.mpr
    (Or.inr (List.mem_append.mpr (Or.inl ha)))))

/-- Any WOTS site on the selected stateless hypertree has a verifier query
    subprogram inside the public inspection of its signature. -/
theorem inspect_contains_visited_xmss [HashSemantics]
    (pk : StatefulPublicKey) (z : Triple) (s : Stateless.Signature)
    (framed : Bytes)
    (parsed : decodeSignature z.signature = some (.stateless s))
    (frame : boundMessage z.context pk.sfRoot z.message = .ok framed)
    (site : Site)
    (visited : site ∈
      (Stateless.selectDigest (evalHash
        (s.r.val ++ pk.seed.val ++
          (evalHash (ForestCoverage.inner pk s.r framed)).val ++ [0,0,0,0]))).sites) :
    ∃ layerMsg layerSig,
      inputs evalHash (Oracle.xmss (query .verification) pk.seed site layerMsg layerSig) ⊆
        inputs evalHash (inspect pk z) := by
  let sel := Stateless.selectDigest (evalHash
    (s.r.val ++ pk.seed.val ++
      (evalHash (ForestCoverage.inner pk s.r framed)).val ++ [0,0,0,0]))
  obtain ⟨layerMsg, layerSig, sub⟩ :=
    slTree_contains_visited_xmss evalHash pk.seed sel s.fors.val s.ht.val site visited
  refine ⟨layerMsg, layerSig, ?_⟩
  intro a ha
  exact inspect_contains_stateless_tree pk z s framed parsed frame (sub ha)

/-- For an honestly signed stateless response, each selected XMSS site has
    its complete verifier subprogram in the public inspection. -/
theorem honest_inspect_contains_visited_xmss [HashSemantics]
    (k : StatefulSecretKey) (z : Triple) (framed : Bytes) (rand : Option Node)
    (frame : boundMessage z.context k.publicKey.sfRoot z.message = .ok framed)
    (wire : z.signature = (Stateless.sign k framed rand).bytes)
    (site : Site)
    (visited : site ∈
      (Stateless.select k.publicKey (Stateless.sign k framed rand).r framed).sites) :
    ∃ layerMsg layerSig,
      inputs evalHash
        (Oracle.xmss (query .verification) k.publicKey.seed site layerMsg layerSig) ⊆
        inputs evalHash (inspect k.publicKey z) := by
  let s := Stateless.sign k framed rand
  have parsed : decodeSignature z.signature = some (.stateless s) := by
    rw [wire]
    exact decode_encode (.stateless s) trivial
  have visited' : site ∈
      (Stateless.selectDigest (evalHash
        (s.r.val ++ k.publicKey.seed.val ++
          (evalHash (ForestCoverage.inner k.publicKey s.r framed)).val ++
            [0,0,0,0]))).sites := by
    simpa only [Stateless.select, ForestCoverage.inner] using visited
  exact inspect_contains_visited_xmss k.publicKey z s framed parsed frame site visited'

/-- A private FORS-roots input at the same site as an honestly issued
    stateless signature is queried by that signature's public replay. The
    result applies to repeated stateless requests and cached private rows. -/
theorem issued_stateless_forsRoots_replayed
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ =
      some ((pk, some (t, x, true)), tr, last))
    (hgood : goodPriorTape e ds)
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
  have hseed : pk.seed = seedNode (splitSeed e).2.2 := by
    rw [hpk]
    have hs := joined_public_seed (splitSeed e) l
    rw [join_split_seed] at hs
    exact hs
  have hgoodSeed : goodSeedConst pk.seed := hseed ▸ hgood.1
  exact private_forsRoots_in_honest_inspect run hgoodSeed hrow hpriv
    site hsite payload heq z framed rand hframe hwire hsiteEq

/-- The FORS-roots address case of the stateless publication argument: an
    unreleased same-site private roots input contradicts public inspection. -/
theorem issued_stateless_forsRoots_not_unreleased
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ =
      some ((pk, some (t, x, true)), tr, last))
    (hgood : goodPriorTape e ds)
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
        (Stateless.sign (keyFromTape l e) framed rand).r framed).bottom)
    (hnot : letI : HashSemantics := world last
      row.input ∉ inputs evalHash (inspect pk z)) : False := by
  exact hnot (issued_stateless_forsRoots_replayed run hgood hrow hpriv
    site hsite payload heq z framed rand hframe hwire hsiteEq)

end Shrincs.Security.ROM.FirstHidden
