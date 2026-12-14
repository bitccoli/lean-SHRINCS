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

/-! ### 1. Exact `HMAC_255` witness for private `grindInput` rows -/

def GrindHmacSpec (k : StatefulSecretKey) (evalHash : Bytes → Digest) (a : Bytes) : Prop :=
  ∀ (p : Position) (m : Digest) (j : UInt16),
    a = grindInput k.publicKey.seed p m j →
    ∃ (r : Node) (inner : Digest) (f : Bytes),
      m = evalHash (r.val ++ k.publicKey.seed.val ++ inner.val ++ p.bytes) ∧
      r = (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
        (k.publicKey.seed.val ++ p.bytes ++ f)).read evalHash

private theorem grindHmacSpec_empty (k : StatefulSecretKey) (evalHash : Bytes → Digest) {a : Bytes}
    (hne : ∀ (p : Position) (m : Digest) (j : UInt16), a ≠ grindInput k.publicKey.seed p m j) :
    GrindHmacSpec k evalHash a :=
  fun p m j eq => False.elim (hne p m j eq)

private theorem grindInput_len_local (seed : Node) (p : Position) (m : Digest) (j : UInt16) :
    (grindInput seed p m j).length = 116 := by
  have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  have ha : (addressBytes p .grind).length = 22 := rfl
  unfold grindInput
  simp [hp, ha, m.property]

private theorem ne_grindInput_of_padded_tag {seed : Node} {addr payload : Bytes}
    (hlen : addr.length = 22) (htag : addr[9]? ≠ some StatefulRole.grind.fields.tag)
    {p : Position} {m : Digest} {j : UInt16} :
    paddedSeed seed ++ addr ++ payload ≠ grindInput seed p m j := by
  intro eq
  have h : paddedSeed seed ++ (addr ++ payload) =
      paddedSeed seed ++ ((addressBytes p .grind).take 10 ++
        (m.val ++ List.replicate 8 (0 : UInt8) ++ [(j >>> 8).toUInt8, j.toUInt8])) := by
    unfold grindInput at eq
    simpa only [List.append_assoc] using eq
  have hget := congrArg (fun xs => xs[64 + 9]?) h
  have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  have haLen : (addressBytes p .grind).length = 22 := rfl
  have h10 : ((addressBytes p .grind).take 10).length = 10 := by simp [haLen]
  have h1 : (paddedSeed seed ++ (addr ++ payload))[64 + 9]? = addr[9]? := by
    rw [List.getElem?_append_right (by rw [hp]; omega), hp, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  have h2 : (paddedSeed seed ++ ((addressBytes p .grind).take 10 ++
        (m.val ++ List.replicate 8 (0 : UInt8) ++ [(j >>> 8).toUInt8, j.toUInt8])))[64 + 9]? =
      ((addressBytes p .grind).take 10)[9]? := by
    rw [List.getElem?_append_right (by rw [hp]; omega), hp, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  have h9 : ((addressBytes p .grind).take 10)[9]? = some StatefulRole.grind.fields.tag := by
    rw [List.getElem?_take_of_lt (by omega)]
    simp [addressBytes, packAddress_tag, StatefulRole.fields]
  exact htag (h1.symm.trans (hget.trans (h2.trans h9)))

private theorem grindHmacSpec_of_padded_tag (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    {a addr payload : Bytes} (ha : a = paddedSeed k.publicKey.seed ++ addr ++ payload)
    (hlen : addr.length = 22) (htag : addr[9]? ≠ some StatefulRole.grind.fields.tag) :
    GrindHmacSpec k evalHash a := by
  apply grindHmacSpec_empty
  intro p m j eq
  exact ne_grindInput_of_padded_tag hlen htag (ha.symm.trans eq)

private theorem grindHmacSpec_of_rSeed (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) {r : Node} {tail a : Bytes}
    (ha : a = r.val ++ k.publicKey.seed.val ++ tail) :
    GrindHmacSpec k evalHash a := by
  apply grindHmacSpec_empty
  intro p m j eq
  unfold grindInput at eq
  exact ne_paddedSeed_of_rSeed hgood.1 (by simpa [List.append_assoc] using ha.symm.trans eq)

private theorem grindHmacSpec_of_hmac (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (role : Phase) (key : Node) (padByte : UInt8)
    (hpad : padByte = 0 ∨ padByte = 255) (msg : Bytes) :
    AuditRowPred evalHash (fun _ => GrindHmacSpec k evalHash)
      (Oracle.hmac (query role) (key.val ++ List.replicate 48 padByte) msg) := by
  unfold Oracle.hmac
  apply auditRowPred_bind
  · exact ⟨fun _ => grindHmacSpec_empty k evalHash (fun p m j eq => by
      have hne : padByte ^^^ 0x36 ≠ 0 := by rcases hpad with rfl | rfl <;> decide
      exact ne_hmacPad_of_paddedSeed (seed := k.publicKey.seed) (prf := key) hne msg _
        (by simpa [grindInput, List.append_assoc] using eq)), trivial⟩
  · apply auditRowPred_bind
    · exact ⟨fun _ => grindHmacSpec_empty k evalHash (fun p m j eq => by
        have hne : padByte ^^^ 0x5c ≠ 0 := by rcases hpad with rfl | rfl <;> decide
        exact ne_hmacPad_of_paddedSeed (seed := k.publicKey.seed) (prf := key) hne _ _
          (by simpa [grindInput, List.append_assoc] using eq)), trivial⟩
    · trivial

private theorem grindHmacSpec_grind_loop (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (p : Position) (dig : Digest)
    (hdig : ∃ (r : Node) (inner : Digest) (f : Bytes),
      dig = evalHash (r.val ++ k.publicKey.seed.val ++ inner.val ++ p.bytes) ∧
      r = (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
        (k.publicKey.seed.val ++ p.bytes ++ f)).read evalHash) :
    ∀ (fuel start : Nat),
      AuditRowPred evalHash (fun _ => GrindHmacSpec k evalHash)
        (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) k.publicKey.seed p dig j) start fuel)
  | 0, _ => by simp [Oracle.grind]; trivial
  | m + 1, start => by
      simp only [Oracle.grind]
      apply auditRowPred_bind
      · unfold grindHash
        apply auditRowPred_bind
        · refine ⟨fun _ p' m' j' hEq => ?_, trivial⟩
          unfold grindInput at hEq
          have hpLen : (paddedSeed k.publicKey.seed).length = 64 := by simp [paddedSeed, k.publicKey.seed.property]
          have hpos : p = p' := by
            have h64 := congrArg (fun xs => (xs.drop 64).take 9) hEq
            simp only [List.append_assoc] at h64
            rw [List.drop_left' hpLen, List.drop_left' hpLen] at h64
            have htake9 : ∀ (q : Position) (tail : Bytes), ((addressBytes q .grind).take 10 ++ tail).take 9 = q.bytes := by
              intro q tail
              have hqb : q.bytes.length = 9 := by simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes]
              have h10 : ((addressBytes q .grind).take 10).take 9 = q.bytes := by
                rw [List.take_take]; simp only [Nat.min_eq_left (by omega : 9 ≤ 10)]
                unfold addressBytes packAddress; simp only [List.append_assoc]; exact List.take_left' hqb
              rw [List.take_append_of_le_length (by have : (addressBytes q .grind).length = 22 := rfl; simp [this])]
              exact h10
            rw [htake9 p, htake9 p'] at h64
            exact position_inj p p' h64
          subst hpos
          have hmEq : dig = m' := by
            have h74 := congrArg (fun xs => (xs.drop 74).take 32) hEq
            have hpre : (paddedSeed k.publicKey.seed ++ (addressBytes p .grind).take 10).length = 74 := by
              have ha : (addressBytes p .grind).length = 22 := rfl
              simp [hpLen, ha]
            simp only [List.append_assoc] at h74
            rw [← List.append_assoc (paddedSeed k.publicKey.seed), ← List.append_assoc (paddedSeed k.publicKey.seed),
              List.drop_left' hpre, List.drop_left' hpre, List.take_left' dig.property, List.take_left' m'.property] at h74
            exact Subtype.ext h74
          rw [← hmEq]
          exact hdig
        · trivial
      · cases (wotsDigits <$> grindHash (query .signing) k.publicKey.seed p dig start.toUInt16).read evalHash with
        | none => exact grindHmacSpec_grind_loop k evalHash p dig hdig m (start + 1)
        | some _ => trivial

attribute [local irreducible] keyFromTape Shrincs.generateKey Oracle.grind WotsC.grind Oracle.fxOpening Oracle.fxValue Oracle.sfLeaf Oracle.chains Oracle.hmac Oracle.sfSecret Oracle.sfStep WotsC.walk Oracle.tree Oracle.slLeaf Oracle.forsParent Oracle.slParent Oracle.xmss Oracle.climb Oracle.forest Oracle.forsOpen Oracle.recoverForest Oracle.signLayers Oracle.slSign Oracle.sfSign Oracle.selection Oracle.path Oracle.tweak WotsC.endpoints in
theorem game_grind_hmac255_spec {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    (hgood : goodSeedConst pk.seed) :
    letI : HashSemantics := world last
    ∀ row ∈ tr, ordinary row.phase = false → GrindHmacSpec (keyFromTape l e) evalHash row.input := by
  have hpk0 := sampled_game_public_key run
  letI : HashSemantics := world last
  have hpk : pk = (keyFromTape l e).publicKey := hpk0
  have hgoodK : goodSeedConst (keyFromTape l e).publicKey.seed := hpk ▸ hgood
  have hsfStep : ∀ (role : Phase) (p : Position) (c j : Nat) (v : Node),
      AuditRowPred evalHash (fun _ => GrindHmacSpec (keyFromTape l e) evalHash)
        (Oracle.sfStep (query role) (keyFromTape l e).publicKey.seed p c j v) := by
    intro role p c j v; unfold Oracle.sfStep chainHash
    exact ⟨fun _ => grindHmacSpec_of_padded_tag _ evalHash rfl rfl
      (by simp [addressBytes, packAddress_tag, StatefulRole.fields]), trivial⟩
  have hslStep : ∀ (role : Phase) (s : Site) (c j : Nat) (v : Node),
      AuditRowPred evalHash (fun _ => GrindHmacSpec (keyFromTape l e) evalHash)
        (Oracle.slStep (query role) (keyFromTape l e).publicKey.seed s c j v) := by
    intro role s c j v; unfold Oracle.slStep Oracle.tweak
    exact ⟨fun _ => grindHmacSpec_of_padded_tag _ evalHash rfl rfl
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]), trivial⟩
  have hslLeaf : ∀ (role : Phase) (p : Position) (kp : Nat),
      AuditRowPred evalHash (fun _ => GrindHmacSpec (keyFromTape l e) evalHash)
        (Oracle.slLeaf (query role) (keyFromTape l e).publicKey.seed (keyFromTape l e).skSeed p kp) := by
    intro role p kp; unfold Oracle.slLeaf
    apply auditRowPred_bind
    · apply auditRowPred_mapM_local
      intro c
      apply auditRowPred_bind
      · unfold Oracle.slSecret Oracle.tweak
        exact ⟨fun _ => grindHmacSpec_of_padded_tag _ evalHash rfl rfl
          (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]), trivial⟩
      · exact auditRowPred_walk_lt (fun j v _ => hslStep role ⟨p, kp⟩ c j v) 0 _ 15 (by omega)
    · unfold Oracle.tweak
      exact ⟨fun _ => grindHmacSpec_of_padded_tag _ evalHash rfl rfl
        (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]), trivial⟩
  have hslPar : ∀ (role : Phase) (p : Position) (h j : Nat) (l0 r0 : Node),
      AuditRowPred evalHash (fun _ => GrindHmacSpec (keyFromTape l e) evalHash)
        (Oracle.slParent (query role) (keyFromTape l e).publicKey.seed p h j l0 r0) := by
    intro role p h j l0 r0; unfold Oracle.slParent Oracle.tweak
    exact ⟨fun _ => grindHmacSpec_of_padded_tag _ evalHash rfl rfl
      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]), trivial⟩
  have hsfLeaf : ∀ (role : Phase) (loc : Location),
      AuditRowPred evalHash (fun _ => GrindHmacSpec (keyFromTape l e) evalHash)
        (Oracle.sfLeaf (query role) (keyFromTape l e) loc) := by
    intro role loc; unfold Oracle.sfLeaf
    apply auditRowPred_bind
    · apply auditRowPred_mapM_local
      intro c
      apply auditRowPred_bind
      · unfold Oracle.sfSecret
        exact ⟨fun _ => grindHmacSpec_of_padded_tag _ evalHash rfl rfl
          (by simp [addressBytes, packAddress_tag, StatefulRole.fields]), trivial⟩
      · exact auditRowPred_walk_lt (fun j v _ => hsfStep role loc.position c j v) 0 _ 15 (by omega)
    · exact ⟨fun _ => grindHmacSpec_of_padded_tag _ evalHash rfl rfl
        (by simp [addressBytes, packAddress_tag, StatefulRole.fields]), trivial⟩
  have hfxVal : ∀ (role : Phase) (n : Nat) (loc : Location),
      AuditRowPred evalHash (fun _ => GrindHmacSpec (keyFromTape l e) evalHash)
        (Oracle.fxValue (query role) (keyFromTape l e) loc n) := by
    intro role n; induction n with
    | zero => intro loc; simp only [Oracle.fxValue]; exact hsfLeaf role loc
    | succ m ih =>
        intro loc; simp only [Oracle.fxValue]
        split
        · exact hsfLeaf role loc
        · apply auditRowPred_bind (ih (Fxmss.child loc 0))
          apply auditRowPred_bind (ih (Fxmss.child loc 1))
          unfold parentHash
          exact ⟨fun _ => grindHmacSpec_of_padded_tag _ evalHash rfl rfl
            (by simp [addressBytes, packAddress_tag, StatefulRole.fields]), trivial⟩
  have hfxOp : ∀ (loc : Location) (n : Nat) (p : Location),
      AuditRowPred evalHash (fun _ => GrindHmacSpec (keyFromTape l e) evalHash)
        (Oracle.fxOpening (query .signing) (keyFromTape l e) loc p n) := by
    intro loc n; induction n with
    | zero => intro p; simp only [Oracle.fxOpening]; trivial
    | succ m ih =>
        intro p; simp only [Oracle.fxOpening]; split
        · trivial
        · apply auditRowPred_bind (ih _)
          cases (Oracle.fxOpening (query .signing) (keyFromTape l e) loc
              (Fxmss.child p ((loc.index.testBit (loc.depth - (p.depth + 1))).toNat)) m).read evalHash with
          | none => trivial
          | some _ => apply auditRowPred_bind (hfxVal .signing m _); trivial
  have hdigLe : ∀ (x n : Nat), ∀ d ∈ Stateless.digits x 4 n, d ≤ 15 := fun x n d hd => by
    simp only [Stateless.digits, List.mem_map] at hd
    rcases hd with ⟨i, _, rfl⟩; omega
  have hinteract : ∀ (fuel : Nat) (trc : Transcript) (prog : Program),
      AuditRowPred evalHash (fun _ => GrindHmacSpec (keyFromTape l e) evalHash)
        (interact (keyFromTape l e) b fuel trc prog) := by
    intro fuel; induction fuel with
    | zero => intro _ _; simp only [interact]; trivial
    | succ n ih =>
        intro trc prog
        cases prog with
        | finish x =>
            simp only [interact]
            exact auditRowPred_bind (auditRowPred_of_ordOnly (ordOnly_verify x.message x.signature x.context _)) trivial
        | hash bs next =>
            simp only [interact]; split
            · trivial
            · exact ⟨fun h => by simp [ordinary] at h, ih _ _⟩
        | sign req next =>
            simp only [interact]
            have hsign : ∀ qopt, AuditRowPred evalHash (fun _ => GrindHmacSpec (keyFromTape l e) evalHash)
                (Oracle.sign (query .signing) req.message req.context (keyFromTape l e) qopt req.randomness) := by
              intro qopt; unfold Oracle.sign; split
              · trivial
              · cases qopt.bind (fun q => (keyFromTape l e).layout.select q.toNat) with
                | some loc =>
                    cases boundMessage req.context (keyFromTape l e).publicKey.slRoot req.message with
                    | error _ => trivial
                    | ok f =>
                        unfold Oracle.sfSign
                        let k := keyFromTape l e
                        apply auditRowPred_bind (grindHmacSpec_of_hmac k evalHash .signing _ 255 (Or.inr rfl) _)
                        let r₀ := (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
                          (k.publicKey.seed.val ++ loc.position.bytes ++ f)).read evalHash
                        let dig := (messageHash (query .signing) r₀ k.publicKey.seed k.publicKey.sfRoot loc.position f).read evalHash
                        have hdig : ∃ (r' : Node) (inner' : Digest) (f' : Bytes),
                            dig = evalHash (r'.val ++ k.publicKey.seed.val ++ inner'.val ++ loc.position.bytes) ∧
                            r' = (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
                              (k.publicKey.seed.val ++ loc.position.bytes ++ f')).read evalHash :=
                          ⟨r₀, evalHash (r₀.val ++ k.publicKey.seed.val ++ k.publicKey.sfRoot.val ++ loc.position.bytes ++ f), f,
                            by simp [dig, messageHash, Shared.read_bind, Shared.read_query, List.append_assoc], rfl⟩
                        apply auditRowPred_bind
                        · unfold messageHash
                          apply auditRowPred_bind
                          · refine ⟨fun _ => grindHmacSpec_of_rSeed k evalHash hgoodK (r := r₀) (tail := k.publicKey.sfRoot.val ++ loc.position.bytes ++ f) ?_, trivial⟩
                            dsimp only [r₀, k]; simp only [List.append_assoc]
                          · let innerDig := (query .signing (r₀.val ++ k.publicKey.seed.val ++ k.publicKey.sfRoot.val ++ loc.position.bytes ++ f)).read evalHash
                            refine ⟨fun _ => grindHmacSpec_of_rSeed k evalHash hgoodK (r := r₀) (tail := innerDig.val ++ loc.position.bytes) ?_, trivial⟩
                            dsimp only [r₀, innerDig, k]; simp only [List.append_assoc]
                        · apply auditRowPred_bind (grindHmacSpec_grind_loop k evalHash loc.position dig hdig 65536 0)
                          cases hg : (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) k.publicKey.seed loc.position dig j) 0 65536).read evalHash with
                          | none => trivial
                          | some pair =>
                              have hdsLe : ∀ d ∈ pair.2, d ≤ 15 := by
                                have hgr := oracle_grind_read_eq evalHash k.publicKey.seed loc.position dig 65536 0
                                exact fun d hd => by
                                  have hgr2 : WotsC.grind (@WotsC.digitsAt ⟨evalHash⟩ k.publicKey.seed loc.position dig) 0 65536 = some pair := by
                                    rw [← hgr]; exact hg
                                  exact (WotsC.digit_facts (WotsC.grind_sound hgr2)).2.2 d hd
                              apply auditRowPred_bind (hfxOp loc k.layout.depth Fxmss.root)
                              cases (Oracle.fxOpening (query .signing) k loc Fxmss.root k.layout.depth).read evalHash with
                              | none => trivial
                              | some _ =>
                                  apply auditRowPred_bind (auditRowPred_chains_le
                                    (fun ch => by
                                      unfold Oracle.sfSecret
                                      exact ⟨fun _ => grindHmacSpec_of_padded_tag k evalHash rfl rfl
                                        (by simp [addressBytes, packAddress_tag, StatefulRole.fields]), trivial⟩)
                                    (fun ch j v _ => hsfStep .signing loc.position ch j v)
                                    0 pair.2 hdsLe)
                                  trivial
                | none =>
                    cases boundMessage req.context (keyFromTape l e).publicKey.sfRoot req.message with
                    | error _ => trivial
                    | ok f =>
                        apply auditRowPred_bind
                        · unfold Oracle.slSign
                          let k := keyFromTape l e
                          apply auditRowPred_bind (grindHmacSpec_of_hmac k evalHash .signing _ 0 (Or.inl rfl) _)
                          let r₀ := (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 0)
                            ((req.randomness.getD k.publicKey.seed).val ++ f)).read evalHash
                          apply auditRowPred_bind
                          · unfold Oracle.selection
                            apply auditRowPred_bind
                            · refine ⟨fun _ => grindHmacSpec_of_rSeed k evalHash hgoodK (r := r₀) (tail := k.publicKey.slRoot.val ++ f) ?_, trivial⟩
                              dsimp only [r₀, k]; simp only [List.append_assoc]
                            · let innerSel := (query .signing (r₀.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ f)).read evalHash
                              refine ⟨fun _ => grindHmacSpec_of_rSeed k evalHash hgoodK (r := r₀) (tail := innerSel.val ++ [0, 0, 0, 0]) ?_, trivial⟩
                              dsimp only [r₀, innerSel, k]; simp only [List.append_assoc]
                          · apply auditRowPred_bind
                            · apply auditRowPred_mapM_local
                              intro idx
                              unfold Oracle.forsOpen
                              apply auditRowPred_bind
                              · unfold Oracle.tweak
                                exact ⟨fun _ => grindHmacSpec_of_padded_tag k evalHash rfl rfl
                                  (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]), trivial⟩
                              · apply auditRowPred_bind (auditRowPred_path_local
                                  (fun j => auditRowPred_bind
                                    (by unfold Oracle.tweak; exact ⟨fun _ => grindHmacSpec_of_padded_tag k evalHash rfl rfl
                                      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]), trivial⟩)
                                    (by unfold Oracle.forsHash Oracle.tweak; exact ⟨fun _ => grindHmacSpec_of_padded_tag k evalHash rfl rfl
                                      (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]), trivial⟩))
                                  (fun _ _ _ _ => by unfold Oracle.forsParent Oracle.forsHash Oracle.tweak
                                                     exact ⟨fun _ => grindHmacSpec_of_padded_tag k evalHash rfl rfl
                                                       (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]), trivial⟩)
                                  Params.forsHeight 0 idx)
                                trivial
                            · apply auditRowPred_bind
                              · unfold Oracle.recoverForest
                                apply auditRowPred_bind
                                · have hfor : ∀ is sig, AuditRowPred evalHash (fun _ => GrindHmacSpec k evalHash)
                                      (Oracle.forest (query .signing) k.publicKey.seed
                                        ((Oracle.selection (query .signing) k.publicKey r₀ f).read evalHash).bottom is sig) := by
                                    intro is; induction is with
                                    | nil => intro sig; rw [Oracle.forest.eq_def]; trivial
                                    | cons i is' ihf =>
                                        intro sig; cases sig with
                                        | nil => rw [Oracle.forest.eq_def]; trivial
                                        | cons _ vs =>
                                            rw [Oracle.forest.eq_def]
                                            apply auditRowPred_bind
                                            · unfold Oracle.forsHash Oracle.tweak
                                              exact ⟨fun _ => grindHmacSpec_of_padded_tag k evalHash rfl rfl
                                                (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]), trivial⟩
                                            · apply auditRowPred_bind (auditRowPred_climb_local
                                                (fun _ _ _ _ => by unfold Oracle.forsParent Oracle.forsHash Oracle.tweak
                                                                   exact ⟨fun _ => grindHmacSpec_of_padded_tag k evalHash rfl rfl
                                                                     (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]), trivial⟩)
                                                (vs.take Params.forsHeight) 0 i _)
                                              apply auditRowPred_bind (ihf _)
                                              trivial
                                  exact hfor _ _
                                · unfold Oracle.tweak
                                  exact ⟨fun _ => grindHmacSpec_of_padded_tag k evalHash rfl rfl
                                    (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]), trivial⟩
                              · have hly : ∀ sites msg, AuditRowPred evalHash (fun _ => GrindHmacSpec k evalHash)
                                    (Oracle.signLayers (query .signing) k.publicKey.seed k.skSeed msg sites) := by
                                  intro sites; induction sites with
                                  | nil => intro _; rw [Oracle.signLayers.eq_def]; trivial
                                  | cons s ss ihs =>
                                      intro msg; rw [Oracle.signLayers.eq_def]
                                      have htwLe : ∀ d ∈ twDigits msg, d ≤ 15 := fun d hd => by
                                        unfold twDigits at hd
                                        rcases List.mem_append.mp hd with h1 | h2
                                        · exact hdigLe _ 32 d h1
                                        · exact hdigLe _ 3 d h2
                                      apply auditRowPred_bind (auditRowPred_chains_le
                                        (fun c => by unfold Oracle.slSecret Oracle.tweak
                                                     exact ⟨fun _ => grindHmacSpec_of_padded_tag k evalHash rfl rfl
                                                       (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]), trivial⟩)
                                        (fun c j v _ => hslStep .signing s c j v) 0 _ htwLe)
                                      apply auditRowPred_bind (auditRowPred_path_local (hslLeaf .signing s.position) (hslPar .signing s.position) Params.xmssHeight 0 s.keypair)
                                      apply auditRowPred_bind
                                      · unfold Oracle.xmss
                                        apply auditRowPred_bind (auditRowPred_endpoints_le (fun c j v _ => hslStep .signing s c j v) 0 _ _ htwLe)
                                        apply auditRowPred_bind
                                        · unfold Oracle.tweak
                                          exact ⟨fun _ => grindHmacSpec_of_padded_tag k evalHash rfl rfl
                                            (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]), trivial⟩
                                        · exact auditRowPred_climb_local (hslPar .signing s.position) _ 0 s.keypair _
                                      · apply auditRowPred_bind (ihs _); trivial
                                apply auditRowPred_bind (hly _ _); trivial
                        · trivial
            rcases req.reserve with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
            · trivial
            · exact auditRowPred_bind (hsign _) (ih _ _)
            · trivial
            · exact auditRowPred_bind (hsign _) (ih _ _)
  have haudit := audit_of_sample run evalHash (fun row hrow => by
    change (last.answers.lookup row.input).getD _ = row.output
    rw [(sample_lookup run).1 row hrow]; rfl)
  have hgame : AuditRowPred evalHash (fun _ => GrindHmacSpec (keyFromTape l e) evalHash) (game l b A e r) := by
    unfold game
    have hlay : (keyFromTape l e).layout = l := by unfold keyFromTape Shrincs.generateKey; rfl
    apply auditRowPred_bind
    · have hseed : (keyFromTape l e).publicKey.seed = ⟨beBytes 16 e.val, beBytes_length 16 e.val⟩ := by
        unfold keyFromTape Shrincs.generateKey; rfl
      have hsk : (keyFromTape l e).skSeed = ⟨beBytes 16 (e.val / 2 ^ 256), beBytes_length 16 _⟩ := by
        unfold keyFromTape Shrincs.generateKey; rfl
      unfold Oracle.generateKey
      apply auditRowPred_bind
      · have hsl := auditRowPred_tree_local (hslLeaf .keygen ⟨4, 0⟩) (hslPar .keygen ⟨4, 0⟩) Params.xmssHeight 0
        rwa [hseed, hsk] at hsl
      · apply auditRowPred_bind
        · have hfxIndep : ∀ (k1 k2 : StatefulSecretKey), k1.skSeed = k2.skSeed → k1.layout = k2.layout →
              k1.publicKey.seed = k2.publicKey.seed → ∀ m loc,
              Oracle.fxValue (query .keygen) k1 loc m = Oracle.fxValue (query .keygen) k2 loc m := by
            intro k1 k2 h1 h2 h3 m; induction m with
            | zero =>
                intro loc; simp only [Oracle.fxValue, Oracle.sfLeaf, Oracle.sfSecret, Oracle.sfStep, chainHash, h1, h2, h3]
            | succ m' ih =>
                intro loc; simp only [Oracle.fxValue, h2]; split
                · simp only [Oracle.sfLeaf, Oracle.sfSecret, Oracle.sfStep, chainHash, h1, h2, h3]
                · simp only [parentHash, h3, ih]
          rw [hfxIndep _ (keyFromTape l e) hsk.symm hlay.symm hseed.symm l.depth Fxmss.root]
          exact hfxVal .keygen l.depth Fxmss.root
        · trivial
    · have hkeyEq : (Oracle.generateKey (query .keygen)
          ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) (e.val / 2 ^ 256))
          ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) (e.val / 2 ^ 128))
          ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) e.val) l).read evalHash = keyFromTape l e := by
        unfold keyFromTape; rw [read_generateKey, Oracle.generateKey_sha256]
      rw [hkeyEq]
      apply auditRowPred_bind
      · exact hinteract (b.stateful + b.stateless + b.hash + 1) {} (A r (keyFromTape l e).publicKey.bytes)
      · exact auditRowPred_of_ordOnly (ordOnly_finish _ _)
  intro row hrow hpriv
  have haudit2 : tr = ((game l b A e r).audit evalHash).2 := congrArg Prod.snd haudit.symm
  rw [haudit2] at hrow
  exact auditRowPred_mem hgame row hrow hpriv

/-! ### 2. Honest stateless layer / XMSS / WOTS-TW query helpers -/

private theorem sl_xmss_read_correct [HashSemantics]
    (seed sk : Node) (site : Site) (msg : Node) (hkp : site.keypair < 512) :
    (Oracle.xmss (query .verification) seed site msg
      (xmssSign seed sk site msg)).read evalHash =
    xmssRoot seed sk site.position := by
  have h1 : (Oracle.xmss (query .verification) seed site msg (xmssSign seed sk site msg)).read evalHash =
      xmssRecover seed site msg (xmssSign seed sk site msg) := by
    unfold Oracle.xmss xmssRecover twRecover compressTips
    have hep : ∀ c ds vs,
        (WotsC.endpoints (Oracle.slStep (query .verification) seed site) c ds vs).read evalHash =
        Id.run (WotsC.endpoints (chainStep seed site) c ds vs) := by
      intro c ds; induction ds generalizing c with
      | nil => intro vs; cases vs <;> rfl
      | cons d rest ih =>
          intro vs; cases vs with
          | nil => rfl
          | cons v vs' =>
              have hw : ∀ steps st v0,
                  (WotsC.walk (Oracle.slStep (query .verification) seed site c) st v0 steps).read evalHash =
                  Id.run (WotsC.walk (chainStep seed site c) st v0 steps) := by
                intro steps; induction steps with
                | zero => intro _ _; rfl
                | succ m ihm => intro st v0; exact ihm (st + 1) _
              simp only [WotsC.endpoints, Shared.read_bind]
              rw [hw, ih (c + 1) vs']; rfl
    have hcl : ∀ h i v p,
        (Oracle.climb (Oracle.slParent (query .verification) seed site.position) h i v p).read evalHash =
        Merkle.climb (xmssBranch seed site.position) h i v p := by
      intro h i v p; induction p generalizing h i v with
      | nil => rfl
      | cons _ _ ih =>
          simp only [Oracle.climb, Merkle.climb]
          split <;> simp only [Shared.read_bind, ih] <;> rfl
    simp only [Shared.read_bind, Shared.read_map, Shared.read_query, hep, Oracle.tweak]
    exact hcl 0 site.keypair _ _
  rw [h1]
  exact Stateless.xmss_correct seed sk site msg hkp

def honestLayerMsg [HashSemantics] (seed sk : Node) : List Site → Node → Nat → Node
  | _, msg, 0 => msg
  | [], msg, _ + 1 => msg
  | s :: ss, _, j + 1 => honestLayerMsg seed sk ss (Stateless.xmssRoot seed sk s.position) j

theorem honest_layers_xmss_exact [HashSemantics]
    (seed sk : Node) :
    ∀ (sites : List Site) (msg : Node) (idx : Nat) (hidx : idx < sites.length),
      (∀ s ∈ sites, s.keypair < 512) →
      let ht := Stateless.signLayers seed sk msg sites
      let site := sites[idx]'hidx
      let layerMsg := honestLayerMsg seed sk sites msg idx
      (ht.drop (44 * idx)).take 44 = Stateless.xmssSign seed sk site layerMsg ∧
      inputs evalHash (Oracle.xmss (query .verification) seed site layerMsg (Stateless.xmssSign seed sk site layerMsg)) ⊆
        inputs evalHash (Oracle.layers (query .verification) seed msg ht sites)
  | [], _, _, hidx, _ => by simp at hidx
  | s :: ss, msg, 0, _, hb => by
      dsimp only [honestLayerMsg, List.getElem_cons_zero]
      have hlen : (Stateless.xmssSign seed sk s msg).length = 44 := Stateless.xmssSign_length ..
      have htake : (Stateless.signLayers seed sk msg (s :: ss)).take 44 = Stateless.xmssSign seed sk s msg := by
        simp only [Stateless.signLayers]; exact List.take_left' hlen
      refine ⟨by simpa [Nat.mul_zero] using htake, ?_⟩
      intro a ha
      rw [Oracle.layers.eq_2, inputs_bind, htake]
      exact List.mem_append_left _ ha
  | s :: ss, msg, j + 1, hidx, hb => by
      dsimp only [honestLayerMsg, List.getElem_cons_succ]
      have hsLt : s.keypair < 512 := hb s List.mem_cons_self
      have hlen : (Stateless.xmssSign seed sk s msg).length = 44 := Stateless.xmssSign_length ..
      have hdrop44 : (Stateless.signLayers seed sk msg (s :: ss)).drop 44 =
          Stateless.signLayers seed sk (Stateless.xmssRoot seed sk s.position) ss := by
        simp only [Stateless.signLayers, Stateless.xmss_correct seed sk s msg hsLt]
        exact List.drop_left' hlen
      have htake44 : (Stateless.signLayers seed sk msg (s :: ss)).take 44 = Stateless.xmssSign seed sk s msg := by
        simp only [Stateless.signLayers]; exact List.take_left' hlen
      have hih := honest_layers_xmss_exact seed sk ss (Stateless.xmssRoot seed sk s.position) j
        (by simp at hidx; omega) (fun u hu => hb u (List.mem_cons_of_mem _ hu))
      dsimp only at hih
      constructor
      · have hmul : 44 * (j + 1) = 44 + 44 * j := by omega
        rw [hmul, ← List.drop_drop, hdrop44]
        exact hih.1
      · intro a ha
        rw [Oracle.layers.eq_2, inputs_bind, htake44, hdrop44, sl_xmss_read_correct seed sk s msg hsLt]
        exact List.mem_append_right _ (hih.2 ha)

theorem honest_layers_inputs_char [HashSemantics]
    (seed sk : Node) :
    ∀ (sites : List Site) (msg : Node) (a : Bytes),
      (∀ s ∈ sites, s.keypair < 512) →
      a ∈ inputs evalHash (Oracle.layers (query .verification) seed msg (Stateless.signLayers seed sk msg sites) sites) →
      ∃ (idx : Nat) (hidx : idx < sites.length),
        let site := sites[idx]'hidx
        let layerMsg := honestLayerMsg seed sk sites msg idx
        a ∈ inputs evalHash (Oracle.xmss (query .verification) seed site layerMsg (Stateless.xmssSign seed sk site layerMsg))
  | [], _, _, _, ha => by simp [Oracle.layers, inputs, Query.audit, pure] at ha
  | s :: ss, msg, a, hb, ha => by
      have hsLt : s.keypair < 512 := hb s List.mem_cons_self
      have hlen : (Stateless.xmssSign seed sk s msg).length = 44 := Stateless.xmssSign_length ..
      have htake44 : (Stateless.signLayers seed sk msg (s :: ss)).take 44 = Stateless.xmssSign seed sk s msg := by
        simp only [Stateless.signLayers]; exact List.take_left' hlen
      have hdrop44 : (Stateless.signLayers seed sk msg (s :: ss)).drop 44 =
          Stateless.signLayers seed sk (Stateless.xmssRoot seed sk s.position) ss := by
        simp only [Stateless.signLayers, Stateless.xmss_correct seed sk s msg hsLt]
        exact List.drop_left' hlen
      rw [Oracle.layers.eq_2, inputs_bind, htake44, hdrop44, sl_xmss_read_correct seed sk s msg hsLt] at ha
      rcases List.mem_append.mp ha with hhead | htail
      · exact ⟨0, Nat.succ_pos _, hhead⟩
      · obtain ⟨idx, hidx, hmem⟩ := honest_layers_inputs_char seed sk ss (Stateless.xmssRoot seed sk s.position) a
          (fun u hu => hb u (List.mem_cons_of_mem _ hu)) htail
        exact ⟨idx + 1, Nat.succ_lt_succ hidx, hmem⟩

theorem mem_signLayers_char [HashSemantics]
    (seed sk : Node) :
    ∀ (sites : List Site) (msg : Node) (v : Node),
      (∀ s ∈ sites, s.keypair < 512) →
      v ∈ Stateless.signLayers seed sk msg sites →
      ∃ (idx : Nat) (hidx : idx < sites.length),
        let site := sites[idx]'hidx
        let layerMsg := honestLayerMsg seed sk sites msg idx
        v ∈ Stateless.xmssSign seed sk site layerMsg
  | [], _, _, _, hv => by cases hv
  | s :: ss, msg, v, hb, hv => by
      have hsLt : s.keypair < 512 := hb s List.mem_cons_self
      simp only [Stateless.signLayers, Stateless.xmss_correct seed sk s msg hsLt] at hv
      rcases List.mem_append.mp hv with h1 | h2
      · exact ⟨0, Nat.succ_pos _, h1⟩
      · obtain ⟨idx, hidx, hmem⟩ := mem_signLayers_char seed sk ss (Stateless.xmssRoot seed sk s.position) v
          (fun u hu => hb u (List.mem_cons_of_mem _ hu)) h2
        exact ⟨idx + 1, Nat.succ_lt_succ hidx, hmem⟩

theorem inspect_contains_layer_xmss_exact [HashSemantics]
    (k : StatefulSecretKey) (z : Triple) (framed : Bytes) (rand : Option Node)
    (hframe : boundMessage z.context k.publicKey.sfRoot z.message = .ok framed)
    (hwire : z.signature = (Stateless.sign k framed rand).bytes)
    (layer : Nat) (hlayer : layer < 5) :
    let s := Stateless.sign k framed rand
    let sel := Stateless.select k.publicKey s.r framed
    let site := sel.sites[layer]'(by simp [Selection.sites, Params.layers]; omega)
    let layerMsg := honestLayerMsg k.publicKey.seed k.skSeed sel.sites
      (forsRecover k.publicKey.seed sel.bottom sel.indices s.fors.val) layer
    (s.ht.val.drop (44 * layer)).take 44 = xmssSign k.publicKey.seed k.skSeed site layerMsg ∧
    inputs evalHash (Oracle.xmss (query .verification) k.publicKey.seed site layerMsg
      (xmssSign k.publicKey.seed k.skSeed site layerMsg)) ⊆
      inputs evalHash (inspect k.publicKey z) := by
  dsimp only
  let s := Stateless.sign k framed rand
  let sel := Stateless.select k.publicKey s.r framed
  have hparsed : decodeSignature z.signature = some (.stateless s) := by
    rw [hwire]; exact decode_encode (.stateless s) trivial
  have hsel : (Stateless.selectDigest (evalHash
      (s.r.val ++ k.publicKey.seed.val ++
        (evalHash (ForestCoverage.inner k.publicKey s.r framed)).val ++ [0, 0, 0, 0]))) = sel := by
    simp [sel, Stateless.select, ForestCoverage.inner]
  have hf : s.ht.val = Stateless.signLayers k.publicKey.seed k.skSeed
      (forsRecover k.publicKey.seed sel.bottom sel.indices s.fors.val) sel.sites := rfl
  have hrec : (Oracle.recoverForest (query .verification) k.publicKey.seed sel s.fors.val).read evalHash =
      forsRecover k.publicKey.seed sel.bottom sel.indices s.fors.val := by
    unfold Oracle.recoverForest forsRecover
    simp only [Shared.read_bind, Shared.read_map, Shared.read_query, read_fors_forest_verification, Oracle.tweak]
    rfl
  have hb : ∀ st ∈ sel.sites, st.keypair < 512 := fun st hst => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hst
    exact layerSite_keypair_lt sel.tree sel.leaf i
  have hlex := honest_layers_xmss_exact k.publicKey.seed k.skSeed sel.sites
    (forsRecover k.publicKey.seed sel.bottom sel.indices s.fors.val) layer
    (by simp [Selection.sites, Params.layers]; omega) hb
  dsimp only at hlex
  refine ⟨by rw [hf]; exact hlex.1, ?_⟩
  intro a ha
  apply inspect_contains_stateless_tree k.publicKey z s framed hparsed hframe
  rw [hsel, slTree_query_eq_all]
  simp only [inputs_bind]
  apply List.mem_append_right
  rw [hrec]
  change a ∈ inputs evalHash (Oracle.layers (query .verification) k.publicKey.seed
    (forsRecover k.publicKey.seed sel.bottom sel.indices s.fors.val) s.ht.val sel.sites)
  rw [hf]
  exact hlex.2 ha

/-! ### 3. Stateless WOTS-TW and XMSS-parent publication helpers -/

private theorem inputs_slStep [HashSemantics] (role : Phase) (seed : Node) (s : Site) (c j : Nat) (v : Node) :
    inputs evalHash (Oracle.slStep (query role) seed s c j v) =
      [paddedSeed seed ++ statelessAddressBytes s.position (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32) ++ v.val] := rfl

private theorem sl_walk_step_mem_inputs [HashSemantics] (role : Phase) (seed : Node) (s : Site) (c : Nat) :
    ∀ (steps start : Nat) (v : Node) (k : Nat), k < steps →
      paddedSeed seed ++ statelessAddressBytes s.position (.chain s.keypair.toUInt32 c.toUInt32 (start + k).toUInt32) ++
        ((WotsC.walk (Oracle.slStep (query role) seed s c) start v k).read evalHash).val ∈
        inputs evalHash (WotsC.walk (Oracle.slStep (query role) seed s c) start v steps)
  | 0, _, _, _, hk => by omega
  | m + 1, start, v, 0, _ => by
      simp only [WotsC.walk, Shared.read_pure, Nat.add_zero, inputs_bind, inputs_slStep]
      exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
  | m + 1, start, v, k + 1, hk => by
      simp only [WotsC.walk, Shared.read_bind, inputs_bind]
      apply List.mem_append_right
      have hadd : start + (k + 1) = (start + 1) + k := by omega
      rw [hadd]
      exact sl_walk_step_mem_inputs role seed s c m (start + 1) _ k (by omega)

private theorem sl_walk_inputs_char [HashSemantics] (role : Phase) (seed : Node) (s : Site) (c : Nat) :
    ∀ (steps start : Nat) (v : Node) (a : Bytes),
      a ∈ inputs evalHash (WotsC.walk (Oracle.slStep (query role) seed s c) start v steps) →
      ∃ k < steps, a = paddedSeed seed ++ statelessAddressBytes s.position (.chain s.keypair.toUInt32 c.toUInt32 (start + k).toUInt32) ++
        ((WotsC.walk (Oracle.slStep (query role) seed s c) start v k).read evalHash).val
  | 0, _, _, _, ha => by simp [WotsC.walk, inputs, Query.audit, pure] at ha
  | m + 1, start, v, a, ha => by
      simp only [WotsC.walk, inputs_bind, inputs_slStep] at ha
      rcases List.mem_append.mp ha with hhead | htail
      · rw [List.mem_singleton] at hhead
        exact ⟨0, Nat.succ_pos m, by simpa [WotsC.walk, Shared.read_pure, Nat.add_zero] using hhead⟩
      · obtain ⟨k, hk, heq⟩ := sl_walk_inputs_char role seed s c m (start + 1) _ a htail
        refine ⟨k + 1, by omega, ?_⟩
        have hadd : start + (k + 1) = (start + 1) + k := by omega
        rw [hadd]
        simpa [WotsC.walk, Shared.read_bind] using heq

theorem sl_walk_compose_read [HashSemantics] (r1 r2 : Phase) (seed : Node) (s : Site) (c : Nat) :
    ∀ (n1 n2 start : Nat) (v : Node),
      (WotsC.walk (Oracle.slStep (query r2) seed s c) (start + n1)
        ((WotsC.walk (Oracle.slStep (query r1) seed s c) start v n1).read evalHash) n2).read evalHash =
      (WotsC.walk (Oracle.slStep (query r1) seed s c) start v (n1 + n2)).read evalHash
  | 0, n2, start, v => by
      simp only [WotsC.walk, Shared.read_pure, Nat.add_zero, Nat.zero_add]
      induction n2 generalizing start v with
      | zero => rfl
      | succ m ih =>
          simp only [WotsC.walk, Shared.read_bind]
          have h1 : (Oracle.slStep (query r2) seed s c start v).read evalHash =
              (Oracle.slStep (query r1) seed s c start v).read evalHash := rfl
          rw [h1]; exact ih (start + 1) _
  | m + 1, n2, start, v => by
      simp only [WotsC.walk, Shared.read_bind, Nat.succ_add]
      have hadd : start + (m + 1) = (start + 1) + m := by omega
      rw [hadd]
      exact sl_walk_compose_read r1 r2 seed s c m n2 (start + 1) _

private theorem sl_endpoints_step_mem [HashSemantics] (role : Phase) (seed : Node) (s : Site) :
    ∀ (ds : List Nat) (vs : List Node) (c : Nat) (hlen : ds.length = vs.length)
      (i : Nat) (hi : i < ds.length) (k : Nat), k < WotsC.remaining (ds[i]'hi) →
        paddedSeed seed ++ statelessAddressBytes s.position (.chain s.keypair.toUInt32 (c + i).toUInt32 ((ds[i]'hi) + k).toUInt32) ++
          ((WotsC.walk (Oracle.slStep (query role) seed s (c + i)) (ds[i]'hi) (vs[i]'(hlen ▸ hi)) k).read evalHash).val ∈
          inputs evalHash (WotsC.endpoints (Oracle.slStep (query role) seed s) c ds vs)
  | [], _, _, _, _, hi, _, _ => by simp at hi
  | _ :: _, [], _, hlen, _, _, _, _ => by simp at hlen
  | d :: ds, v :: vs, c, hlen, 0, _, k, hk => by
      simp only [WotsC.endpoints, inputs_bind, Nat.add_zero, List.getElem_cons_zero]
      exact List.mem_append_left _ (sl_walk_step_mem_inputs role seed s c (WotsC.remaining d) d v k hk)
  | d :: ds, v :: vs, c, hlen, i + 1, hi, k, hk => by
      simp only [WotsC.endpoints, inputs_bind, List.getElem_cons_succ] at hk ⊢
      apply List.mem_append_right
      apply List.mem_append_left
      have hadd : c + (i + 1) = (c + 1) + i := by omega
      rw [hadd]
      exact sl_endpoints_step_mem role seed s ds vs (c + 1) (Nat.succ.inj hlen) i (Nat.lt_of_succ_lt_succ hi) k hk

theorem sl_endpoints_inputs_char [HashSemantics] (role : Phase) (seed : Node) (s : Site) :
    ∀ (ds : List Nat) (vs : List Node) (c : Nat) (a : Bytes) (hlen : ds.length = vs.length),
      a ∈ inputs evalHash (WotsC.endpoints (Oracle.slStep (query role) seed s) c ds vs) →
      ∃ (i : Nat) (hi : i < ds.length) (k : Nat), k < WotsC.remaining (ds[i]'hi) ∧
        a = paddedSeed seed ++ statelessAddressBytes s.position (.chain s.keypair.toUInt32 (c + i).toUInt32 ((ds[i]'hi) + k).toUInt32) ++
          ((WotsC.walk (Oracle.slStep (query role) seed s (c + i)) (ds[i]'hi) (vs[i]'(hlen ▸ hi)) k).read evalHash).val
  | [], _, _, _, _, ha => by simp [WotsC.endpoints, inputs, Query.audit, pure] at ha
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | d :: ds, v :: vs, c, a, hlen, ha => by
      simp only [WotsC.endpoints, inputs_bind] at ha
      rcases List.mem_append.mp ha with hhead | htail
      · obtain ⟨k, hk, heq⟩ := sl_walk_inputs_char role seed s c (WotsC.remaining d) d v a hhead
        exact ⟨0, Nat.succ_pos _, k, hk, by simpa only [Nat.add_zero, List.getElem_cons_zero] using heq⟩
      · rcases List.mem_append.mp htail with hrec | hpure
        · obtain ⟨i, hi, k, hk, heq⟩ := sl_endpoints_inputs_char role seed s ds vs (c + 1) a (Nat.succ.inj hlen) hrec
          have hadd : c + (i + 1) = (c + 1) + i := by omega
          exact ⟨i + 1, Nat.succ_lt_succ hi, k, hk, by simpa only [List.getElem_cons_succ, hadd] using heq⟩
        · simp [inputs, Query.audit, pure] at hpure

theorem sl_twValues_getElem [HashSemantics] (seed sk : Node) (s : Site) :
    ∀ (ds : List Nat) (c i : Nat) (hi : i < ds.length),
      (twValues seed sk s c ds)[i]'(by rw [twValues_length]; exact hi) =
      (Oracle.slSecret (query .signing) seed sk s (c + i) >>= fun v =>
        WotsC.walk (Oracle.slStep (query .signing) seed s (c + i)) 0 v (ds[i]'hi)).read evalHash
  | [], _, _, hi => by simp at hi
  | d :: ds, c, 0, _ => by
      simp only [twValues, List.getElem_cons_zero, Nat.add_zero, Shared.read_bind]
      have hwalk : ∀ (st : Nat) (v : Node) (n : Nat),
          WotsC.walk (chainStep seed s c) st v n =
          (WotsC.walk (Oracle.slStep (query .signing) seed s c) st v n).read evalHash := by
        intro st v n; induction n generalizing st v with
        | zero => rfl
        | succ m ih => exact ih (st + 1) _
      exact hwalk 0 _ d
  | d :: ds, c, i + 1, hi => by
      simp only [twValues, List.getElem_cons_succ]
      have hadd : c + (i + 1) = (c + 1) + i := by omega
      rw [hadd]
      exact sl_twValues_getElem seed sk s ds (c + 1) i (by simp at hi; omega)

theorem sl_xmss_tree_eq_value [HashSemantics] (seed sk : Node) (p : Position) :
    ∀ (h i : Nat),
      (Oracle.tree (Oracle.slLeaf (query .signing) seed sk p)
        (Oracle.slParent (query .signing) seed p) h i).read evalHash =
      Merkle.value (xmssLeaf seed sk p) (xmssBranch seed p) h i
  | 0, i => by
      have hmap : ∀ (xs : List Nat),
          (xs.mapM fun c => Oracle.slSecret (query .signing) seed sk ⟨p, i⟩ c >>= fun v =>
            WotsC.walk (Oracle.slStep (query .signing) seed ⟨p, i⟩ c) 0 v 15).read evalHash =
          xs.map (fun c => Id.run (WotsC.walk (chainStep seed ⟨p, i⟩ c) 0 (chainSecret seed sk ⟨p, i⟩ c) 15)) := by
        intro xs; induction xs with
        | nil => rfl
        | cons c cs ih =>
            have hw : ∀ (st : Nat) (v : Node) (n : Nat),
                (WotsC.walk (Oracle.slStep (query .signing) seed ⟨p, i⟩ c) st v n).read evalHash =
                Id.run (WotsC.walk (chainStep seed ⟨p, i⟩ c) st v n) := by
              intro st v n; induction n generalizing st v with
              | zero => rfl
              | succ m ihm => exact ihm (st + 1) _
            simp only [List.mapM_cons, List.map_cons, Shared.read_bind, Shared.read_pure, ih, hw]
            rfl
      simp only [Oracle.tree, Merkle.value, Oracle.slLeaf, xmssLeaf, twPublic, compressTips, Shared.read_bind]
      rw [hmap]; rfl
  | m + 1, i => by
      simp only [Oracle.tree, Merkle.value, Shared.read_bind]
      rw [sl_xmss_tree_eq_value seed sk p m (2 * i), sl_xmss_tree_eq_value seed sk p m (2 * i + 1)]
      rfl

theorem sl_path_getElem [HashSemantics] (seed sk : Node) (p : Position) :
    ∀ (h n level i : Nat) (hh : h < n),
      (Merkle.path (xmssLeaf seed sk p) (xmssBranch seed p) level i n)[h]'(by
        have hlen : ∀ (n' l' i' : Nat), (Merkle.path (xmssLeaf seed sk p) (xmssBranch seed p) l' i' n').length = n' := by
          intro n'; induction n' with | zero => simp [Merkle.path] | succ _ ih => intro _ _; simp [Merkle.path, ih]
        rw [hlen]; exact hh) =
      (Oracle.tree (Oracle.slLeaf (query .signing) seed sk p)
        (Oracle.slParent (query .signing) seed p) (level + h)
        (if (i / 2 ^ h) % 2 = 0 then i / 2 ^ h + 1 else i / 2 ^ h - 1)).read evalHash
  | _, 0, _, _, hh => by simp at hh
  | 0, m + 1, level, i, _ => by
      simp only [Merkle.path, List.getElem_cons_zero, Nat.pow_zero, Nat.div_one, Nat.add_zero]
      rw [sl_xmss_tree_eq_value]
  | h' + 1, m + 1, level, i, hh => by
      simp only [Merkle.path, List.getElem_cons_succ]
      have h1 := sl_path_getElem seed sk p h' m (level + 1) (i / 2) (by omega)
      have hadd : level + (h' + 1) = (level + 1) + h' := by omega
      have hpow : i / 2 ^ (h' + 1) = (i / 2) / 2 ^ h' := by
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      simpa only [hadd, hpow] using h1

private theorem inputs_slParent [HashSemantics] (role : Phase) (seed : Node) (p : Position) (h j : Nat) (l0 r0 : Node) :
    inputs evalHash (Oracle.slParent (query role) seed p h j l0 r0) =
      [paddedSeed seed ++ statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32) ++ (l0.val ++ r0.val)] := rfl

theorem sl_climb_inputs_char [HashSemantics] (seed : Node) (p : Position) :
    ∀ (auth : List Node) (h i : Nat) (v : Node) (a : Bytes),
      a ∈ inputs evalHash (Oracle.climb (Oracle.slParent (query .verification) seed p) h i v auth) →
      ∃ d, ∃ hd : d < auth.length,
        let curVal := Merkle.climb (xmssBranch seed p) h i v (auth.take d)
        let j := i / 2 ^ (d + 1)
        a = if (i / 2 ^ d) % 2 = 0 then
          paddedSeed seed ++ statelessAddressBytes p (.xmss (h + d + 1).toUInt32 j.toUInt32) ++ (curVal.val ++ (auth[d]'hd).val)
        else
          paddedSeed seed ++ statelessAddressBytes p (.xmss (h + d + 1).toUInt32 j.toUInt32) ++ ((auth[d]'hd).val ++ curVal.val)
  | [], _, _, _, _, ha => by simp [Oracle.climb, inputs, Query.audit, pure] at ha
  | sib :: rest, h, i, v, a, ha => by
      simp only [Oracle.climb] at ha
      by_cases hev : i % 2 = 0
      · simp only [hev, ↓reduceIte, inputs_bind] at ha
        rcases List.mem_append.mp ha with hhead | htail
        · refine ⟨0, Nat.succ_pos _, ?_⟩
          simp only [List.take_zero, Merkle.climb, Nat.pow_zero, Nat.div_one, Nat.add_zero, hev, ↓reduceIte,
            List.getElem_cons_zero]
          rw [inputs_slParent, List.mem_singleton] at hhead
          exact hhead
        · obtain ⟨d, hd, hrec⟩ := sl_climb_inputs_char seed p rest (h + 1) (i / 2)
            ((Oracle.slParent (query .verification) seed p (h + 1) (i / 2) v sib).read evalHash) a htail
          refine ⟨d + 1, Nat.succ_lt_succ hd, ?_⟩
          have hpow1 : i / 2 ^ (d + 1) = (i / 2) / 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          have hpow2 : i / 2 ^ (d + 1 + 1) = (i / 2) / 2 ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          have hadd : h + (d + 1) + 1 = (h + 1) + d + 1 := by omega
          have hcl : Merkle.climb (xmssBranch seed p) h i v ((sib :: rest).take (d + 1)) =
              Merkle.climb (xmssBranch seed p) (h + 1) (i / 2)
                ((Oracle.slParent (query .verification) seed p (h + 1) (i / 2) v sib).read evalHash) (rest.take d) := by
            simp only [List.take_succ_cons, Merkle.climb, hev, ↓reduceIte]; rfl
          simpa only [hcl, hpow1, hpow2, hadd, List.getElem_cons_succ] using hrec
      · simp only [hev, ↓reduceIte, inputs_bind] at ha
        rcases List.mem_append.mp ha with hhead | htail
        · refine ⟨0, Nat.succ_pos _, ?_⟩
          simp only [List.take_zero, Merkle.climb, Nat.pow_zero, Nat.div_one, Nat.add_zero, hev, ↓reduceIte,
            List.getElem_cons_zero]
          rw [inputs_slParent, List.mem_singleton] at hhead
          exact hhead
        · obtain ⟨d, hd, hrec⟩ := sl_climb_inputs_char seed p rest (h + 1) (i / 2)
            ((Oracle.slParent (query .verification) seed p (h + 1) (i / 2) sib v).read evalHash) a htail
          refine ⟨d + 1, Nat.succ_lt_succ hd, ?_⟩
          have hpow1 : i / 2 ^ (d + 1) = (i / 2) / 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          have hpow2 : i / 2 ^ (d + 1 + 1) = (i / 2) / 2 ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          have hadd : h + (d + 1) + 1 = (h + 1) + d + 1 := by omega
          have hcl : Merkle.climb (xmssBranch seed p) h i v ((sib :: rest).take (d + 1)) =
              Merkle.climb (xmssBranch seed p) (h + 1) (i / 2)
                ((Oracle.slParent (query .verification) seed p (h + 1) (i / 2) sib v).read evalHash) (rest.take d) := by
            simp only [List.take_succ_cons, Merkle.climb, hev, ↓reduceIte]; rfl
          simpa only [hcl, hpow1, hpow2, hadd, List.getElem_cons_succ] using hrec

private theorem sl_climb_step_mem [HashSemantics] (seed : Node) (p : Position) :
    ∀ (auth : List Node) (h i : Nat) (v : Node) (d : Nat) (hd : d < auth.length),
      let curVal := Merkle.climb (xmssBranch seed p) h i v (auth.take d)
      let j := i / 2 ^ (d + 1)
      (if (i / 2 ^ d) % 2 = 0 then
        paddedSeed seed ++ statelessAddressBytes p (.xmss (h + d + 1).toUInt32 j.toUInt32) ++ (curVal.val ++ (auth[d]'hd).val)
      else
        paddedSeed seed ++ statelessAddressBytes p (.xmss (h + d + 1).toUInt32 j.toUInt32) ++ ((auth[d]'hd).val ++ curVal.val)) ∈
      inputs evalHash (Oracle.climb (Oracle.slParent (query .verification) seed p) h i v auth)
  | [], _, _, _, d, hd => by simp at hd
  | sib :: rest, h, i, v, 0, _ => by
      dsimp only
      simp only [List.take_zero, Merkle.climb, Nat.pow_zero, Nat.div_one, Nat.add_zero, List.getElem_cons_zero]
      simp only [Oracle.climb]
      by_cases hev : i % 2 = 0
      · simp only [hev, ↓reduceIte, inputs_bind]
        exact List.mem_append_left _ (by rw [inputs_slParent, List.mem_singleton])
      · simp only [hev, ↓reduceIte, inputs_bind]
        exact List.mem_append_left _ (by rw [inputs_slParent, List.mem_singleton])
  | sib :: rest, h, i, v, d' + 1, hd => by
      dsimp only
      have hpow1 : i / 2 ^ (d' + 1) = (i / 2) / 2 ^ d' := by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      have hpow2 : i / 2 ^ (d' + 1 + 1) = (i / 2) / 2 ^ (d' + 1) := by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      have hadd : h + (d' + 1) + 1 = (h + 1) + d' + 1 := by omega
      simp only [Oracle.climb]
      by_cases hev : i % 2 = 0
      · simp only [hev, ↓reduceIte, inputs_bind]
        apply List.mem_append_right
        have hcl : Merkle.climb (xmssBranch seed p) h i v ((sib :: rest).take (d' + 1)) =
            Merkle.climb (xmssBranch seed p) (h + 1) (i / 2)
              ((Oracle.slParent (query .verification) seed p (h + 1) (i / 2) v sib).read evalHash) (rest.take d') := by
          simp only [List.take_succ_cons, Merkle.climb, hev, ↓reduceIte]; rfl
        have hih := sl_climb_step_mem seed p rest (h + 1) (i / 2)
          ((Oracle.slParent (query .verification) seed p (h + 1) (i / 2) v sib).read evalHash) d' (Nat.lt_of_succ_lt_succ hd)
        simpa only [hcl, hpow1, hpow2, hadd, List.getElem_cons_succ] using hih
      · simp only [hev, ↓reduceIte, inputs_bind]
        apply List.mem_append_right
        have hcl : Merkle.climb (xmssBranch seed p) h i v ((sib :: rest).take (d' + 1)) =
            Merkle.climb (xmssBranch seed p) (h + 1) (i / 2)
              ((Oracle.slParent (query .verification) seed p (h + 1) (i / 2) sib v).read evalHash) (rest.take d') := by
          simp only [List.take_succ_cons, Merkle.climb, hev, ↓reduceIte]; rfl
        have hih := sl_climb_step_mem seed p rest (h + 1) (i / 2)
          ((Oracle.slParent (query .verification) seed p (h + 1) (i / 2) sib v).read evalHash) d' (Nat.lt_of_succ_lt_succ hd)
        simpa only [hcl, hpow1, hpow2, hadd, List.getElem_cons_succ] using hih

theorem sl_xmss_endpoints_read_eq [HashSemantics]
    (seed sk : Node) (site : Site) (msg : Node) :
    let vs := twValues seed sk site 0 (twDigits msg)
    (WotsC.endpoints (Oracle.slStep (query .verification) seed site) 0 (twDigits msg) vs).read evalHash =
    (List.range 35).map (fun ch =>
      (Oracle.slSecret (query .signing) seed sk site ch >>= fun v =>
        WotsC.walk (Oracle.slStep (query .signing) seed site ch) 0 v 15).read evalHash) := by
  dsimp only
  apply List.ext_getElem
  · have heLen : ∀ (c' : Nat) (ds'' : List Nat) (vs'' : List Node), ds''.length = vs''.length →
        ((WotsC.endpoints (Oracle.slStep (query .verification) seed site) c' ds'' vs'').read evalHash).length = ds''.length := by
      intro c' ds''; induction ds'' generalizing c' with
      | nil => intro vs'' _; cases vs'' <;> rfl
      | cons _ _ ih =>
          intro vs'' hl; cases vs'' with
          | nil => simp at hl
          | cons _ _ => simp [WotsC.endpoints, Shared.read_bind, Shared.read_map, ih (c' + 1) _ (Nat.succ.inj hl)]
    rw [heLen 0 _ _ (by rw [twValues_length]), twDigits_length, List.length_map, List.length_range]
  · intro ch h1 h2
    have hch : ch < 35 := by simpa using h2
    rw [List.getElem_map, List.getElem_range]
    have hgetEp : ∀ (c' : Nat) (ds'' : List Nat) (vs'' : List Node) (hl : ds''.length = vs''.length) (i : Nat) (hi : i < ds''.length),
        ((WotsC.endpoints (Oracle.slStep (query .verification) seed site) c' ds'' vs'').read evalHash)[i]'(by
          have : ((WotsC.endpoints (Oracle.slStep (query .verification) seed site) c' ds'' vs'').read evalHash).length = ds''.length := by
            clear hi; induction ds'' generalizing c' vs'' with
            | nil => cases vs'' <;> rfl
            | cons _ _ ih =>
                cases vs'' with
                | nil => simp at hl
                | cons _ _ => simp [WotsC.endpoints, Shared.read_bind, Shared.read_map, ih (c' + 1) _ (Nat.succ.inj hl)]
          rw [this]; exact hi) =
        (WotsC.walk (Oracle.slStep (query .verification) seed site (c' + i)) (ds''[i]'hi) (vs''[i]'(hl ▸ hi)) (WotsC.remaining (ds''[i]'hi))).read evalHash := by
      intro c' ds''; induction ds'' generalizing c' with
      | nil => intro _ _ _ hi; simp at hi
      | cons _ _ ih =>
          intro vs'' hl i hi; cases vs'' with
          | nil => simp at hl
          | cons _ _ =>
              cases i with
              | zero => simp [WotsC.endpoints, Shared.read_bind, Shared.read_map]
              | succ i' =>
                  simp only [WotsC.endpoints, Shared.read_bind, Shared.read_map, List.getElem_cons_succ]
                  have hadd : c' + (i' + 1) = (c' + 1) + i' := by omega
                  rw [hadd]; exact ih (c' + 1) _ (Nat.succ.inj hl) i' (Nat.lt_of_succ_lt_succ hi)
    rw [hgetEp 0 (twDigits msg) (twValues seed sk site 0 (twDigits msg)) (twValues_length ..).symm ch (by rw [twDigits_length]; exact hch)]
    simp only [Nat.zero_add]
    rw [sl_twValues_getElem seed sk site (twDigits msg) 0 ch (by rw [twDigits_length]; exact hch)]
    simp only [Nat.zero_add, Shared.read_bind]
    have hdigLe : ∀ d ∈ twDigits msg, d ≤ 15 := fun d hd => by
      unfold twDigits at hd
      rcases List.mem_append.mp hd with h' | h' <;>
        (simp only [Stateless.digits, List.mem_map] at h'; rcases h' with ⟨_, _, rfl⟩; omega)
    have hd15 : (twDigits msg)[ch]'(by rw [twDigits_length]; exact hch) ≤ 15 := hdigLe _ (List.getElem_mem _)
    have hrem : (twDigits msg)[ch]'(by rw [twDigits_length]; exact hch) +
        WotsC.remaining ((twDigits msg)[ch]'(by rw [twDigits_length]; exact hch)) = 15 := by unfold WotsC.remaining; omega
    have hcomp := sl_walk_compose_read .signing .verification seed site ch
      ((twDigits msg)[ch]'(by rw [twDigits_length]; exact hch))
      (WotsC.remaining ((twDigits msg)[ch]'(by rw [twDigits_length]; exact hch))) 0
      ((Oracle.slSecret (query .signing) seed sk site ch).read evalHash)
    simp only [Nat.zero_add, hrem] at hcomp
    exact hcomp

attribute [local irreducible] keyFromTape Shrincs.generateKey Oracle.tree Oracle.fxValue Oracle.slLeaf Oracle.slParent Oracle.forsParent Oracle.xmss Oracle.recoverForest Oracle.signLayers Oracle.forsOpen Oracle.slSign Oracle.sfSign Oracle.selection Oracle.hmac Oracle.tweak Oracle.chains Oracle.path Oracle.climb Oracle.forest WotsC.walk WotsC.endpoints in
theorem sl_wots_chain_not_unreleased
    {l : Layout} (hdepth : l.depth = 8) {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    (hgood : goodPriorTape e ds)
    {firstRow : Entry} {pubA : Bytes}
    (hprivPub : ∃ row ∈ tr, ordinary row.phase = false ∧ row.input = pubA)
    (hedge : HonestEdge pk.seed firstRow.input (truncate16 firstRow.output) pubA)
    {site : Site} (hkp : site.keypair < 512) {msg : Node}
    {ch d : Nat} (hch : ch < 35)
    (hge : (twDigits msg)[ch]'(by rw [twDigits_length]; exact hch) ≤ d) (hle : d ≤ 15)
    (hform :
      (d = 0 ∧ firstRow.input = paddedSeed pk.seed ++
        statelessAddressBytes site.position (.wotsPrf site.keypair.toUInt32 ch.toUInt32) ++
        (keyFromTape l e).skSeed.val) ∨
      (0 < d ∧ ∃ prev : Node, firstRow.input = paddedSeed pk.seed ++
        statelessAddressBytes site.position (.chain site.keypair.toUInt32 ch.toUInt32 (d - 1).toUInt32) ++
        prev.val))
    (hout : letI : HashSemantics := world last
      truncate16 firstRow.output =
        (Oracle.slSecret (query .signing) pk.seed (keyFromTape l e).skSeed site ch >>= fun v =>
          WotsC.walk (Oracle.slStep (query .signing) pk.seed site ch) 0 v d).read evalHash) :
    letI : HashSemantics := world last
    pubA ∈ inputs evalHash
      (Oracle.xmss (query .verification) pk.seed site msg
        (xmssSign pk.seed (keyFromTape l e).skSeed site msg)) := by
  have hpk0 := sampled_game_public_key run
  letI : HashSemantics := world last
  let k := keyFromTape l e
  have hpk : pk = k.publicKey := hpk0
  have hseedEq : k.publicKey.seed = seedNode (splitSeed e).2.2 := by
    have := joined_public_seed (splitSeed e) l
    rw [join_split_seed] at this; exact this
  have hgoodK : goodSeedConst k.publicKey.seed := hseedEq ▸ hgood.1
  obtain ⟨pubRow, hpubRowMem, hpubRowPriv, hpubRowIn⟩ := hprivPub
  have hspecPub : PrivateRowSpec k (Query.audit evalHash (keyProgram l e)).snd evalHash pubA :=
    hpubRowIn ▸ game_row_spec hdepth run (hpk ▸ hgoodK) pubRow hpubRowMem hpubRowPriv
  have hextraPub : ExtraPrivSpec k evalHash pubA :=
    hpubRowIn ▸ game_extraPriv_spec hdepth run (hpk ▸ hgoodK) pubRow hpubRowMem hpubRowPriv
  have hvWalk : truncate16 firstRow.output =
      (WotsC.walk (Oracle.slStep (query .verification) pk.seed site ch)
        ((twDigits msg)[ch]'(by rw [twDigits_length]; exact hch))
        ((twValues pk.seed k.skSeed site 0 (twDigits msg))[ch]'(by rw [twValues_length, twDigits_length]; exact hch))
        (d - (twDigits msg)[ch]'(by rw [twDigits_length]; exact hch))).read evalHash := by
    rw [hout, sl_twValues_getElem pk.seed k.skSeed site (twDigits msg) 0 ch (by rw [twDigits_length]; exact hch)]
    simp only [Nat.zero_add, Shared.read_bind]
    have hcomp := sl_walk_compose_read .signing .verification pk.seed site ch
      ((twDigits msg)[ch]'(by rw [twDigits_length]; exact hch))
      (d - (twDigits msg)[ch]'(by rw [twDigits_length]; exact hch)) 0
      ((Oracle.slSecret (query .signing) pk.seed k.skSeed site ch).read evalHash)
    simp only [Nat.zero_add, show (twDigits msg)[ch]'(by rw [twDigits_length]; exact hch) +
      (d - (twDigits msg)[ch]'(by rw [twDigits_length]; exact hch)) = d by omega] at hcomp
    exact hcomp.symm
  have hedgeK : HonestEdge k.publicKey.seed firstRow.input (truncate16 firstRow.output) pubA := by
    simpa only [← hpk] using hedge
  rcases hform with ⟨rfl, hEq⟩ | ⟨hdPos, prev, hEq⟩
  · rw [hpk] at hEq
    rw [hEq] at hedgeK
    rcases honestEdge_of_slAddr hgoodK hedgeK with
        ⟨kp', c', hrole, hchild⟩ | ⟨_, _, _, _, hrole, _⟩ | ⟨_, _, _, hrole, _⟩ |
        ⟨_, _, hrole, _⟩ | ⟨_, _, _, _, hrole, _⟩ | ⟨_, _, hrole, _⟩ | ⟨_, _, _, _, _, hrole, _⟩ | ⟨_, _, _, hrole, _⟩
    · obtain ⟨hkpEq, hcEq⟩ := StatelessRole.wotsPrf.inj hrole
      have hremPos : 0 < WotsC.remaining ((twDigits msg)[ch]'(by rw [twDigits_length]; exact hch)) := by
        unfold WotsC.remaining; omega
      have hmem := sl_endpoints_step_mem .verification pk.seed site (twDigits msg)
        (twValues pk.seed k.skSeed site 0 (twDigits msg)) 0 (twValues_length ..).symm ch (by rw [twDigits_length]; exact hch) 0 hremPos
      simp only [Nat.zero_add, Nat.add_zero, WotsC.walk, Shared.read_pure] at hmem
      have hd0 : (twDigits msg)[ch]'(by rw [twDigits_length]; exact hch) = 0 := by omega
      rw [hd0] at hmem
      have hv0 : truncate16 firstRow.output =
          (twValues pk.seed k.skSeed site 0 (twDigits msg))[ch]'(by rw [twValues_length, twDigits_length]; exact hch) := by
        simpa only [hd0, Nat.sub_zero, WotsC.walk, Shared.read_pure] using hvWalk
      unfold Oracle.xmss xmssSign
      rw [List.take_left' (by simp [twValues_length, twDigits_length]), List.drop_left' (by simp [twValues_length, twDigits_length])]
      simp only [inputs_bind]
      apply List.mem_append_left
      rw [hchild, ← hpk, ← hkpEq, ← hcEq, hv0]
      exact hmem
    all_goals cases hrole
  · rw [hpk] at hEq
    rw [hEq] at hedgeK
    rcases honestEdge_of_slAddr hgoodK hedgeK with
        ⟨_, _, hrole, _⟩ | ⟨kp', c', j', hjPos, hrole, hchild⟩ | ⟨kp', tips, htipsLen, hrole, hchild⟩ |
        ⟨_, _, hrole, _⟩ | ⟨_, _, _, _, hrole, _⟩ | ⟨_, _, hrole, _⟩ | ⟨_, _, _, _, _, hrole, _⟩ | ⟨_, _, _, hrole, _⟩
    · cases hrole
    · obtain ⟨hkpEq, hcEq, hsEq⟩ := StatelessRole.chain.inj hrole
      have hjEq : j'.toUInt32 = d.toUInt32 := by
        have h1 : j'.toUInt32 = (j' - 1).toUInt32 + 1 := by
          apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_add, UInt32.toNat_ofNat', show (1 : UInt32).toNat = 1 from rfl]
          have hjS : j' = (j' - 1) + 1 := by omega
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hjS]
        have h2 : d.toUInt32 = (d - 1).toUInt32 + 1 := by
          apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_add, UInt32.toNat_ofNat', show (1 : UInt32).toNat = 1 from rfl]
          have hdS : d = (d - 1) + 1 := by omega
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hdS]
        rw [h1, ← hsEq, ← h2]
      by_cases hd15 : d = 15
      · subst hd15
        exfalso
        exact hextraPub.2.1 site.position kp'.toUInt32 c'.toUInt32 (truncate16 firstRow.output)
          (by rw [hchild, hjEq]; rfl)
      · have hklt : d - (twDigits msg)[ch]'(by rw [twDigits_length]; exact hch) <
            WotsC.remaining ((twDigits msg)[ch]'(by rw [twDigits_length]; exact hch)) := by
          unfold WotsC.remaining; omega
        have hmem := sl_endpoints_step_mem .verification pk.seed site (twDigits msg)
          (twValues pk.seed k.skSeed site 0 (twDigits msg)) 0 (twValues_length ..).symm ch (by rw [twDigits_length]; exact hch)
          (d - (twDigits msg)[ch]'(by rw [twDigits_length]; exact hch)) hklt
        simp only [Nat.zero_add, show (twDigits msg)[ch]'(by rw [twDigits_length]; exact hch) +
          (d - (twDigits msg)[ch]'(by rw [twDigits_length]; exact hch)) = d by omega] at hmem
        unfold Oracle.xmss xmssSign
        rw [List.take_left' (by simp [twValues_length, twDigits_length]), List.drop_left' (by simp [twValues_length, twDigits_length])]
        simp only [inputs_bind]
        apply List.mem_append_left
        rw [hchild, ← hpk, ← hkpEq, ← hcEq, hjEq, hvWalk]
        exact hmem
    · obtain ⟨hkpEq, _, _⟩ := StatelessRole.chain.inj hrole
      have hfm : ∀ (ns : List Node), (ns.flatMap Subtype.val).length = ns.length * 16 := by
        intro ns; induction ns with
        | nil => rfl
        | cons n _ ih => rw [List.flatMap_cons, List.length_append, n.property, ih, List.length_cons]; omega
      have htips560 : (tips.flatMap Subtype.val).length = 560 := by rw [hfm, htipsLen]
      have hnc : ¬ IsControlOrRootInput k.publicKey.seed pubA := by
        intro hc
        rcases hc with ⟨_, _, _, eq⟩ | ⟨r0, _, hr0, _, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ | ⟨_, _, eq⟩
        · exact ne_grindInput_of_padded_tag rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) (hchild.symm.trans eq)
        · exact ne_paddedSeed_of_rSeed hgoodK.1 (r := ⟨r0, hr0⟩) (by simpa [List.append_assoc] using (hchild.symm.trans eq).symm)
        · exact addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) (hchild.symm.trans eq)
        · exact addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) (hchild.symm.trans eq)
        · exact addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]) (hchild.symm.trans eq)
      have hpl := (hspecPub hnc).2.2.2.1 site.position site.keypair (tips.flatMap Subtype.val)
        (Nat.lt_trans hkp (by decide : 512 < 2 ^ 32)) htips560 (by rw [hkpEq]; exact hchild)
      unfold Oracle.xmss xmssSign
      rw [List.take_left' (by simp [twValues_length, twDigits_length]), List.drop_left' (by simp [twValues_length, twDigits_length])]
      simp only [inputs_bind]
      apply List.mem_append_right
      apply List.mem_append_left
      unfold Oracle.tweak
      rw [inputs_map, sl_xmss_endpoints_read_eq pk.seed k.skSeed site msg]
      simp only [inputs, Query.audit, query, List.map_cons, List.map_nil, List.mem_singleton]
      rw [hpk, hchild, ← hkpEq, hpl]
    all_goals cases hrole

private theorem merkle_path_take (leaf : Nat → Node) (branch : Merkle.Branch) :
    ∀ (d n level index : Nat), d ≤ n →
      (Merkle.path leaf branch level index n).take d = Merkle.path leaf branch level index d
  | 0, _, _, _, _ => by simp [Merkle.path]
  | _ + 1, 0, _, _, h => by omega
  | d + 1, n + 1, level, index, h => by
      simp only [Merkle.path, List.take_succ_cons]
      exact congrArg (_ :: ·) (merkle_path_take leaf branch d n (level + 1) (index / 2) (by omega))

theorem merkle_climb_path_take (leaf : Nat → Node) (branch : Merkle.Branch)
    (d n level index : Nat) (hd : d ≤ n) :
    Merkle.climb branch level index (Merkle.value leaf branch level index)
      ((Merkle.path leaf branch level index n).take d) =
    Merkle.value leaf branch (level + d) (index / 2 ^ d) := by
  rw [merkle_path_take leaf branch d n level index hd]
  exact Merkle.climb_path leaf branch level index d

private def XmssIdxSpec (seed : Node) (a : Bytes) : Prop :=
  ∀ (p : Position) (h j : Nat) (l r : Node), j < 2 ^ 32 →
    a = paddedSeed seed ++ statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32) ++ (l.val ++ r.val) →
    j < 512

private theorem xmssIdxSpec_of_padded_tag (seed : Node) {a addr pl : Bytes}
    (ha : a = paddedSeed seed ++ addr ++ pl) (hlen : addr.length = 22)
    (htag : addr[9]? ≠ some (StatelessRole.xmss 0 0).fields.tag) :
    XmssIdxSpec seed a := by
  intro p h j l r _ eq
  exact absurd (ha.symm.trans eq)
    (addr_tag_ne_of_padded hlen rfl (by simp only [statelessAddressBytes, packAddress_tag, StatelessRole.fields]; exact htag))

private theorem xmssIdxSpec_of_rSeed (seed : Node) (hgood : goodSeedConst seed)
    {r : Node} {tail a : Bytes} (ha : a = r.val ++ seed.val ++ tail) :
    XmssIdxSpec seed a := by
  intro _ _ _ _ _ _ eq
  exact absurd (by simpa [List.append_assoc] using ha.symm.trans eq) (ne_paddedSeed_of_rSeed hgood.1)

private theorem xmssIdxSpec_of_hmac (evalHash : Bytes → Digest)
    (seed : Node) (role : Phase) (key : Node) (padByte : UInt8)
    (hpad : padByte = 0 ∨ padByte = 255) (msg : Bytes) :
    AuditRowPred evalHash (fun _ => XmssIdxSpec seed)
      (Oracle.hmac (query role) (key.val ++ List.replicate 48 padByte) msg) := by
  unfold Oracle.hmac
  apply auditRowPred_bind
  · exact ⟨fun _ p h j l r _ eq => by
      have hne : padByte ^^^ 0x36 ≠ 0 := by rcases hpad with rfl | rfl <;> decide
      exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := key) hne msg _
        (by simpa [List.append_assoc] using eq)), trivial⟩
  · exact ⟨fun _ p h j l r _ eq => by
      have hne : padByte ^^^ 0x5c ≠ 0 := by rcases hpad with rfl | rfl <;> decide
      exact False.elim (ne_hmacPad_of_paddedSeed (seed := seed) (prf := key) hne _ _
        (by simpa [List.append_assoc] using eq)), trivial⟩

private theorem slPar_xmssIdx_spec (evalHash : Bytes → Digest) (seed : Node) (role : Phase) (p : Position) (h j : Nat) (l0 r0 : Node)
    (hj : j < 512) :
    AuditRowPred evalHash (fun _ => XmssIdxSpec seed) (Oracle.slParent (query role) seed p h j l0 r0) := by
  unfold Oracle.slParent Oracle.tweak
  refine ⟨fun _ p' h' j' l' r' hj' eq => ?_, trivial⟩
  obtain ⟨haddr, _⟩ := addr_eq_extract rfl rfl eq
  obtain ⟨_, hrole⟩ := statelessAddressBytes_injective haddr
  obtain ⟨_, _, _, hjEq⟩ := hrole
  simp only [StatelessRole.fields] at hjEq
  have hn := congrArg UInt32.toNat hjEq
  simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj (by decide : 512 < 2 ^ 32)), Nat.mod_eq_of_lt hj'] at hn
  omega

private theorem slLeaf_xmssIdx_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (role : Phase) (p : Position) (kp : Nat) :
    AuditRowPred evalHash (fun _ => XmssIdxSpec k.publicKey.seed)
      (Oracle.slLeaf (query role) k.publicKey.seed k.skSeed p kp) := by
  unfold Oracle.slLeaf
  apply auditRowPred_bind
  · apply auditRowPred_mapM_local
    intro c
    apply auditRowPred_bind
    · unfold Oracle.slSecret Oracle.tweak
      exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩
    · exact auditRowPred_walk_lt (fun j v _ => by
        unfold Oracle.slStep Oracle.tweak
        exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩) 0 _ 15 (by omega)
  · unfold Oracle.tweak
    exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩

private theorem slTree_xmssIdx_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (role : Phase) (p : Position) :
    ∀ (h i : Nat), h ≤ 9 → i < 2 ^ (9 - h) →
      AuditRowPred evalHash (fun _ => XmssIdxSpec k.publicKey.seed)
        (Oracle.tree (Oracle.slLeaf (query role) k.publicKey.seed k.skSeed p)
          (Oracle.slParent (query role) k.publicKey.seed p) h i)
  | 0, i, _, _ => slLeaf_xmssIdx_spec k evalHash role p i
  | h + 1, i, hh, hi => by
      have hpow : 2 ^ (9 - h) = 2 * 2 ^ (9 - (h + 1)) := by
        rw [← Nat.pow_succ']; congr 1; omega
      have hi512 : i < 512 := by
        have hle : 2 ^ (9 - (h + 1)) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [Oracle.tree.eq_def]
      apply auditRowPred_bind (slTree_xmssIdx_spec k evalHash role p h (2 * i) (by omega) (by omega))
      apply auditRowPred_bind (slTree_xmssIdx_spec k evalHash role p h (2 * i + 1) (by omega) (by omega))
      exact slPar_xmssIdx_spec evalHash k.publicKey.seed role p (h + 1) i _ _ hi512

private theorem slPath_xmssIdx_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (role : Phase) (p : Position) :
    ∀ (n level i : Nat), level + n ≤ 9 → i < 2 ^ (9 - level) →
      AuditRowPred evalHash (fun _ => XmssIdxSpec k.publicKey.seed)
        (Oracle.path (Oracle.slLeaf (query role) k.publicKey.seed k.skSeed p)
          (Oracle.slParent (query role) k.publicKey.seed p) level i n)
  | 0, _, _, _, _ => by rw [Oracle.path.eq_def]; trivial
  | n + 1, level, i, hle, hi => by
      have hpow : 2 ^ (9 - level) = 2 * 2 ^ (9 - (level + 1)) := by
        rw [← Nat.pow_succ']; congr 1; omega
      have hsib : (if i % 2 = 0 then i + 1 else i - 1) < 2 ^ (9 - level) := by split <;> omega
      rw [Oracle.path.eq_def]
      apply auditRowPred_bind (slTree_xmssIdx_spec k evalHash role p level _ (by omega) hsib)
      apply auditRowPred_bind (slPath_xmssIdx_spec k evalHash role p n (level + 1) (i / 2) (by omega) (by omega))
      trivial

private theorem slClimb_xmssIdx_spec (evalHash : Bytes → Digest) (seed : Node) (role : Phase) (p : Position) :
    ∀ (auth : List Node) (h i : Nat) (v : Node), i < 512 →
      AuditRowPred evalHash (fun _ => XmssIdxSpec seed)
        (Oracle.climb (Oracle.slParent (query role) seed p) h i v auth)
  | [], _, _, _, _ => by simp only [Oracle.climb]; trivial
  | _ :: xs, h, i, v, hi => by
      simp only [Oracle.climb]
      split
      · apply auditRowPred_bind (slPar_xmssIdx_spec evalHash seed role p (h + 1) (i / 2) _ _ (by omega))
        exact slClimb_xmssIdx_spec evalHash seed role p xs (h + 1) (i / 2) _ (by omega)
      · apply auditRowPred_bind (slPar_xmssIdx_spec evalHash seed role p (h + 1) (i / 2) _ _ (by omega))
        exact slClimb_xmssIdx_spec evalHash seed role p xs (h + 1) (i / 2) _ (by omega)

attribute [local irreducible] Oracle.grind WotsC.grind Oracle.fxOpening Oracle.fxValue Oracle.sfLeaf Oracle.chains Oracle.hmac Oracle.sfSecret Oracle.sfStep WotsC.walk Oracle.tree Oracle.slLeaf Oracle.forsParent Oracle.slParent Oracle.xmss Oracle.climb Oracle.forest Oracle.forsOpen Oracle.recoverForest Oracle.signLayers Oracle.slSign Oracle.sfSign Oracle.selection Oracle.path Oracle.tweak WotsC.endpoints in
private theorem sfSign_xmssIdx_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (loc : Location) (f : Bytes) :
    AuditRowPred evalHash (fun _ => XmssIdxSpec k.publicKey.seed)
      (Oracle.sfSign (query .signing) k loc f) := by
  have hsfLeaf : ∀ (u : Location),
      AuditRowPred evalHash (fun _ => XmssIdxSpec k.publicKey.seed) (Oracle.sfLeaf (query .signing) k u) := by
    intro u; unfold Oracle.sfLeaf
    apply auditRowPred_bind
    · apply auditRowPred_mapM_local; intro c; apply auditRowPred_bind
      · unfold Oracle.sfSecret
        exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]), trivial⟩
      · exact auditRowPred_walk_lt (fun j v _ => by
          unfold Oracle.sfStep chainHash
          exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]), trivial⟩) 0 _ 15 (by omega)
    · exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]), trivial⟩
  have hfx : ∀ (n : Nat) (u : Location),
      AuditRowPred evalHash (fun _ => XmssIdxSpec k.publicKey.seed) (Oracle.fxValue (query .signing) k u n) := by
    intro n; induction n with
    | zero => intro u; simp only [Oracle.fxValue]; exact hsfLeaf u
    | succ m ih =>
        intro u; simp only [Oracle.fxValue]; split
        · exact hsfLeaf u
        · apply auditRowPred_bind (ih (Fxmss.child u 0))
          apply auditRowPred_bind (ih (Fxmss.child u 1))
          unfold parentHash
          exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]), trivial⟩
  have hfxOp : ∀ (n : Nat) (u : Location),
      AuditRowPred evalHash (fun _ => XmssIdxSpec k.publicKey.seed) (Oracle.fxOpening (query .signing) k loc u n) := by
    intro n; induction n with
    | zero => intro u; simp only [Oracle.fxOpening]; trivial
    | succ m ih =>
        intro u; simp only [Oracle.fxOpening]; split
        · trivial
        · apply auditRowPred_bind (ih _)
          cases (Oracle.fxOpening (query .signing) k loc
              (Fxmss.child u ((loc.index.testBit (loc.depth - (u.depth + 1))).toNat)) m).read evalHash with
          | none => trivial
          | some _ => apply auditRowPred_bind (hfx m _); trivial
  unfold Oracle.sfSign
  apply auditRowPred_bind (xmssIdxSpec_of_hmac evalHash k.publicKey.seed .signing k.skPrf 255 (Or.inr rfl) _)
  let r₀ := (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
    (k.publicKey.seed.val ++ loc.position.bytes ++ f)).read evalHash
  let dig := (messageHash (query .signing) r₀ k.publicKey.seed k.publicKey.sfRoot loc.position f).read evalHash
  apply auditRowPred_bind
  · unfold messageHash
    apply auditRowPred_bind
    · refine ⟨fun _ => xmssIdxSpec_of_rSeed _ hgood (r := r₀) (tail := k.publicKey.sfRoot.val ++ loc.position.bytes ++ f) ?_, trivial⟩
      dsimp only [r₀]; simp only [List.append_assoc]
    · let innerDig := (query .signing (r₀.val ++ k.publicKey.seed.val ++ k.publicKey.sfRoot.val ++ loc.position.bytes ++ f)).read evalHash
      refine ⟨fun _ => xmssIdxSpec_of_rSeed _ hgood (r := r₀) (tail := innerDig.val ++ loc.position.bytes) ?_, trivial⟩
      dsimp only [r₀, innerDig]; simp only [List.append_assoc]
  · have hgr : ∀ (fuel start : Nat),
        AuditRowPred evalHash (fun _ => XmssIdxSpec k.publicKey.seed)
          (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) k.publicKey.seed loc.position dig j) start fuel) := by
      intro fuel; induction fuel with
      | zero => intro _; rw [Oracle.grind.eq_def]; trivial
      | succ m ih =>
          intro st; rw [Oracle.grind.eq_def]
          apply auditRowPred_bind
          · unfold grindHash; apply auditRowPred_bind
            · exact ⟨fun _ _ _ _ _ _ _ eq => False.elim (ne_grindInput_of_padded_tag rfl
                (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) eq.symm), trivial⟩
            · trivial
          · cases (wotsDigits <$> grindHash (query .signing) k.publicKey.seed loc.position dig st.toUInt16).read evalHash with
            | none => exact ih (st + 1)
            | some _ => trivial
    apply auditRowPred_bind (hgr 65536 0)
    cases hg : (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing) k.publicKey.seed loc.position dig j) 0 65536).read evalHash with
    | none => trivial
    | some pair =>
        have hdsLe : ∀ d ∈ pair.2, d ≤ 15 := fun d hd => by
          have hgr' : WotsC.grind (@WotsC.digitsAt ⟨evalHash⟩ k.publicKey.seed loc.position dig) 0 65536 = some pair := by
            rw [← oracle_grind_read_eq evalHash k.publicKey.seed loc.position dig 65536 0]; exact hg
          exact (WotsC.digit_facts (WotsC.grind_sound hgr')).2.2 d hd
        apply auditRowPred_bind (hfxOp k.layout.depth Fxmss.root)
        cases (Oracle.fxOpening (query .signing) k loc Fxmss.root k.layout.depth).read evalHash with
        | none => trivial
        | some _ =>
            apply auditRowPred_bind (auditRowPred_chains_le
              (fun _ => by unfold Oracle.sfSecret; exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]), trivial⟩)
              (fun c j v _ => by unfold Oracle.sfStep chainHash; exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]), trivial⟩)
              0 pair.2 hdsLe)
            trivial

attribute [local irreducible] Oracle.tree Oracle.slLeaf Oracle.forsParent Oracle.slParent Oracle.xmss Oracle.climb Oracle.forest Oracle.forsOpen Oracle.recoverForest Oracle.signLayers Oracle.hmac Oracle.slSecret Oracle.slStep Oracle.chains Oracle.path Oracle.tweak WotsC.walk WotsC.endpoints in
private theorem slSign_xmssIdx_spec (k : StatefulSecretKey) (evalHash : Bytes → Digest)
    (hgood : goodSeedConst k.publicKey.seed) (f : Bytes) (rand : Option Node) :
    AuditRowPred evalHash (fun _ => XmssIdxSpec k.publicKey.seed)
      (Oracle.slSign (query .signing) k f rand) := by
  have hdigLe : ∀ (x n : Nat), ∀ d ∈ Stateless.digits x 4 n, d ≤ 15 := fun x n d hd => by
    simp only [Stateless.digits, List.mem_map] at hd
    rcases hd with ⟨i, _, rfl⟩; omega
  unfold Oracle.slSign
  apply auditRowPred_bind (xmssIdxSpec_of_hmac evalHash k.publicKey.seed .signing k.skPrf 0 (Or.inl rfl) _)
  let r₀ := (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 0)
    ((rand.getD k.publicKey.seed).val ++ f)).read evalHash
  apply auditRowPred_bind
  · unfold Oracle.selection
    apply auditRowPred_bind
    · refine ⟨fun _ => xmssIdxSpec_of_rSeed _ hgood (r := r₀) (tail := k.publicKey.slRoot.val ++ f) ?_, trivial⟩
      dsimp only [r₀]; simp only [List.append_assoc]
    · let innerSel := (query .signing (r₀.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ f)).read evalHash
      refine ⟨fun _ => xmssIdxSpec_of_rSeed _ hgood (r := r₀) (tail := innerSel.val ++ [0, 0, 0, 0]) ?_, trivial⟩
      dsimp only [r₀, innerSel]; simp only [List.append_assoc]
  · apply auditRowPred_bind
    · apply auditRowPred_mapM_local; intro idx; unfold Oracle.forsOpen
      apply auditRowPred_bind
      · unfold Oracle.tweak; exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩
      · apply auditRowPred_bind (auditRowPred_path_local
          (fun _ => auditRowPred_bind
            (by unfold Oracle.tweak; exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩)
            (by unfold Oracle.forsHash Oracle.tweak; exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩))
          (fun _ _ _ _ => by unfold Oracle.forsParent Oracle.forsHash Oracle.tweak
                             exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩)
          Params.forsHeight 0 idx)
        trivial
    · apply auditRowPred_bind
      · unfold Oracle.recoverForest; apply auditRowPred_bind
        · have hfor : ∀ is sig, AuditRowPred evalHash (fun _ => XmssIdxSpec k.publicKey.seed)
              (Oracle.forest (query .signing) k.publicKey.seed
                ((Oracle.selection (query .signing) k.publicKey r₀ f).read evalHash).bottom is sig) := by
            intro is; induction is with
            | nil => intro sig; rw [Oracle.forest.eq_def]; trivial
            | cons i is' ihf =>
                intro sig; cases sig with
                | nil => rw [Oracle.forest.eq_def]; trivial
                | cons _ vs =>
                    rw [Oracle.forest.eq_def]
                    apply auditRowPred_bind
                    · unfold Oracle.forsHash Oracle.tweak; exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩
                    · apply auditRowPred_bind (auditRowPred_climb_local
                        (fun _ _ _ _ => by unfold Oracle.forsParent Oracle.forsHash Oracle.tweak
                                           exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩)
                        (vs.take Params.forsHeight) 0 i _)
                      apply auditRowPred_bind (ihf _); trivial
          exact hfor _ _
        · unfold Oracle.tweak; exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩
      · have hly : ∀ sites msg, (∀ s ∈ sites, s.keypair < 512) →
            AuditRowPred evalHash (fun _ => XmssIdxSpec k.publicKey.seed)
              (Oracle.signLayers (query .signing) k.publicKey.seed k.skSeed msg sites) := by
          intro sites; induction sites with
          | nil => intro _ _; rw [Oracle.signLayers.eq_def]; trivial
          | cons s ss ihs =>
              intro msg hs; rw [Oracle.signLayers.eq_def]
              have hsLt : s.keypair < 512 := hs s List.mem_cons_self
              have htwLe : ∀ d ∈ twDigits msg, d ≤ 15 := fun d hd => by
                unfold twDigits at hd
                rcases List.mem_append.mp hd with h1 | h2
                · exact hdigLe _ 32 d h1
                · exact hdigLe _ 3 d h2
              apply auditRowPred_bind (auditRowPred_chains_le
                (fun _ => by unfold Oracle.slSecret Oracle.tweak; exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩)
                (fun _ _ _ _ => by unfold Oracle.slStep Oracle.tweak; exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩)
                0 _ htwLe)
              apply auditRowPred_bind (slPath_xmssIdx_spec k evalHash .signing s.position Params.xmssHeight 0 s.keypair (by decide) hsLt)
              apply auditRowPred_bind
              · unfold Oracle.xmss
                apply auditRowPred_bind (auditRowPred_endpoints_le
                  (fun _ _ _ _ => by unfold Oracle.slStep Oracle.tweak; exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩)
                  0 _ _ htwLe)
                apply auditRowPred_bind
                · unfold Oracle.tweak; exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]), trivial⟩
                · exact slClimb_xmssIdx_spec evalHash k.publicKey.seed .signing s.position _ 0 s.keypair _ hsLt
              · apply auditRowPred_bind (ihs _ (fun u hu => hs u (List.mem_cons_of_mem _ hu))); trivial
        have hsites : ∀ s ∈ (Oracle.selection (query .signing) k.publicKey r₀ f).read evalHash |>.sites, s.keypair < 512 := fun s hs => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs; exact layerSite_keypair_lt _ _ i
        apply auditRowPred_bind (hly _ _ hsites); trivial

attribute [local irreducible] Oracle.tree Oracle.fxValue Oracle.slLeaf Oracle.slParent Oracle.forsParent Oracle.xmss Oracle.recoverForest Oracle.signLayers Oracle.forsOpen Oracle.slSign Oracle.sfSign Oracle.selection Oracle.hmac Oracle.tweak Oracle.chains Oracle.path Oracle.climb Oracle.forest WotsC.walk WotsC.endpoints in
private theorem game_xmss_index_lt_512 {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    (hgood : goodSeedConst pk.seed) :
    letI : HashSemantics := world last
    ∀ row ∈ tr, ordinary row.phase = false → XmssIdxSpec pk.seed row.input := by
  have hpk0 := sampled_game_public_key run
  letI : HashSemantics := world last
  have hpk : pk = (keyFromTape l e).publicKey := hpk0
  have hgoodK : goodSeedConst (keyFromTape l e).publicKey.seed := hpk ▸ hgood
  have hlay : (keyFromTape l e).layout = l := by unfold keyFromTape Shrincs.generateKey; rfl
  have hinteract : ∀ (fuel : Nat) (trc : Transcript) (prog : Program),
      AuditRowPred evalHash (fun _ => XmssIdxSpec (keyFromTape l e).publicKey.seed)
        (interact (keyFromTape l e) b fuel trc prog) := by
    intro fuel; induction fuel with
    | zero => intro _ _; simp only [interact]; trivial
    | succ m ih =>
        intro trc prog
        cases prog with
        | finish x =>
            simp only [interact]
            exact auditRowPred_bind (auditRowPred_of_ordOnly (ordOnly_verify x.message x.signature x.context _)) trivial
        | hash bs next =>
            simp only [interact]; split
            · trivial
            · exact ⟨fun h => by simp [ordinary] at h, ih _ _⟩
        | sign req next =>
            simp only [interact]
            have hsign : ∀ qopt, AuditRowPred evalHash (fun _ => XmssIdxSpec (keyFromTape l e).publicKey.seed)
                (Oracle.sign (query .signing) req.message req.context (keyFromTape l e) qopt req.randomness) := by
              intro qopt; unfold Oracle.sign; split
              · trivial
              · cases qopt.bind (fun q => (keyFromTape l e).layout.select q.toNat) with
                | some loc =>
                    cases boundMessage req.context (keyFromTape l e).publicKey.slRoot req.message with
                    | error _ => trivial
                    | ok f => exact sfSign_xmssIdx_spec _ evalHash hgoodK loc f
                | none =>
                    cases boundMessage req.context (keyFromTape l e).publicKey.sfRoot req.message with
                    | error _ => trivial
                    | ok f => apply auditRowPred_bind (slSign_xmssIdx_spec _ evalHash hgoodK f req.randomness); trivial
            rcases req.reserve with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
            · trivial
            · exact auditRowPred_bind (hsign _) (ih _ _)
            · trivial
            · exact auditRowPred_bind (hsign _) (ih _ _)
  have haudit := audit_of_sample run evalHash (fun row hrow => by
    change (last.answers.lookup row.input).getD _ = row.output
    rw [(sample_lookup run).1 row hrow]; rfl)
  have hsfLeafKg : ∀ (u : Location),
      AuditRowPred evalHash (fun _ => XmssIdxSpec (keyFromTape l e).publicKey.seed)
        (Oracle.sfLeaf (query .keygen) (keyFromTape l e) u) := by
    intro u; unfold Oracle.sfLeaf
    apply auditRowPred_bind
    · apply auditRowPred_mapM_local; intro c; apply auditRowPred_bind
      · unfold Oracle.sfSecret
        exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]), trivial⟩
      · exact auditRowPred_walk_lt (fun j v _ => by
          unfold Oracle.sfStep chainHash
          exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]), trivial⟩) 0 _ 15 (by omega)
    · exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]), trivial⟩
  have hfx : ∀ (n : Nat) (u : Location),
      AuditRowPred evalHash (fun _ => XmssIdxSpec (keyFromTape l e).publicKey.seed)
        (Oracle.fxValue (query .keygen) (keyFromTape l e) u n) := by
    intro n; induction n with
    | zero => intro u; simp only [Oracle.fxValue]; exact hsfLeafKg u
    | succ m ih =>
        intro u; simp only [Oracle.fxValue]; split
        · exact hsfLeafKg u
        · apply auditRowPred_bind (ih (Fxmss.child u 0))
          apply auditRowPred_bind (ih (Fxmss.child u 1))
          unfold parentHash
          exact ⟨fun _ => xmssIdxSpec_of_padded_tag _ rfl rfl (by simp [addressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]), trivial⟩
  have hgame : AuditRowPred evalHash (fun _ => XmssIdxSpec (keyFromTape l e).publicKey.seed) (game l b A e r) := by
    unfold game
    apply auditRowPred_bind
    · have hseed : (keyFromTape l e).publicKey.seed = ⟨beBytes 16 e.val, beBytes_length 16 e.val⟩ := by
        unfold keyFromTape Shrincs.generateKey; rfl
      have hsk : (keyFromTape l e).skSeed = ⟨beBytes 16 (e.val / 2 ^ 256), beBytes_length 16 _⟩ := by
        unfold keyFromTape Shrincs.generateKey; rfl
      unfold Oracle.generateKey
      apply auditRowPred_bind
      · have hsl := slTree_xmssIdx_spec (keyFromTape l e) evalHash .keygen ⟨4, 0⟩ Params.xmssHeight 0 (by decide) (by decide)
        rwa [hseed, hsk] at hsl
      · apply auditRowPred_bind
        · have hfxIndep : ∀ (k1 k2 : StatefulSecretKey), k1.skSeed = k2.skSeed → k1.layout = k2.layout →
              k1.publicKey.seed = k2.publicKey.seed → ∀ m loc,
              Oracle.fxValue (query .keygen) k1 loc m = Oracle.fxValue (query .keygen) k2 loc m := by
            intro k1 k2 h1 h2 h3 m; induction m with
            | zero => intro loc; simp only [Oracle.fxValue, Oracle.sfLeaf, Oracle.sfSecret, h1, h2, h3]
            | succ m' ih => intro loc; simp only [Oracle.fxValue, h2]; split
                            · simp only [Oracle.sfLeaf, Oracle.sfSecret, h1, h2, h3]
                            · simp only [parentHash, h3, ih]
          rw [hfxIndep _ (keyFromTape l e) hsk.symm hlay.symm hseed.symm l.depth Fxmss.root]
          exact hfx l.depth Fxmss.root
        · trivial
    · have hkeyEq : (Oracle.generateKey (query .keygen)
          ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) (e.val / 2 ^ 256))
          ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) (e.val / 2 ^ 128))
          ((fun v => ⟨beBytes 16 v, beBytes_length 16 v⟩) e.val) l).read evalHash = keyFromTape l e := by
        unfold keyFromTape; rw [read_generateKey, Oracle.generateKey_sha256]
      rw [hkeyEq]
      apply auditRowPred_bind
      · exact hinteract (b.stateful + b.stateless + b.hash + 1) {} (A r (keyFromTape l e).publicKey.bytes)
      · exact auditRowPred_of_ordOnly (ordOnly_finish _ _)
  intro row hrow hpriv
  have haudit2 : tr = ((game l b A e r).audit evalHash).2 := congrArg Prod.snd haudit.symm
  rw [haudit2] at hrow
  rw [hpk]
  exact auditRowPred_mem hgame row hrow hpriv

attribute [local irreducible] keyFromTape Shrincs.generateKey Oracle.tree Oracle.fxValue Oracle.slLeaf Oracle.slParent Oracle.forsParent Oracle.xmss Oracle.recoverForest Oracle.signLayers Oracle.forsOpen Oracle.slSign Oracle.sfSign Oracle.selection Oracle.hmac Oracle.tweak Oracle.chains Oracle.path Oracle.climb Oracle.forest WotsC.walk WotsC.endpoints in
theorem sl_xmss_node_not_unreleased
    {l : Layout} (hdepth : l.depth = 8) {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    (hgood : goodPriorTape e ds)
    {firstRow : Entry} {pubA : Bytes}
    (hprivPub : ∃ row ∈ tr, ordinary row.phase = false ∧ row.input = pubA)
    (hedge : HonestEdge pk.seed firstRow.input (truncate16 firstRow.output) pubA)
    {site : Site} (hkp : site.keypair < 512) {msg : Node}
    {h j : Nat} (hh : h < Params.xmssHeight)
    (hj : j = site.keypair / 2 ^ h ∨ j = (site.keypair / 2 ^ h) ^^^ 1)
    (hform :
      (h = 0 ∧ ∃ tips : List Node, firstRow.input = paddedSeed pk.seed ++
        statelessAddressBytes site.position (.wotsPk j.toUInt32) ++ tips.flatMap Subtype.val) ∨
      (0 < h ∧ ∃ l0 r0 : Node, firstRow.input = paddedSeed pk.seed ++
        statelessAddressBytes site.position (.xmss h.toUInt32 j.toUInt32) ++ (l0.val ++ r0.val)))
    (hout : letI : HashSemantics := world last
      truncate16 firstRow.output =
        (Oracle.tree (Oracle.slLeaf (query .signing) pk.seed (keyFromTape l e).skSeed site.position)
          (Oracle.slParent (query .signing) pk.seed site.position) h j).read evalHash) :
    letI : HashSemantics := world last
    pubA ∈ inputs evalHash
      (Oracle.xmss (query .verification) pk.seed site msg
        (xmssSign pk.seed (keyFromTape l e).skSeed site msg)) := by
  have hpk0 := sampled_game_public_key run
  letI : HashSemantics := world last
  let k := keyFromTape l e
  have hpk : pk = k.publicKey := hpk0
  have hseedEq : k.publicKey.seed = seedNode (splitSeed e).2.2 := by
    have := joined_public_seed (splitSeed e) l
    rw [join_split_seed] at this; exact this
  have hgoodK : goodSeedConst k.publicKey.seed := hseedEq ▸ hgood.1
  obtain ⟨pubRow, hpubRowMem, hpubRowPriv, hpubRowIn⟩ := hprivPub
  have hspecPub : PrivateRowSpec k (Query.audit evalHash (keyProgram l e)).snd evalHash pubA :=
    hpubRowIn ▸ game_row_spec hdepth run (hpk ▸ hgoodK) pubRow hpubRowMem hpubRowPriv
  have hrootPub : RootOrSelSpec k evalHash pubA :=
    hpubRowIn ▸ game_rootOrSel_spec hdepth run (hpk ▸ hgoodK) pubRow hpubRowMem hpubRowPriv
  have hidxSpec := hpubRowIn ▸ game_xmss_index_lt_512 run (hpk ▸ hgoodK) pubRow hpubRowMem hpubRowPriv
  have hxor1 : ∀ m : Nat, m ^^^ 1 = if m % 2 = 0 then m + 1 else m - 1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
        simp only [Nat.testBit_zero]
        by_cases hm : m % 2 = 0
        · simp [hm, Nat.add_mod]
        · have hm1 : m % 2 = 1 := by omega
          have hsub : (m - 1) % 2 = 0 := by omega
          simp [hm1, hsub]
    | succ k' =>
        have h1 : Nat.testBit 1 (k' + 1) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide))]
          decide
        rw [h1, Bool.xor_false]
        by_cases hm : m % 2 = 0
        · simp only [hm, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
          rw [show (m + 1) / 2 ^ (k' + 1) = m / 2 ^ (k' + 1) by
            rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            rw [show (m + 1) / 2 = m / 2 by omega]]
        · simp only [hm, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
          rw [show (m - 1) / 2 ^ (k' + 1) = m / 2 ^ (k' + 1) by
            rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            rw [show (m - 1) / 2 = m / 2 by omega]]
  have hjLt512 : j < 512 := by
    rcases hj with rfl | rfl
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hkp
    · rw [hxor1]
      have hlt : site.keypair / 2 ^ h < 512 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hkp
      split <;> omega
  have hparOf : ∃ (j' : Nat) (r' : Node), (2 * j').toUInt32 = j.toUInt32 ∧
      pubA = paddedSeed pk.seed ++ statelessAddressBytes site.position (.xmss (h + 1).toUInt32 j'.toUInt32) ++
        ((truncate16 firstRow.output).val ++ r'.val) := by
    have hedgeK : HonestEdge k.publicKey.seed firstRow.input (truncate16 firstRow.output) pubA := by
      simpa only [← hpk] using hedge
    rcases hform with ⟨rfl, tips, hEq⟩ | ⟨hhPos, l0, r0, hEq⟩
    · rw [hpk] at hEq
      rw [hEq] at hedgeK
      rcases honestEdge_of_slAddr hgoodK hedgeK with
        ⟨_, _, hr, _⟩ | ⟨_, _, _, _, hr, _⟩ | ⟨_, _, _, hr, _⟩ |
        ⟨j', r', hr, hchild⟩ | ⟨_, _, _, _, hr, _⟩ | ⟨_, _, hr, _⟩ | ⟨_, _, _, _, _, hr, _⟩ | ⟨_, _, _, hr, _⟩
      · cases hr
      · cases hr
      · cases hr
      · obtain hjj := StatelessRole.wotsPk.inj hr
        exact ⟨j', r', hjj.symm, by rw [← hpk] at hchild; exact hchild⟩
      all_goals cases hr
    · rw [hpk] at hEq
      rw [hEq] at hedgeK
      rcases honestEdge_of_slAddr hgoodK hedgeK with
        ⟨_, _, hr, _⟩ | ⟨_, _, _, _, hr, _⟩ | ⟨_, _, _, hr, _⟩ |
        ⟨_, _, hr, _⟩ | ⟨h', j', r', hh1, hr, hchild⟩ | ⟨_, _, hr, _⟩ | ⟨_, _, _, _, _, hr, _⟩ | ⟨_, _, _, hr, _⟩
      · cases hr
      · cases hr
      · cases hr
      · cases hr
      · obtain ⟨hhEq, hjEq⟩ := StatelessRole.xmss.inj hr
        have hh1Eq : h'.toUInt32 = (h + 1).toUInt32 := by
          have h1 : h'.toUInt32 = (h' - 1).toUInt32 + 1 := by
            apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_add, UInt32.toNat_ofNat', show (1 : UInt32).toNat = 1 from rfl]
            have : h' = (h' - 1) + 1 := by omega
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← this]
          have h2 : (h + 1).toUInt32 = h.toUInt32 + 1 := by
            apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_add, UInt32.toNat_ofNat', show (1 : UInt32).toNat = 1 from rfl]
            rw [Nat.add_mod, show (1 : Nat) % 2 ^ 32 = 1 from by decide]
          rw [h1, ← hhEq, ← h2]
        rw [hh1Eq] at hchild
        exact ⟨j', r', hjEq.symm, by rw [hpk]; exact hchild⟩
      all_goals cases hr
  obtain ⟨j', r', hj'32, hchild⟩ := hparOf
  let j0 := j' % 2 ^ 32
  have hj0Lt32 : j0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hj032 : j0.toUInt32 = j'.toUInt32 := by
    apply UInt32.toNat_inj.mp; simp [j0, UInt32.toNat_ofNat']
  have hchild0 : pubA = paddedSeed k.publicKey.seed ++
      statelessAddressBytes site.position (.xmss (h + 1).toUInt32 j0.toUInt32) ++
      ((truncate16 firstRow.output).val ++ r'.val) := by
    rw [hj032, ← hpk]; exact hchild
  have hj0512 : j0 < 512 := hidxSpec site.position (h + 1) j0 (truncate16 firstRow.output) r' hj0Lt32 (hpk ▸ hchild0)
  have hj2 : 2 * j0 = j := by
    have hnat : (2 * j0).toUInt32 = j.toUInt32 := by
      have hm : (2 * j0).toUInt32 = (2 * j').toUInt32 := by
        apply UInt32.toNat_inj.mp
        simp only [j0, UInt32.toNat_ofNat']
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      exact hm.trans hj'32
    have h1 := congrArg UInt32.toNat hnat
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 * j0 < 2 ^ 32),
      Nat.mod_eq_of_lt (Nat.lt_trans hjLt512 (by decide : 512 < 2 ^ 32))] at h1
    exact h1
  have hh9Lt : h < 9 := hh
  have hr'Eq : r' = (Oracle.tree (Oracle.slLeaf (query .signing) pk.seed k.skSeed site.position)
      (Oracle.slParent (query .signing) pk.seed site.position) h (2 * j0 + 1)).read evalHash := by
    by_cases htop : h + 1 < Params.xmssHeight
    · have hnc : ¬ IsControlOrRootInput k.publicKey.seed pubA := by
        intro hc
        rcases hc with ⟨_, _, _, eq⟩ | ⟨r0, _, hr0, _, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ | ⟨_, _, eq⟩
        · exact ne_grindInput_of_padded_tag rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields, StatefulRole.fields]) (hchild0.symm.trans eq)
        · exact ne_paddedSeed_of_rSeed hgoodK.1 (r := ⟨r0, hr0⟩) (by simpa [List.append_assoc] using (hchild0.symm.trans eq).symm)
        · exact addr_tag_ne_of_padded rfl rfl (by simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]) (hchild0.symm.trans eq)
        · obtain ⟨haddr, _⟩ := addr_eq_extract rfl rfl (hchild0.symm.trans eq)
          obtain ⟨_, hrole⟩ := statelessAddressBytes_injective haddr
          obtain ⟨_, _, hhEq, _⟩ := hrole
          simp only [StatelessRole.fields] at hhEq
          have hh9 := congrArg UInt32.toNat hhEq
          simp only [UInt32.toNat_ofNat', Params.xmssHeight] at hh9
          rw [Nat.mod_eq_of_lt (by omega : h + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by decide : 9 < 2 ^ 32)] at hh9
          have htopNat : h + 1 < 9 := htop
          omega
        · exact addr_tag_ne_of_padded rfl rfl (by simp [addressBytes, statelessAddressBytes, packAddress_tag, StatefulRole.fields, StatelessRole.fields]) (hchild0.symm.trans eq)
      have hpr := (hspecPub hnc).2.2.2.2.2 site.position (h + 1) j0 (truncate16 firstRow.output) r' (Nat.succ_pos _) htop hj0Lt32 hchild0
      simpa only [Nat.add_sub_cancel, hpk] using hpr
    · have htopNat : ¬ (h + 1 < 9) := htop
      have hh9 : h + 1 = Params.xmssHeight := by change h + 1 = 9; omega
      have hhEq8 : h = 8 := by omega
      have hpr := hrootPub.2.1 site.position j0 (truncate16 firstRow.output) r' hj0Lt32 (by rw [← hh9]; exact hchild0)
      simpa only [Params.xmssHeight, Nat.sub_self, show (9 : Nat) - 1 = h by omega, hpk] using hpr
  -- Identify `(site.keypair / 2^h)` with `2 * j0` or `2 * j0 + 1`:
  let auth := Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position) 0 site.keypair Params.xmssHeight
  let leaf := (Oracle.tweak (query .verification) pk.seed site.position (.wotsPk site.keypair.toUInt32)
      (List.flatMap Subtype.val ((WotsC.endpoints (Oracle.slStep (query .verification) pk.seed site) 0 (twDigits msg)
        (twValues pk.seed k.skSeed site 0 (twDigits msg))).read evalHash))).read evalHash
  have hleafEq : leaf = xmssLeaf pk.seed k.skSeed site.position site.keypair := by
    simp only [leaf, Oracle.tweak, Shared.read_map, Shared.read_query, sl_xmss_endpoints_read_eq]
    have hmap : ((List.range 35).map (fun ch =>
        (Oracle.slSecret (query .signing) pk.seed k.skSeed site ch >>= fun v =>
          WotsC.walk (Oracle.slStep (query .signing) pk.seed site ch) 0 v 15).read evalHash)) =
        ((List.range 35).map (fun ch =>
          Id.run (WotsC.walk (chainStep pk.seed site ch) 0 (chainSecret pk.seed k.skSeed site ch) 15))) := by
      apply List.map_congr_left
      intro ch _; simp only [Shared.read_bind]
      have hw : ∀ steps st v0, (WotsC.walk (Oracle.slStep (query .signing) pk.seed site ch) st v0 steps).read evalHash =
          Id.run (WotsC.walk (chainStep pk.seed site ch) st v0 steps) := by
        intro steps; induction steps with
        | zero => intro st v0; simp only [WotsC.walk, Shared.read_pure]; rfl
        | succ m ihm =>
            intro st v0; simp only [WotsC.walk, Shared.read_bind, Id.run]
            have hs : (Oracle.slStep (query .signing) pk.seed site ch st v0).read evalHash =
                (chainStep pk.seed site ch st v0).run := by
              unfold Oracle.slStep Oracle.tweak chainStep; rfl
            rw [hs]; exact ihm (st + 1) _
      have hsec : (Oracle.slSecret (query .signing) pk.seed k.skSeed site ch).read evalHash =
          chainSecret pk.seed k.skSeed site ch := by
        unfold Oracle.slSecret Oracle.tweak chainSecret; rfl
      rw [hsec]; exact hw 15 0 _
    rw [hmap]; rfl
  have hcurVal : Merkle.climb (xmssBranch pk.seed site.position) 0 site.keypair leaf (auth.take h) =
      (Oracle.tree (Oracle.slLeaf (query .signing) pk.seed k.skSeed site.position)
        (Oracle.slParent (query .signing) pk.seed site.position) h (site.keypair / 2 ^ h)).read evalHash := by
    rw [hleafEq, sl_xmss_tree_eq_value]
    simpa only [Nat.zero_add, Merkle.value] using
      merkle_climb_path_take (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position) h Params.xmssHeight 0 site.keypair (by omega)
  have hauthLen : auth.length = Params.xmssHeight := by
    have : ∀ n l' i', (Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position) l' i' n).length = n := by
      intro n; induction n with | zero => simp [Merkle.path] | succ _ ih => intro _ _; simp [Merkle.path, ih]
    exact this ..
  have hauthH : auth[h]'(by rw [hauthLen]; exact hh) =
      (Oracle.tree (Oracle.slLeaf (query .signing) pk.seed k.skSeed site.position)
        (Oracle.slParent (query .signing) pk.seed site.position) h
        (if (site.keypair / 2 ^ h) % 2 = 0 then site.keypair / 2 ^ h + 1 else site.keypair / 2 ^ h - 1)).read evalHash := by
    have := sl_path_getElem pk.seed k.skSeed site.position h Params.xmssHeight 0 site.keypair hh
    simpa only [Nat.zero_add] using this
  have hstep := sl_climb_step_mem pk.seed site.position auth 0 site.keypair leaf h (by rw [hauthLen]; exact hh)
  simp only [Nat.zero_add] at hstep
  have hchildPk : pubA = paddedSeed pk.seed ++
      statelessAddressBytes site.position (.xmss (h + 1).toUInt32 j0.toUInt32) ++
      ((truncate16 firstRow.output).val ++ r'.val) := by
    rw [hpk]; exact hchild0
  have hmemXmss : pubA ∈ inputs evalHash (Oracle.xmss (query .verification) pk.seed site msg (xmssSign pk.seed k.skSeed site msg)) := by
    unfold Oracle.xmss xmssSign
    rw [List.take_left' (by simp [twValues_length, twDigits_length]), List.drop_left' (by simp [twValues_length, twDigits_length])]
    simp only [inputs_bind]
    apply List.mem_append_right; apply List.mem_append_right
    have hpow : site.keypair / 2 ^ (h + 1) = (site.keypair / 2 ^ h) / 2 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have hqXor : (site.keypair / 2 ^ h ^^^ 1) / 2 = (site.keypair / 2 ^ h) / 2 := by
      rw [hxor1]; generalize site.keypair / 2 ^ h = q; split <;> omega
    have hj0Div : j0 = site.keypair / 2 ^ (h + 1) := by
      rw [hpow]
      rcases hj with rfl | rfl
      · omega
      · rw [← hqXor]; omega
    have hjCase : j = site.keypair / 2 ^ h ↔ (site.keypair / 2 ^ h) % 2 = 0 := by
      constructor
      · intro heq; rw [← heq, ← hj2]; omega
      · intro hev
        rcases hj with h0 | h0
        · exact h0
        · rw [hxor1, if_pos hev] at h0; omega
    by_cases hev : (site.keypair / 2 ^ h) % 2 = 0
    · simp only [hev, ↓reduceIte] at hstep hauthH
      have hjEqN : j = site.keypair / 2 ^ h := hjCase.mpr hev
      have hsibEq : site.keypair / 2 ^ h + 1 = 2 * j0 + 1 := by
        rw [hpow] at hj0Div
        generalize site.keypair / 2 ^ h = q at hj0Div hev ⊢
        omega
      rw [hcurVal, ← hjEqN, ← hout, hauthH, hsibEq, ← hr'Eq, ← hj0Div] at hstep
      rw [← hchildPk] at hstep
      exact hstep
    · simp only [hev, ↓reduceIte] at hstep hauthH
      have hneJ : j ≠ site.keypair / 2 ^ h := fun h0 => hev (hjCase.mp h0)
      have hjEqSib : j = site.keypair / 2 ^ h - 1 := by
        rcases hj with h0 | h0
        · exact absurd h0 hneJ
        · rw [hxor1, if_neg hev] at h0; exact h0
      have hcurIdx : site.keypair / 2 ^ h = 2 * j0 + 1 := by
        rw [hpow] at hj0Div
        generalize site.keypair / 2 ^ h = q at hj0Div hev ⊢
        omega
      rw [hcurVal, hcurIdx, ← hr'Eq, hauthH, ← hjEqSib, ← hout, ← hj0Div] at hstep
      rw [← hchildPk] at hstep
      exact hstep
  exact hmemXmss

end Shrincs.Security.ROM.FirstHidden
