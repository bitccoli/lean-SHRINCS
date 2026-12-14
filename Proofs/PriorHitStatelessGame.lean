import Proofs.PriorHitStateless

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Stateless

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512
attribute [local irreducible] WotsC.walk Oracle.tree Oracle.path Oracle.climb

private theorem other_tweak_spec [HashSemantics] (k : StatefulSecretKey)
    (phase : Phase) (p : Position) (role : StatelessRole) (payload : Bytes)
    (htag : (statelessAddressBytes p role)[9]? ≠ some 4) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.tweak (query phase) k.publicKey.seed p role payload) := by
  unfold Oracle.tweak
  exact ⟨fun _ => forsRootsSpec_of_padded_tag k rfl rfl htag, trivial⟩

private theorem slSecret_spec [HashSemantics] (k : StatefulSecretKey)
    (phase : Phase) (s : Site) (c : Nat) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.slSecret (query phase) k.publicKey.seed k.skSeed s c) := by
  unfold Oracle.slSecret
  apply other_tweak_spec
  simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]

private theorem slStep_spec [HashSemantics] (k : StatefulSecretKey)
    (phase : Phase) (s : Site) (c j : Nat) (v : Node) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.slStep (query phase) k.publicKey.seed s c j v) := by
  unfold Oracle.slStep
  apply other_tweak_spec
  simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]

private theorem slParent_spec [HashSemantics] (k : StatefulSecretKey)
    (phase : Phase) (p : Position) (h j : Nat) (l r : Node) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.slParent (query phase) k.publicKey.seed p h j l r) := by
  unfold Oracle.slParent
  apply other_tweak_spec
  simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]

private theorem forsPrf_spec [HashSemantics] (k : StatefulSecretKey)
    (phase : Phase) (s : Site) (j : Nat) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.tweak (query phase) k.publicKey.seed s.position
        (.forsPrf s.keypair.toUInt32 j.toUInt32) k.skSeed.val) := by
  apply other_tweak_spec
  simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]

private theorem forsOpen_spec [HashSemantics] (k : StatefulSecretKey)
    (site : Site) (i : Nat) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed site i) := by
  unfold Oracle.forsOpen
  apply auditRowPred_bind (forsPrf_spec k .signing site i)
  apply auditRowPred_bind
  · exact auditRowPred_path_local
      (fun j => auditRowPred_bind (forsPrf_spec k .signing site j)
        (forsHash_forsRootsSpec k site 0 j _))
      (fun h j l r => forsHash_forsRootsSpec k site h j (l.val ++ r.val))
      Params.forsHeight 0 i
  · trivial

private theorem slLeaf_spec [HashSemantics] (k : StatefulSecretKey)
    (phase : Phase) (p : Position) (i : Nat) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.slLeaf (query phase) k.publicKey.seed k.skSeed p i) := by
  unfold Oracle.slLeaf
  apply auditRowPred_bind
  · apply auditRowPred_mapM_local
    intro c
    apply auditRowPred_bind (slSecret_spec k phase ⟨p, i⟩ c)
    exact auditRowPred_walk_lt
      (fun j v _ => slStep_spec k phase ⟨p, i⟩ c j v)
      0 _ 15 (by omega)
  · apply other_tweak_spec
    simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]

private theorem xmss_spec [HashSemantics] (k : StatefulSecretKey)
    (phase : Phase) (s : Site) (msg : Node) (sig : List Node) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.xmss (query phase) k.publicKey.seed s msg sig) := by
  have hdigit : ∀ d ∈ Stateless.twDigits msg, d ≤ 15 := by
    intro d hd
    unfold Stateless.twDigits at hd
    rcases List.mem_append.mp hd with h1 | h2
    · unfold Stateless.digits at h1
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
      omega
    · unfold Stateless.digits at h2
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
      omega
  unfold Oracle.xmss
  apply auditRowPred_bind
  · exact auditRowPred_endpoints_le
      (fun c j v _ => slStep_spec k phase s c j v)
      0 (Stateless.twDigits msg) (sig.take 35) hdigit
  · apply auditRowPred_bind
    · apply other_tweak_spec
      simp [statelessAddressBytes, packAddress_tag, StatelessRole.fields]
    · exact auditRowPred_climb_local
        (fun h j l r => slParent_spec k phase s.position h j l r)
        (sig.drop 35) 0 s.keypair _

private theorem signLayers_spec [HashSemantics] (k : StatefulSecretKey) :
    ∀ (msg : Node) (sites : List Site),
      AuditRowPred evalHash (fun _ => ForsRootsSpec k)
        (Oracle.signLayers (query .signing) k.publicKey.seed k.skSeed msg sites)
  | _, [] => trivial
  | msg, s :: ss => by
      have hdigit : ∀ d ∈ Stateless.twDigits msg, d ≤ 15 := by
        intro d hd
        unfold Stateless.twDigits at hd
        rcases List.mem_append.mp hd with h1 | h2
        · unfold Stateless.digits at h1
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
          omega
        · unfold Stateless.digits at h2
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
          omega
      simp only [Oracle.signLayers]
      apply auditRowPred_bind
      · exact auditRowPred_chains_le
          (fun c => slSecret_spec k .signing s c)
          (fun c j v _ => slStep_spec k .signing s c j v)
          0 (Stateless.twDigits msg) hdigit
      · apply auditRowPred_bind
        · exact auditRowPred_path_local
            (fun i => slLeaf_spec k .signing s.position i)
            (fun h j l r => slParent_spec k .signing s.position h j l r)
            Params.xmssHeight 0 s.keypair
        · apply auditRowPred_bind (xmss_spec k .signing s msg _)
          apply auditRowPred_bind (signLayers_spec k _ ss)
          trivial

private theorem hmac_spec [HashSemantics] (k : StatefulSecretKey)
    (phase : Phase) (prf : Node) (pad : UInt8) (msg : Bytes)
    (hp : pad = 0 ∨ pad = 255) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.hmac (query phase) (prf.val ++ List.replicate 48 pad) msg) := by
  have hx : ∀ xorByte : UInt8, xorByte = 0x36 ∨ xorByte = 0x5c →
      pad ^^^ xorByte ≠ 0 := by
    intro x hx
    rcases hp with rfl | rfl <;> rcases hx with rfl | rfl <;> decide
  unfold Oracle.hmac
  apply auditRowPred_bind
  · exact ⟨fun _ => forsRootsSpec_of_hmac k prf pad 0x36 _ (hx _ (Or.inl rfl)), trivial⟩
  · exact ⟨fun _ => forsRootsSpec_of_hmac k prf pad 0x5c _ (hx _ (Or.inr rfl)), trivial⟩

private theorem selection_spec [HashSemantics] (k : StatefulSecretKey)
    (phase : Phase) (r : Node) (f : Bytes)
    (hgood : goodSeedConst k.publicKey.seed) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.selection (query phase) k.publicKey r f) := by
  unfold Oracle.selection
  apply auditRowPred_bind
  · exact ⟨fun _ => by simpa only [List.append_assoc] using
      forsRootsSpec_of_rSeed k r (k.publicKey.slRoot.val ++ f) hgood.1, trivial⟩
  · let inner := (query phase (r.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ f)).read evalHash
    have hroot : ForsRootsSpec k
        (r.val ++ k.publicKey.seed.val ++ (inner.val ++ [0, 0, 0, 0])) :=
      forsRootsSpec_of_rSeed k r (inner.val ++ [0, 0, 0, 0]) hgood.1
    exact ⟨fun _ => by simpa [inner, Shared.read_query, List.append_assoc] using hroot, trivial⟩

private theorem recoverForest_honest_spec [HashSemantics]
    (k : StatefulSecretKey) (d : Digest) (sel : Selection)
    (hsel : sel = selectDigest d) (fs : List (List Node))
    (hfs : fs = (sel.indices.mapM
      (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed sel.bottom)).read evalHash) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.recoverForest (query .signing) k.publicKey.seed sel fs.flatten) := by
  subst sel
  exact recoverForest_of_honest_openings k d fs hfs

attribute [local irreducible] Oracle.forsOpen Oracle.recoverForest Oracle.forest Oracle.signLayers Oracle.hmac Oracle.selection in
theorem slSign_forsRoots_spec [HashSemantics] (k : StatefulSecretKey)
    (f : Bytes) (rand : Option Node)
    (hgood : goodSeedConst k.publicKey.seed) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.slSign (query .signing) k f rand) := by
  unfold Oracle.slSign
  apply auditRowPred_bind (hmac_spec k .signing k.skPrf 0 _ (Or.inl rfl))
  let r := (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 0)
    ((rand.getD k.publicKey.seed).val ++ f)).read evalHash
  apply auditRowPred_bind (selection_spec k .signing r f hgood)
  let sel := (Oracle.selection (query .signing) k.publicKey r f).read evalHash
  apply auditRowPred_bind (auditRowPred_mapM_local (forsOpen_spec k sel.bottom) sel.indices)
  let fs := (sel.indices.mapM
    (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed sel.bottom)).read evalHash
  have hsel : ∃ d : Digest, sel = selectDigest d := by
    unfold sel Oracle.selection
    simp only [Shared.read_bind, Shared.read_map, Shared.read_query]
    exact ⟨_, rfl⟩
  obtain ⟨d, hd⟩ := hsel
  apply auditRowPred_bind (recoverForest_honest_spec k d sel hd fs rfl)
  apply auditRowPred_bind (signLayers_spec k _ sel.sites)
  trivial

private theorem sfSecret_spec [HashSemantics] (k : StatefulSecretKey)
    (phase : Phase) (p : Position) (c : Nat) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.sfSecret (query phase) k p c) := by
  unfold Oracle.sfSecret
  exact ⟨fun _ => forsRootsSpec_of_padded_tag k rfl rfl
    (by simp [addressBytes, packAddress_tag, StatefulRole.fields]), trivial⟩

private theorem sfStep_spec [HashSemantics] (k : StatefulSecretKey)
    (phase : Phase) (p : Position) (c j : Nat) (v : Node) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.sfStep (query phase) k.publicKey.seed p c j v) := by
  unfold Oracle.sfStep chainHash
  exact ⟨fun _ => forsRootsSpec_of_padded_tag k rfl rfl
    (by simp [addressBytes, packAddress_tag, StatefulRole.fields]), trivial⟩

private theorem sfParent_spec [HashSemantics] (k : StatefulSecretKey)
    (phase : Phase) (p : Position) (l r : Node) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (parentHash (query phase) k.publicKey.seed p l r) := by
  unfold parentHash
  exact ⟨fun _ => forsRootsSpec_of_padded_tag k rfl rfl
    (by simp [addressBytes, packAddress_tag, StatefulRole.fields]), trivial⟩

private theorem sfLeaf_spec [HashSemantics] (k : StatefulSecretKey)
    (phase : Phase) (loc : Location) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.sfLeaf (query phase) k loc) := by
  unfold Oracle.sfLeaf
  apply auditRowPred_bind
  · apply auditRowPred_mapM_local
    intro c
    apply auditRowPred_bind (sfSecret_spec k phase loc.position c)
    exact auditRowPred_walk_lt
      (fun j v _ => sfStep_spec k phase loc.position c j v)
      0 _ 15 (by omega)
  · exact ⟨fun _ => forsRootsSpec_of_padded_tag k rfl rfl
      (by simp [addressBytes, packAddress_tag, StatefulRole.fields]), trivial⟩

private theorem fxValue_spec [HashSemantics] (k : StatefulSecretKey)
    (phase : Phase) : ∀ (n : Nat) (loc : Location),
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.fxValue (query phase) k loc n)
  | 0, loc => sfLeaf_spec k phase loc
  | n + 1, loc => by
      simp only [Oracle.fxValue]
      split
      · exact sfLeaf_spec k phase loc
      · apply auditRowPred_bind (fxValue_spec k phase n (Fxmss.child loc 0))
        apply auditRowPred_bind (fxValue_spec k phase n (Fxmss.child loc 1))
        exact sfParent_spec k phase loc.position _ _

private theorem fxValue_congr_roots_local (phase : Phase)
    (k₁ k₂ : StatefulSecretKey)
    (hsk : k₁.skSeed = k₂.skSeed)
    (hlayout : k₁.layout = k₂.layout)
    (hseed : k₁.publicKey.seed = k₂.publicKey.seed) :
    ∀ (n : Nat) (loc : Location),
      Oracle.fxValue (query phase) k₁ loc n =
        Oracle.fxValue (query phase) k₂ loc n
  | 0, loc => by
      simp only [Oracle.fxValue, Oracle.sfLeaf, Oracle.sfSecret, hsk, hlayout, hseed]
  | n + 1, loc => by
      simp only [Oracle.fxValue, hlayout]
      split
      · exact fxValue_congr_roots_local phase k₁ k₂ hsk hlayout hseed 0 loc
      · simp only [parentHash, hseed,
          fxValue_congr_roots_local phase k₁ k₂ hsk hlayout hseed n
            (Fxmss.child loc 0),
          fxValue_congr_roots_local phase k₁ k₂ hsk hlayout hseed n
            (Fxmss.child loc 1)]

theorem keyProgram_forsRoots_spec [HashSemantics]
    (l : Layout) (e : Fin (2^384)) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec (keyFromTape l e))
      (keyProgram l e) := by
  let k := keyFromTape l e
  have hseed : k.publicKey.seed = ⟨beBytes 16 e.val, beBytes_length 16 e.val⟩ := by
    unfold k keyFromTape Shrincs.generateKey
    rfl
  have hsk : k.skSeed = ⟨beBytes 16 (e.val / 2^256), beBytes_length 16 _⟩ := by
    unfold k keyFromTape Shrincs.generateKey
    rfl
  have hlay : k.layout = l := by
    unfold k keyFromTape Shrincs.generateKey
    rfl
  unfold keyProgram Oracle.generateKey
  apply auditRowPred_bind
  · have hsl := auditRowPred_tree_local
      (slLeaf_spec k .keygen ⟨4, 0⟩)
      (slParent_spec k .keygen ⟨4, 0⟩) Params.xmssHeight 0
    rwa [hseed, hsk] at hsl
  · apply auditRowPred_bind
    · let base : StatefulSecretKey :=
        ⟨⟨beBytes 16 (e.val / 2^256), beBytes_length 16 _⟩,
         ⟨beBytes 16 (e.val / 2^128), beBytes_length 16 _⟩, l,
         ⟨⟨beBytes 16 e.val, beBytes_length 16 _⟩,
          (Oracle.tree
            (Oracle.slLeaf (query .keygen) ⟨beBytes 16 e.val, beBytes_length 16 _⟩
              ⟨beBytes 16 (e.val / 2^256), beBytes_length 16 _⟩ ⟨4,0⟩)
            (Oracle.slParent (query .keygen) ⟨beBytes 16 e.val, beBytes_length 16 _⟩ ⟨4,0⟩)
            Params.xmssHeight 0).read evalHash,
          ⟨beBytes 16 e.val, beBytes_length 16 _⟩⟩⟩
      have heq : Oracle.fxValue (query .keygen) base Fxmss.root l.depth =
          Oracle.fxValue (query .keygen) k Fxmss.root l.depth := by
        apply fxValue_congr_roots_local
        · exact hsk.symm
        · exact hlay.symm
        · exact hseed.symm
      change AuditRowPred evalHash (fun _ => ForsRootsSpec k)
        (Oracle.fxValue (query .keygen) base Fxmss.root l.depth)
      rw [heq]
      exact fxValue_spec k .keygen l.depth Fxmss.root
    · trivial

private theorem grindInput_spec [HashSemantics] (k : StatefulSecretKey)
    (p : Position) (m : Digest) (c : UInt16) :
    ForsRootsSpec k (grindInput k.publicKey.seed p m c) := by
  let addr := (addressBytes p .grind).take 10 ++ m.val.take 12
  let pl := m.val.drop 12 ++ List.replicate 8 (0 : UInt8) ++
    [(c >>> 8).toUInt8, c.toUInt8]
  have heq : grindInput k.publicKey.seed p m c =
      paddedSeed k.publicKey.seed ++ addr ++ pl := by
    simp only [grindInput, addr, pl, List.append_assoc]
    simp only [← List.append_assoc, List.take_append_drop]
  have hlen : addr.length = 22 := by
    simp [addr, List.length_take, m.property]
  have htag : addr[9]? ≠ some 4 := by
    unfold addr
    rw [List.getElem?_append_left (by simp)]
    rw [List.getElem?_take]
    simp [addressBytes, packAddress_tag, StatefulRole.fields]
  exact forsRootsSpec_of_padded_tag k heq hlen htag

private theorem grind_spec [HashSemantics] (k : StatefulSecretKey)
    (p : Position) (m : Digest) : ∀ (start n : Nat),
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.grind
        (fun j => wotsDigits <$> grindHash (query .signing) k.publicKey.seed p m j)
        start n)
  | _, 0 => trivial
  | start, n + 1 => by
      simp only [Oracle.grind]
      apply auditRowPred_bind
      · unfold grindHash
        exact ⟨fun _ => grindInput_spec k p m start.toUInt16, trivial⟩
      · split
        · trivial
        · exact grind_spec k p m (start + 1) n

private theorem fxOpening_spec [HashSemantics] (k : StatefulSecretKey)
    (target : Location) : ∀ (n : Nat) (p : Location),
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.fxOpening (query .signing) k target p n)
  | 0, _ => trivial
  | n + 1, p => by
      simp only [Oracle.fxOpening]
      split
      · trivial
      · apply auditRowPred_bind (fxOpening_spec k target n _)
        cases (Oracle.fxOpening (query .signing) k target
          (Fxmss.child p (target.index.testBit (target.depth - (p.depth + 1))).toNat) n).read evalHash with
        | none => trivial
        | some _ =>
            apply auditRowPred_bind (fxValue_spec k .signing n _)
            trivial

private theorem messageHash_spec [HashSemantics] (k : StatefulSecretKey)
    (r : Node) (p : Position) (f : Bytes)
    (hgood : goodSeedConst k.publicKey.seed) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (messageHash (query .signing) r k.publicKey.seed k.publicKey.sfRoot p f) := by
  unfold messageHash
  apply auditRowPred_bind
  · exact ⟨fun _ => by simpa only [List.append_assoc] using
      forsRootsSpec_of_rSeed k r (k.publicKey.sfRoot.val ++ p.bytes ++ f) hgood.1,
      trivial⟩
  · let inner := (query .signing (r.val ++ k.publicKey.seed.val ++
      k.publicKey.sfRoot.val ++ p.bytes ++ f)).read evalHash
    have hroot : ForsRootsSpec k
        (r.val ++ k.publicKey.seed.val ++ (inner.val ++ p.bytes)) :=
      forsRootsSpec_of_rSeed k r (inner.val ++ p.bytes) hgood.1
    exact ⟨fun _ => by simpa [inner, Shared.read_query, List.append_assoc] using hroot,
      trivial⟩

attribute [local irreducible] Oracle.grind Oracle.fxOpening Oracle.fxValue Oracle.sfLeaf Oracle.chains Oracle.hmac in
theorem sfSign_forsRoots_spec [HashSemantics] (k : StatefulSecretKey)
    (loc : Location) (f : Bytes)
    (hgood : goodSeedConst k.publicKey.seed) :
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (Oracle.sfSign (query .signing) k loc f) := by
  unfold Oracle.sfSign
  apply auditRowPred_bind (hmac_spec k .signing k.skPrf 255 _ (Or.inr rfl))
  let r := (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255)
    (k.publicKey.seed.val ++ loc.position.bytes ++ f)).read evalHash
  apply auditRowPred_bind (messageHash_spec k r loc.position f hgood)
  let dig := (messageHash (query .signing) r k.publicKey.seed
    k.publicKey.sfRoot loc.position f).read evalHash
  apply auditRowPred_bind (grind_spec k loc.position dig 0 65536)
  cases hg : (Oracle.grind (fun j => wotsDigits <$> grindHash (query .signing)
    k.publicKey.seed loc.position dig j) 0 65536).read evalHash with
  | none => trivial
  | some pair =>
      rcases pair with ⟨c, ds⟩
      apply auditRowPred_bind (fxOpening_spec k loc k.layout.depth Fxmss.root)
      cases (Oracle.fxOpening (query .signing) k loc Fxmss.root k.layout.depth).read evalHash with
      | none => trivial
      | some _ =>
          have hdsLe : ∀ d ∈ ds, d ≤ 15 := by
            have hgr : WotsC.grind (@WotsC.digitsAt ⟨evalHash⟩
                k.publicKey.seed loc.position dig) 0 65536 = some (c, ds) := by
              rw [← oracle_grind_read_eq evalHash k.publicKey.seed loc.position dig 65536 0]
              exact hg
            exact (WotsC.digit_facts (WotsC.grind_sound hgr)).2.2
          apply auditRowPred_bind
          · exact auditRowPred_chains_le
              (sfSecret_spec k .signing loc.position)
              (fun ch j v _ => sfStep_spec k .signing loc.position ch j v)
              0 ds hdsLe
          · trivial

attribute [local irreducible] Oracle.fxValue Oracle.sfSign Oracle.slSign Oracle.hmac Oracle.selection in
private theorem interact_forsRoots_spec [HashSemantics]
    (k : StatefulSecretKey) (hgood : goodSeedConst k.publicKey.seed)
    (b : Budget) : ∀ (fuel : Nat) (t : Transcript) (prog : Program),
    AuditRowPred evalHash (fun _ => ForsRootsSpec k)
      (interact k b fuel t prog)
  | 0, _, _ => trivial
  | n + 1, t, .finish x => by
      simp only [interact]
      exact auditRowPred_bind
        (auditRowPred_of_ordOnly
          (ordOnly_verify x.message x.signature x.context k.publicKey.bytes))
        trivial
  | n + 1, t, .hash bs next => by
      simp only [interact]
      split
      · trivial
      · exact ⟨fun h => by simp [ordinary] at h,
          interact_forsRoots_spec k hgood b n _ _⟩
  | n + 1, t, .sign req next => by
      simp only [interact]
      have hsign : ∀ (counter : Option UInt64),
          AuditRowPred evalHash (fun _ => ForsRootsSpec k)
            (Oracle.sign (query .signing) req.message req.context k
              counter req.randomness) := by
        intro counter
        unfold Oracle.sign
        split
        · trivial
        · cases counter.bind (fun q => k.layout.select q.toNat) with
          | some loc =>
              cases boundMessage req.context k.publicKey.slRoot req.message with
              | error _ => trivial
              | ok f => exact sfSign_forsRoots_spec k loc f hgood
          | none =>
              cases boundMessage req.context k.publicKey.sfRoot req.message with
              | error _ => trivial
              | ok f =>
                  apply auditRowPred_bind (slSign_forsRoots_spec k f req.randomness hgood)
                  trivial
      rcases req.reserve with _ | _ <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> split
      · trivial
      · exact auditRowPred_bind (hsign _)
          (interact_forsRoots_spec k hgood b n _ _)
      · trivial
      · exact auditRowPred_bind (hsign _)
          (interact_forsRoots_spec k hgood b n _ _)

attribute [local irreducible] Oracle.fxValue Oracle.slLeaf Oracle.sfSign Oracle.slSign Oracle.hmac Oracle.selection in
theorem game_forsRoots_exact {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ =
      some ((pk, some (t, x, true)), tr, last))
    (hgood : goodSeedConst pk.seed) :
    letI : HashSemantics := world last
    ∀ row ∈ tr, ordinary row.phase = false →
      ForsRootsSpec (keyFromTape l e) row.input := by
  have hpk0 := sampled_game_public_key run
  letI : HashSemantics := world last
  have hpk : pk = (keyFromTape l e).publicKey := hpk0
  have hgoodK : goodSeedConst (keyFromTape l e).publicKey.seed := hpk ▸ hgood
  have haudit := audit_of_sample run evalHash (fun row hrow => by
    change (last.answers.lookup row.input).getD _ = row.output
    rw [(sample_lookup run).1 row hrow]
    rfl)
  have hgame : AuditRowPred evalHash (fun _ => ForsRootsSpec (keyFromTape l e))
      (game l b A e r) := by
    unfold game
    apply auditRowPred_bind (keyProgram_forsRoots_spec l e)
    have hkeyEq : (keyProgram l e).read evalHash = keyFromTape l e := by
      unfold keyProgram keyFromTape
      rw [read_generateKey, Oracle.generateKey_sha256]
    rw [hkeyEq]
    apply auditRowPred_bind
    · exact interact_forsRoots_spec (keyFromTape l e) hgoodK b
        (b.stateful + b.stateless + b.hash + 1) {}
        (A r (keyFromTape l e).publicKey.bytes)
    · exact auditRowPred_of_ordOnly (ordOnly_finish _ _)
  intro row hrow hpriv
  have haudit2 : tr = ((game l b A e r).audit evalHash).2 :=
    congrArg Prod.snd haudit.symm
  rw [haudit2] at hrow
  exact auditRowPred_mem hgame row hrow hpriv

/-- A concrete private FORS-roots row in the sampled game carries the fixed
    ten-root payload for its decoded site. -/
theorem sampled_forsRoots_payload_exact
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
      statelessAddressBytes site.position (.forsRoots site.keypair.toUInt32) ++ payload) :
    letI : HashSemantics := world last
    payload = (canonicalForsRoots pk.seed (keyFromTape l e).skSeed site).flatMap Subtype.val := by
  letI : HashSemantics := world last
  have hpk := sampled_game_public_key run
  have hspec := game_forsRoots_exact run hgood row hrow hpriv
  rw [hpk] at heq ⊢
  exact hspec site payload hsite heq

end Shrincs.Security.ROM.FirstHidden
