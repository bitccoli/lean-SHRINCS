import Proofs.SeedPrivateInterpreter

namespace Shrincs.Security.ROM.FirstHidden
open Shared Stateless

set_option maxHeartbeats 1000000

theorem Query.SwapRel.path
    {swap : Bytes → Bytes}
    (leafL leafR : Nat → Query Node)
    (parentL parentR : Nat → Nat → Node → Node → Query Node)
    (leafRel : ∀ i, SwapRel swap Eq (leafL i) (leafR i))
    (parentRel : ∀ h i l r,
      SwapRel swap Eq (parentL h i l r) (parentR h i l r))
    (level index count : Nat) :
    SwapRel swap Eq
      (Oracle.path leafL parentL level index count)
      (Oracle.path leafR parentR level index count) := by
  induction count generalizing level index with
  | zero => exact .done _ _ rfl
  | succ n ih =>
      change SwapRel swap Eq
        (Oracle.tree leafL parentL level
          (if index % 2 = 0 then index+1 else index-1) >>= fun v =>
          Oracle.path leafL parentL (level+1) (index/2) n >>= fun rest =>
          pure (v::rest))
        (Oracle.tree leafR parentR level
          (if index % 2 = 0 then index+1 else index-1) >>= fun v =>
          Oracle.path leafR parentR (level+1) (index/2) n >>= fun rest =>
          pure (v::rest))
      apply (Query.SwapRel.tree leafL leafR parentL parentR leafRel
        parentRel level _).bind
      intro vL vR sameV
      subst vR
      apply (ih (level+1) (index/2)).bind
      intro restL restR sameRest
      subst restR
      exact .done _ _ rfl

theorem Query.SwapRel.climb
    {swap : Bytes → Bytes}
    (parentL parentR : Nat → Nat → Node → Node → Query Node)
    (parentRel : ∀ h i l r,
      SwapRel swap Eq (parentL h i l r) (parentR h i l r))
    (height index : Nat) (value : Node) (path : List Node) :
    SwapRel swap Eq
      (Oracle.climb parentL height index value path)
      (Oracle.climb parentR height index value path) := by
  induction path generalizing height index value with
  | nil => exact .done _ _ rfl
  | cons sibling rest ih =>
      by_cases even : index % 2 = 0
      · simp only [Oracle.climb,even,ite_true]
        apply (parentRel (height+1) (index/2) value sibling).bind
        intro nextL nextR same
        subst nextR
        exact ih (height+1) (index/2) nextL
      · simp only [Oracle.climb,even,ite_false]
        apply (parentRel (height+1) (index/2) sibling value).bind
        intro nextL nextR same
        subst nextR
        exact ih (height+1) (index/2) nextL

theorem Query.SwapRel.endpoints
    {swap : Bytes → Bytes}
    (stepL stepR : Nat → Nat → Node → Query Node)
    (stepRel : ∀ c j v, SwapRel swap Eq (stepL c j v) (stepR c j v))
    (chain : Nat) (digits : List Nat) (values : List Node) :
    SwapRel swap Eq
      (WotsC.endpoints stepL chain digits values)
      (WotsC.endpoints stepR chain digits values) := by
  induction digits generalizing chain values with
  | nil => cases values <;> exact .done _ _ rfl
  | cons digit ds ih =>
      cases values with
      | nil => exact .done _ _ rfl
      | cons value vs =>
          change SwapRel swap Eq
            (WotsC.walk (stepL chain) digit value (WotsC.remaining digit) >>=
              fun tip => WotsC.endpoints stepL (chain+1) ds vs >>= fun rest =>
                pure (tip::rest))
            (WotsC.walk (stepR chain) digit value (WotsC.remaining digit) >>=
              fun tip => WotsC.endpoints stepR (chain+1) ds vs >>= fun rest =>
                pure (tip::rest))
          apply (Query.SwapRel.walk (stepL chain) (stepR chain)
            (stepRel chain) digit value _).bind
          intro tipL tipR sameTip
          subst tipR
          apply (ih (chain+1) vs).bind
          intro restL restR sameRest
          subst restR
          exact .done _ _ rfl

theorem Query.SwapRel.forsSecret
    (role : Phase) (seed skL skR prfR : Node)
    (site : Stateless.Site) (index : Nat) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.tweak (query role) seed site.position
        (.forsPrf site.keypair.toUInt32 index.toUInt32) skL.val)
      (Oracle.tweak (query role) seed site.position
        (.forsPrf site.keypair.toUInt32 index.toUInt32) skR.val) := by
  change SwapRel (swapSecret skR prfR) Eq
    (truncate16 <$> query role (paddedSeed seed ++
      statelessAddressBytes site.position
        (.forsPrf site.keypair.toUInt32 index.toUInt32) ++ skL.val))
    (truncate16 <$> query role (paddedSeed seed ++
      statelessAddressBytes site.position
        (.forsPrf site.keypair.toUInt32 index.toUInt32) ++ skR.val))
  apply Query.SwapRel.hash_trunc
  symm
  exact swapSecret_prf seed skL skR prfR site.position _
    (Or.inr (Or.inl rfl))

theorem Query.SwapRel.forsHash
    (role : Phase) (seed skR prfR : Node)
    (site : Stateless.Site) (height index : Nat) (payload : Bytes) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.forsHash (query role) seed site height index payload)
      (Oracle.forsHash (query role) seed site height index payload) := by
  let a := paddedSeed seed ++ statelessAddressBytes site.position
    (.forsTree site.keypair.toUInt32 height.toUInt32 index.toUInt32) ++ payload
  change SwapRel (swapSecret skR prfR) Eq
    (truncate16 <$> query role a) (truncate16 <$> query role a)
  exact Query.SwapRel.hash_trunc _ role a a
    (swapSecret_of_not_seed_bearing skR prfR a
      (addressed_nonprf_not_seed_bearing seed site.position _ payload
        (by simp [StatelessRole.fields])
        (by simp [StatelessRole.fields])
        (by simp [StatelessRole.fields]))).symm

theorem Query.SwapRel.forsParent
    (role : Phase) (seed skR prfR : Node)
    (site : Stateless.Site) (height index : Nat) (left right : Node) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.forsParent (query role) seed site height index left right)
      (Oracle.forsParent (query role) seed site height index left right) :=
  Query.SwapRel.forsHash role seed skR prfR site height index
    (left.val ++ right.val)

theorem Query.SwapRel.forsOpen
    (role : Phase) (seed skL skR prfR : Node)
    (site : Stateless.Site) (index : Nat) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.forsOpen (query role) seed skL site index)
      (Oracle.forsOpen (query role) seed skR site index) := by
  let secretL : Nat → Query Node := fun j =>
    Oracle.tweak (query role) seed site.position
      (.forsPrf site.keypair.toUInt32 j.toUInt32) skL.val
  let secretR : Nat → Query Node := fun j =>
    Oracle.tweak (query role) seed site.position
      (.forsPrf site.keypair.toUInt32 j.toUInt32) skR.val
  have secretRel (j) : SwapRel (swapSecret skR prfR) Eq
      (secretL j) (secretR j) :=
    Query.SwapRel.forsSecret role seed skL skR prfR site j
  let leafL : Nat → Query Node := fun j =>
    secretL j >>= fun v =>
      Oracle.forsHash (query role) seed site 0 j v.val
  let leafR : Nat → Query Node := fun j =>
    secretR j >>= fun v =>
      Oracle.forsHash (query role) seed site 0 j v.val
  have leafRel (j) : SwapRel (swapSecret skR prfR) Eq
      (leafL j) (leafR j) := by
    apply (secretRel j).bind
    intro vL vR same
    subst vR
    exact Query.SwapRel.forsHash role seed skR prfR site 0 j vL.val
  let parent := Oracle.forsParent (query role) seed site
  have parentRel (h i : Nat) (l r : Node) :
      SwapRel (swapSecret skR prfR) Eq
        (parent h i l r) (parent h i l r) :=
    Query.SwapRel.forsParent role seed skR prfR site h i l r
  have opening := Query.SwapRel.path leafL leafR parent parent
    leafRel parentRel 0 index Params.forsHeight
  change SwapRel (swapSecret skR prfR) Eq
    (secretL index >>= fun v =>
      Oracle.path leafL parent 0 index Params.forsHeight >>= fun auth =>
        pure (v::auth))
    (secretR index >>= fun v =>
      Oracle.path leafR parent 0 index Params.forsHeight >>= fun auth =>
        pure (v::auth))
  apply (secretRel index).bind
  intro vL vR same
  subst vR
  apply opening.bind
  intro authL authR sameAuth
  subst authR
  exact .done _ _ rfl

theorem Query.SwapRel.selection
    (skR prfR : Node) (pk : StatefulPublicKey)
    (r : Node) (framed : Bytes)
    (framing : framed[0]? = some 0)
    (nonzero : pk.seed.val ≠ List.replicate 16 0) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.selection (query .signing) pk r framed)
      (Oracle.selection (query .signing) pk r framed) := by
  let inner := r.val ++ pk.seed.val ++ pk.slRoot.val ++ framed
  let outer := fun (d : Digest) =>
    r.val ++ pk.seed.val ++ d.val ++ [0,0,0,0]
  change SwapRel (swapSecret skR prfR) Eq
    (Query.ask .signing inner (fun d =>
      selectDigest <$> query .signing (outer d)))
    (Query.ask .signing inner (fun d =>
      selectDigest <$> query .signing (outer d)))
  apply Query.SwapRel.ask
  · exact (swapSecret_of_not_seed_bearing skR prfR inner
      (selection_inner_not_seed_bearing r pk.seed pk.slRoot framed
        framing nonzero)).symm
  · intro d
    apply Query.SwapRel.ask
    · exact (swapSecret_of_not_seed_bearing skR prfR (outer d)
        (selection_outer_not_seed_bearing r pk.seed d)).symm
    · intro reply
      exact .done _ _ rfl

theorem Query.SwapRel.forest
    (role : Phase) (seed skR prfR : Node)
    (site : Stateless.Site) (indices : List Nat) (values : List Node) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.forest (query role) seed site indices values)
      (Oracle.forest (query role) seed site indices values) := by
  induction indices generalizing values with
  | nil => cases values <;> exact .done _ _ rfl
  | cons i is ih =>
      cases values with
      | nil => exact .done _ _ rfl
      | cons v vs =>
          change SwapRel (swapSecret skR prfR) Eq
            (Oracle.forsHash (query role) seed site 0 i v.val >>= fun leaf =>
              Oracle.climb (Oracle.forsParent (query role) seed site)
                0 i leaf (vs.take Params.forsHeight) >>= fun root =>
              Oracle.forest (query role) seed site is
                (vs.drop Params.forsHeight) >>= fun rest =>
                pure (root::rest))
            (Oracle.forsHash (query role) seed site 0 i v.val >>= fun leaf =>
              Oracle.climb (Oracle.forsParent (query role) seed site)
                0 i leaf (vs.take Params.forsHeight) >>= fun root =>
              Oracle.forest (query role) seed site is
                (vs.drop Params.forsHeight) >>= fun rest =>
                pure (root::rest))
          apply (Query.SwapRel.forsHash role seed skR prfR site 0 i v.val).bind
          intro leafL leafR sameLeaf
          subst leafR
          apply (Query.SwapRel.climb
            (Oracle.forsParent (query role) seed site)
            (Oracle.forsParent (query role) seed site)
            (fun h j l r => Query.SwapRel.forsParent role seed skR prfR
              site h j l r) 0 i leafL (vs.take Params.forsHeight)).bind
          intro rootL rootR sameRoot
          subst rootR
          apply (ih (vs.drop Params.forsHeight)).bind
          intro restL restR sameRest
          subst restR
          exact .done _ _ rfl

theorem Query.SwapRel.recoverForest
    (role : Phase) (seed skR prfR : Node)
    (sel : Stateless.Selection) (signature : List Node) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.recoverForest (query role) seed sel signature)
      (Oracle.recoverForest (query role) seed sel signature) := by
  have forest := Query.SwapRel.forest role seed skR prfR
    sel.bottom sel.indices signature
  change SwapRel (swapSecret skR prfR) Eq
    (Oracle.forest (query role) seed sel.bottom sel.indices signature >>=
      fun roots => Oracle.tweak (query role) seed sel.bottom.position
        (.forsRoots sel.bottom.keypair.toUInt32)
        (roots.flatMap Subtype.val))
    (Oracle.forest (query role) seed sel.bottom sel.indices signature >>=
      fun roots => Oracle.tweak (query role) seed sel.bottom.position
        (.forsRoots sel.bottom.keypair.toUInt32)
        (roots.flatMap Subtype.val))
  apply forest.bind
  intro rootsL rootsR same
  subst rootsR
  let a := paddedSeed seed ++ statelessAddressBytes sel.bottom.position
    (.forsRoots sel.bottom.keypair.toUInt32) ++ rootsL.flatMap Subtype.val
  change SwapRel (swapSecret skR prfR) Eq
    (truncate16 <$> query role a) (truncate16 <$> query role a)
  exact Query.SwapRel.hash_trunc _ role a a
    (swapSecret_of_not_seed_bearing skR prfR a
      (addressed_nonprf_not_seed_bearing seed sel.bottom.position _ _
        (by simp [StatelessRole.fields])
        (by simp [StatelessRole.fields])
        (by simp [StatelessRole.fields]))).symm

theorem Query.SwapRel.xmss
    (role : Phase) (seed skR prfR : Node)
    (site : Stateless.Site) (message : Node) (sig : List Node) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.xmss (query role) seed site message sig)
      (Oracle.xmss (query role) seed site message sig) := by
  have endpoint := Query.SwapRel.endpoints
    (Oracle.slStep (query role) seed site)
    (Oracle.slStep (query role) seed site)
    (fun c j v => Query.SwapRel.slStep role skR prfR seed site c j v)
    0 (twDigits message) (sig.take 35)
  change SwapRel (swapSecret skR prfR) Eq
    (WotsC.endpoints (Oracle.slStep (query role) seed site) 0
      (twDigits message) (sig.take 35) >>= fun tips =>
        Oracle.tweak (query role) seed site.position
          (.wotsPk site.keypair.toUInt32) (tips.flatMap Subtype.val) >>=
          fun leaf => Oracle.climb (Oracle.slParent (query role) seed site.position)
            0 site.keypair leaf (sig.drop 35))
    (WotsC.endpoints (Oracle.slStep (query role) seed site) 0
      (twDigits message) (sig.take 35) >>= fun tips =>
        Oracle.tweak (query role) seed site.position
          (.wotsPk site.keypair.toUInt32) (tips.flatMap Subtype.val) >>=
          fun leaf => Oracle.climb (Oracle.slParent (query role) seed site.position)
            0 site.keypair leaf (sig.drop 35))
  apply endpoint.bind
  intro tipsL tipsR sameTips
  subst tipsR
  let a := paddedSeed seed ++ statelessAddressBytes site.position
    (.wotsPk site.keypair.toUInt32) ++ tipsL.flatMap Subtype.val
  have leafRel : SwapRel (swapSecret skR prfR) Eq
      (Oracle.tweak (query role) seed site.position
        (.wotsPk site.keypair.toUInt32) (tipsL.flatMap Subtype.val))
      (Oracle.tweak (query role) seed site.position
        (.wotsPk site.keypair.toUInt32) (tipsL.flatMap Subtype.val)) := by
    change SwapRel (swapSecret skR prfR) Eq
      (truncate16 <$> query role a) (truncate16 <$> query role a)
    exact Query.SwapRel.hash_trunc _ role a a
      (swapSecret_of_not_seed_bearing skR prfR a
        (slLeaf_not_seed_bearing seed site _)).symm
  apply leafRel.bind
  intro leafL leafR sameLeaf
  subst leafR
  exact Query.SwapRel.climb
    (Oracle.slParent (query role) seed site.position)
    (Oracle.slParent (query role) seed site.position)
    (fun h j l r => Query.SwapRel.slParent role skR prfR
      seed site.position h j l r)
    0 site.keypair leafL (sig.drop 35)

theorem Query.SwapRel.signLayers
    (role : Phase) (seed skL skR prfR : Node)
    (message : Node) (sites : List Stateless.Site) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.signLayers (query role) seed skL message sites)
      (Oracle.signLayers (query role) seed skR message sites) := by
  induction sites generalizing message with
  | nil => exact .done _ _ rfl
  | cons site rest ih =>
      have chains := Query.SwapRel.chains
        (Oracle.slSecret (query role) seed skL site)
        (Oracle.slSecret (query role) seed skR site)
        (Oracle.slStep (query role) seed site)
        (Oracle.slStep (query role) seed site)
        (fun c => Query.SwapRel.slSecret role skL skR prfR seed site c)
        (fun c j v => Query.SwapRel.slStep role skR prfR seed site c j v)
        0 (twDigits message)
      change SwapRel (swapSecret skR prfR) Eq
        (Oracle.chains (Oracle.slSecret (query role) seed skL site)
          (Oracle.slStep (query role) seed site) 0 (twDigits message) >>=
          fun vs => Oracle.path (Oracle.slLeaf (query role) seed skL site.position)
            (Oracle.slParent (query role) seed site.position)
            0 site.keypair Params.xmssHeight >>= fun auth =>
          let sig := vs ++ auth
          Oracle.xmss (query role) seed site message sig >>= fun root =>
          Oracle.signLayers (query role) seed skL root rest >>= fun tail =>
          pure (sig ++ tail))
        (Oracle.chains (Oracle.slSecret (query role) seed skR site)
          (Oracle.slStep (query role) seed site) 0 (twDigits message) >>=
          fun vs => Oracle.path (Oracle.slLeaf (query role) seed skR site.position)
            (Oracle.slParent (query role) seed site.position)
            0 site.keypair Params.xmssHeight >>= fun auth =>
          let sig := vs ++ auth
          Oracle.xmss (query role) seed site message sig >>= fun root =>
          Oracle.signLayers (query role) seed skR root rest >>= fun tail =>
          pure (sig ++ tail))
      apply chains.bind
      intro vsL vsR sameVs
      subst vsR
      have path := Query.SwapRel.path
        (Oracle.slLeaf (query role) seed skL site.position)
        (Oracle.slLeaf (query role) seed skR site.position)
        (Oracle.slParent (query role) seed site.position)
        (Oracle.slParent (query role) seed site.position)
        (fun i => Query.SwapRel.slLeaf role skL skR prfR seed
          site.position i)
        (fun h j l r => Query.SwapRel.slParent role skR prfR
          seed site.position h j l r)
        0 site.keypair Params.xmssHeight
      apply path.bind
      intro authL authR sameAuth
      subst authR
      apply (Query.SwapRel.xmss role seed skR prfR site message
        (vsL ++ authL)).bind
      intro rootL rootR sameRoot
      subst rootR
      apply (ih rootL).bind
      intro tailL tailR sameTail
      subst tailR
      exact .done _ _ rfl

/-- Both complete stateless signers follow the same query structure when
    supplied equal oracle replies. FORS openings and all five XMSS layers
    are included in the relation. -/
theorem Query.SwapRel.slSign
    (kL kR : StatefulSecretKey) (framed : Bytes) (rand : Option Node)
    (samePk : kL.publicKey = kR.publicKey)
    (framedLength : 9 ≤ framed.length)
    (framing : framed[0]? = some 0)
    (nonzero : kL.publicKey.seed.val ≠ List.replicate 16 0) :
    SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
      (Oracle.slSign (query .signing) kL framed rand)
      (Oracle.slSign (query .signing) kR framed rand) := by
  let tail := (rand.getD kL.publicKey.seed).val ++ framed
  have minTail : 25 ≤ tail.length := by
    simp only [tail,List.length_append,(rand.getD kL.publicKey.seed).property]
    omega
  have hmac := Query.SwapRel.slHmac kR.skSeed kL.skPrf kR.skPrf
    tail minTail
  dsimp only [Oracle.slSign]
  simp only [← samePk]
  apply hmac.bind
  intro rL rR sameR
  subst rR
  apply (Query.SwapRel.selection kR.skSeed kR.skPrf
    kL.publicKey rL framed framing nonzero).bind
  intro selL selR sameSel
  subst selR
  have openings := Query.SwapRel.mapM
    (Oracle.forsOpen (query .signing) kL.publicKey.seed kL.skSeed selL.bottom)
    (Oracle.forsOpen (query .signing) kL.publicKey.seed kR.skSeed selL.bottom)
    (fun i => Query.SwapRel.forsOpen .signing kL.publicKey.seed
      kL.skSeed kR.skSeed kR.skPrf selL.bottom i)
    selL.indices
  apply openings.bind
  intro fsL fsR sameFs
  subst fsR
  apply (Query.SwapRel.recoverForest .signing kL.publicKey.seed
    kR.skSeed kR.skPrf selL fsL.flatten).bind
  intro rootL rootR sameRoot
  subst rootR
  apply (Query.SwapRel.signLayers .signing kL.publicKey.seed
    kL.skSeed kR.skSeed kR.skPrf rootL selL.sites).bind
  intro htL htR sameHt
  subst htR
  exact .done _ _ rfl

theorem Query.SwapRel.slSign_pair
    (kL kR : StatefulSecretKey) (framed : Bytes) (rand : Option Node)
    (samePk : kL.publicKey = kR.publicKey)
    (framedLength : 9 ≤ framed.length)
    (framing : framed[0]? = some 0)
    (nonzero : kL.publicKey.seed.val ≠ List.replicate 16 0) :
    SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
      (Oracle.slSign (query .signing) kL framed rand)
      (Oracle.slSign (query .signing) kR framed rand) ∧
    SwapRel (swapSecret kL.skSeed kL.skPrf) Eq
      (Oracle.slSign (query .signing) kR framed rand)
      (Oracle.slSign (query .signing) kL framed rand) := by
  constructor
  · exact Query.SwapRel.slSign kL kR framed rand samePk
      framedLength framing nonzero
  · exact Query.SwapRel.slSign kR kL framed rand samePk.symm
      framedLength framing (samePk ▸ nonzero)

theorem SeedSignInv.slSign_coupled
    (kL kR : StatefulSecretKey) (framed : Bytes) (rand : Option Node)
    (samePk : kL.publicKey = kR.publicKey)
    (framedLength : 9 ≤ framed.length)
    (framing : framed[0]? = some 0)
    (nonzero : kL.publicKey.seed.val ≠ List.replicate 16 0)
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : SeedSignInv kL.skSeed kR.skSeed kL.skPrf kR.skPrf
      forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure) :
    SeedPrivateCoupled kL.skSeed kR.skSeed kL.skPrf kR.skPrf
      releaseL releaseR forbidden pairs
      (Oracle.slSign (query .signing) kL framed rand)
      (Oracle.slSign (query .signing) kR framed rand)
      sL sR pastL pastR := by
  obtain ⟨forward,backward⟩ := Query.SwapRel.slSign_pair
    kL kR framed rand samePk framedLength framing nonzero
  exact inv.private_program forward backward
    (privOnly_slSign kL framed rand) releaseL releaseR

theorem boundMessage_ok_shape (ctx msg : Bytes) (root : Node)
    (framed : Bytes)
    (frame : boundMessage ctx root msg = .ok framed) :
    framed[0]? = some 0 ∧ 9 ≤ framed.length := by
  unfold boundMessage at frame
  split at frame
  · cases frame
  split at frame
  · cases frame
  · cases frame
    constructor
    · simp
    · simp [root.property]
      omega

end Shrincs.Security.ROM.FirstHidden
