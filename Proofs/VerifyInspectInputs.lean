import Proofs.PublicReplay
import Proofs.VerificationTree
import Proofs.AuditCost
import Proofs.StatefulInspectInputs

namespace Shrincs.Security.Replay
open Shared

/-- The replay walk is the byte-query walk used by both verifier branches. -/
theorem walk_eq_wots_query (seed : Node) (k : WotsKey)
    (c j : Nat) (v : Node) (n : Nat) :
    walk seed k c j v n =
      WotsC.walk (fun step x =>
        truncate16 <$> query .verification (stepInput seed k c step x)) j v n := by
  induction n generalizing j v with
  | zero => rfl
  | succ n ih =>
      simp only [walk,WotsC.walk]
      change Query.ask .verification (stepInput seed k c j v)
        (fun d => walk seed k c (j+1) (truncate16 d) n) =
        Query.ask .verification (stepInput seed k c j v)
          (fun d => WotsC.walk (fun step x =>
            truncate16 <$> query .verification (stepInput seed k c step x))
            (j+1) (truncate16 d) n)
      exact congrArg (Query.ask .verification (stepInput seed k c j v))
        (funext fun d => ih (j+1) (truncate16 d))

theorem tips_eq_endpoints_query (seed : Node) (k : WotsKey)
    (c : Nat) (ds : List Nat) (vs : List Node) :
    tips seed k c ds vs =
      WotsC.endpoints (fun c j v =>
        truncate16 <$> query .verification (stepInput seed k c j v)) c ds vs := by
  induction ds generalizing c vs with
  | nil =>
      cases vs <;> rfl
  | cons digit rest ih =>
      cases vs with
      | nil => rfl
      | cons v more =>
          simp only [tips,WotsC.endpoints,walk_eq_wots_query]
          rw [ih]

theorem sfStep_eq_query (seed : Node) (p : Position)
    (c j : Nat) (v : Node) :
    Oracle.sfStep (query .verification) seed p c j v =
      truncate16 <$> query .verification (stepInput seed (.sf p) c j v) := by
  rfl

theorem slStep_eq_query (seed : Node) (p : Position) (i : UInt32)
    (c j : Nat) (v : Node) :
    Oracle.slStep (query .verification) seed ⟨p,i.toNat⟩ c j v =
      truncate16 <$> query .verification (stepInput seed (.sl p i) c j v) := by
  simp [Oracle.slStep,Oracle.tweak,stepInput,UInt32.ofNat_toNat]

theorem sfTips_eq_oracle (seed : Node) (p : Position)
    (c : Nat) (ds : List Nat) (vs : List Node) :
    tips seed (.sf p) c ds vs =
      WotsC.endpoints (Oracle.sfStep (query .verification) seed p) c ds vs := by
  rw [tips_eq_endpoints_query]
  congr 1

theorem slTips_eq_oracle (seed : Node) (p : Position) (i : UInt32)
    (c : Nat) (ds : List Nat) (vs : List Node) :
    tips seed (.sl p i) c ds vs =
      WotsC.endpoints (Oracle.slStep (query .verification) seed ⟨p,i.toNat⟩) c ds vs := by
  rw [tips_eq_endpoints_query]
  congr 1
  funext c j v
  exact (slStep_eq_query seed p i c j v).symm

theorem sfParent_query (seed : Node) (parent : Position)
    (side : Bool) (base : Tree Node) (sibling : Node) :
    tree seed (packed (.hash (sfMerkle parent) side) [base,.input sibling]) =
      (tree seed base >>= fun v =>
        if side then parentHash (query .verification) seed parent sibling v
        else parentHash (query .verification) seed parent v sibling) := by
  have parent_query (left right : Node) :
      parentHash (query .verification) seed parent left right =
        truncate16 <$> query .verification
          (paddedSeed seed ++ addressBytes parent .tree ++
            (left.val ++ right.val)) := rfl
  cases side <;>
    simp [tree,forest,gate,makeBlock,packed,Forest.ofList,
      Op.call,Block.bytes,parent_query,sfMerkle,List.append_assoc]

/-- Replaying a stateful Merkle path executes the same public query program
    as the byte-level verifier's path climb. -/
theorem sfPath_tree_eq_rootFromPath (seed : Node) (p : Position)
    (base : Tree Node) (path : List Node) :
    tree seed (sfPath p base path) =
      (tree seed base >>= fun v =>
        rootFromPath (query .verification) seed p v path) := by
  induction path generalizing p base with
  | nil => simp [sfPath,rootFromPath]
  | cons sibling rest ih =>
      let parent : Position := ⟨p.height+1,p.index >>> 1⟩
      simp only [sfPath,rootFromPath]
      rw [ih]
      rw [sfParent_query]
      rw [bind_assoc]
      congr 1
      funext v
      by_cases side : (p.index &&& 1 == 0) = true <;> simp [side]

theorem forest_inputs_pure (seed : Node) (xs : List Node) :
    forest seed (Forest.ofList (xs.map Tree.input)) = pure xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      change (x :: ·) <$> forest seed (Forest.ofList (rest.map Tree.input)) =
        pure (x :: rest)
      rw [ih]
      rfl

theorem forest_base_inputs (seed : Node) (base : Tree Node)
    (xs : List Node) :
    forest seed (Forest.ofList (base :: xs.map Tree.input)) =
      (tree seed base >>= fun value => pure (value :: xs)) := by
  change (do
    let value ← tree seed base
    let rest ← forest seed (Forest.ofList (xs.map Tree.input))
    pure (value :: rest)) = _
  rw [forest_inputs_pure]
  simp

theorem sfChainTree_query (seed : Node) (p : Position)
    (word : Node) (vs : List Node) :
    tree seed (chainTree (.sf p) (.input word) vs) =
      (do
        let tips ← WotsC.endpoints (Oracle.sfStep (query .verification) seed p)
          0 ((wotsDigits word).getD []) vs
        truncate16 <$> query .verification
          (paddedSeed seed ++ addressBytes p .wotsPk ++
            tips.flatMap Subtype.val)) := by
  simp only [tree,gate,makeBlock,chainTree,packed,
    Op.call,WotsKey.digits,WotsKey.address,Block.bytes,sfTips_eq_oracle]
  rw [← List.map_cons,forest_inputs_pure]
  simp

theorem slChainTree_query (seed : Node) (p : Position) (i : UInt32)
    (word : Node) (vs : List Node) :
    tree seed (chainTree (.sl p i) (.input word) vs) =
      (do
        let tips ← WotsC.endpoints
          (Oracle.slStep (query .verification) seed ⟨p,i.toNat⟩)
          0 (Stateless.twDigits word) vs
        truncate16 <$> query .verification
          (paddedSeed seed ++ statelessAddressBytes p (.wotsPk i) ++
            tips.flatMap Subtype.val)) := by
  simp only [tree,gate,makeBlock,chainTree,packed,
    Op.call,WotsKey.digits,WotsKey.address,Block.bytes,slTips_eq_oracle]
  rw [← List.map_cons,forest_inputs_pure]
  simp

/-- A packed raw Merkle parent performs exactly one verifier hash after its
    child tree, with the side bit controlling the payload order. -/
theorem rawParent_query (seed : Node) (addr : RawAddress)
    (side : Bool) (base : Tree Node) (sibling : Node) :
    tree seed (packed (.hash addr side) [base,.input sibling]) =
      (tree seed base >>= fun v =>
        truncate16 <$> query .verification
          (paddedSeed seed ++ addr.val.val ++
            if side then sibling.val ++ v.val else v.val ++ sibling.val)) := by
  cases side <;>
    simp [tree,forest,gate,makeBlock,packed,Forest.ofList,
      Op.call,Block.bytes,List.append_assoc]

/-- The generic stateless authentication path executes the verifier's
    addressed Merkle climb, including the same branch order. -/
theorem addPath_tree_eq_climb (seed : Node)
    (addr : Nat → Nat → RawAddress)
    (branch : Nat → Nat → Node → Node → Query Node)
    (hstep : ∀ h i l r,
      branch h i l r = truncate16 <$> query .verification
        (paddedSeed seed ++ (addr h i).val.val ++ (l.val ++ r.val)))
    (h i : Nat) (base : Tree Node) (path : List Node) :
    tree seed (addPath addr h i base path) =
      (tree seed base >>= fun v => Oracle.climb branch h i v path) := by
  induction path generalizing h i base with
  | nil => simp [addPath,Oracle.climb]
  | cons sibling rest ih =>
      simp only [addPath,Oracle.climb]
      rw [ih,rawParent_query,bind_assoc]
      congr 1
      funext v
      by_cases side : i % 2 = 0
      · simp [side,hstep]
      · have odd : i % 2 = 1 := by omega
        simp [odd,hstep]

theorem forsLeaf_query (seed : Node) (site : Stateless.Site)
    (i : Nat) (secret : Node) :
    tree seed (packed (.hash (forsAddress site 0 i)) [.input secret]) =
      Oracle.forsHash (query .verification) seed site 0 i secret.val := by
  simp [tree,forest,gate,makeBlock,packed,Forest.ofList,
    Op.call,Block.bytes,Oracle.forsHash,Oracle.tweak,forsAddress,slMerkle]

theorem forsParent_query (seed : Node) (site : Stateless.Site)
    (h i : Nat) (left right : Node) :
    Oracle.forsParent (query .verification) seed site h i left right =
      truncate16 <$> query .verification
        (paddedSeed seed ++ (forsAddress site h i).val.val ++
          (left.val ++ right.val)) := by
  simp [Oracle.forsParent,Oracle.forsHash,Oracle.tweak,forsAddress,slMerkle]

theorem forestTrees_eq_oracle (seed : Node) (site : Stateless.Site)
    (indices : List Nat) (sig : List Node) :
    forest seed (Forest.ofList (forestTrees site indices sig)) =
      Oracle.forest (query .verification) seed site indices sig := by
  induction indices generalizing sig with
  | nil =>
      cases sig <;> rfl
  | cons index rest ih =>
      cases sig with
      | nil => rfl
      | cons secret tail =>
          change (do
            let root ← tree seed
              (addPath (forsAddress site) 0 index
                (packed (.hash (forsAddress site 0 index)) [.input secret])
                (tail.take Params.forsHeight))
            let roots ← forest seed
              (Forest.ofList (forestTrees site rest (tail.drop Params.forsHeight)))
            pure (root :: roots)) = _
          rw [addPath_tree_eq_climb seed (forsAddress site)
            (Oracle.forsParent (query .verification) seed site)
            (forsParent_query seed site)]
          rw [forsLeaf_query]
          rw [ih]
          simp [Oracle.forest,bind_assoc]

theorem forsRoot_tree_eq_recoverForest (seed : Node)
    (sel : Stateless.Selection) (sig : List Node) :
    tree seed (packed (.hash
      (slMerkle sel.bottom.position
        (.forsRoots sel.bottom.keypair.toUInt32) (by simp)))
      (forestTrees sel.bottom sel.indices sig)) =
      Oracle.recoverForest (query .verification) seed sel sig := by
  simp only [tree,gate,makeBlock,packed,Op.call,Block.bytes]
  rw [forestTrees_eq_oracle]
  simp [Oracle.recoverForest,Oracle.tweak,slMerkle]

theorem slChainTree_query_base (seed : Node) (p : Position) (i : UInt32)
    (base : Tree Node) (vs : List Node) :
    tree seed (chainTree (.sl p i) base vs) =
      (tree seed base >>= fun word => do
        let tips ← WotsC.endpoints
          (Oracle.slStep (query .verification) seed ⟨p,i.toNat⟩)
          0 (Stateless.twDigits word) vs
        truncate16 <$> query .verification
          (paddedSeed seed ++ statelessAddressBytes p (.wotsPk i) ++
            tips.flatMap Subtype.val)) := by
  simp only [tree,gate,makeBlock,chainTree,packed,
    Op.call,WotsKey.digits,WotsKey.address,Block.bytes,slTips_eq_oracle]
  rw [forest_base_inputs]
  simp

theorem slParent_query (seed : Node) (p : Position)
    (h i : Nat) (left right : Node) :
    Oracle.slParent (query .verification) seed p h i left right =
      truncate16 <$> query .verification
        (paddedSeed seed ++
          (slMerkle p (.xmss h.toUInt32 i.toUInt32) (by simp)).val.val ++
          (left.val ++ right.val)) := by
  simp [Oracle.slParent,Oracle.tweak,slMerkle]

theorem xmssLayer_tree_eq_oracle (seed : Node) (site : Stateless.Site)
    (base : Tree Node) (sig : List Node)
    (keypairBound : site.keypair < 2^32) :
    tree seed (addPath
      (fun h i => slMerkle site.position (.xmss h.toUInt32 i.toUInt32) (by simp))
      0 site.keypair
      (chainTree (.sl site.position site.keypair.toUInt32) base (sig.take 35))
      (sig.drop 35)) =
      (tree seed base >>= fun msg =>
        Oracle.xmss (query .verification) seed site msg sig) := by
  rw [addPath_tree_eq_climb seed
    (fun h i => slMerkle site.position (.xmss h.toUInt32 i.toUInt32) (by simp))
    (Oracle.slParent (query .verification) seed site.position)
    (slParent_query seed site.position)]
  rw [slChainTree_query_base]
  rw [bind_assoc]
  congr 1
  funext msg
  have keypairEq : site.keypair.toUInt32.toNat = site.keypair := by
    simp [Nat.mod_eq_of_lt keypairBound]
  simp [Oracle.xmss,Oracle.tweak,keypairEq,bind_assoc]

theorem hypertree_eq_layers (seed : Node) (base : Tree Node)
    (vs : List Node) (sites : List Stateless.Site)
    (keypairBound : ∀ site ∈ sites, site.keypair < 2^32) :
    tree seed (hypertree base vs sites) =
      (tree seed base >>= fun msg =>
        Oracle.layers (query .verification) seed msg vs sites) := by
  induction sites generalizing base vs with
  | nil => simp [hypertree,Oracle.layers]
  | cons site rest ih =>
      have first : site.keypair < 2^32 :=
        keypairBound site List.mem_cons_self
      have later : ∀ s ∈ rest, s.keypair < 2^32 := by
        intro s member
        exact keypairBound s (List.mem_cons_of_mem _ member)
      simp only [hypertree,Oracle.layers]
      rw [ih _ _ later]
      rw [xmssLayer_tree_eq_oracle seed site base (vs.take 44) first]
      simp [bind_assoc]

theorem slTree_query_eq (seed : Node) (sel : Stateless.Selection)
    (fors ht : List Node)
    (keypairBound : ∀ site ∈ sel.sites, site.keypair < 2^32) :
    tree seed (slTree sel fors ht) =
      (Oracle.recoverForest (query .verification) seed sel fors >>= fun root =>
        Oracle.layers (query .verification) seed root ht sel.sites) := by
  simp only [slTree]
  rw [hypertree_eq_layers seed _ ht sel.sites keypairBound]
  rw [forsRoot_tree_eq_recoverForest]

theorem selection_sites_keypair_bound (sel : Stateless.Selection) :
    ∀ site ∈ sel.sites, site.keypair < 2^32 := by
  intro site member
  obtain ⟨layer,_,rfl⟩ := List.mem_map.mp member
  have small : (Stateless.layerSite sel.tree sel.leaf layer).keypair < 512 := by
    simp only [Stateless.layerSite]
    exact Nat.mod_lt _ (by decide)
  omega

theorem slTree_query_eq_all (seed : Node) (sel : Stateless.Selection)
    (fors ht : List Node) :
    tree seed (slTree sel fors ht) =
      (Oracle.recoverForest (query .verification) seed sel fors >>= fun root =>
        Oracle.layers (query .verification) seed root ht sel.sites) :=
  slTree_query_eq seed sel fors ht (selection_sites_keypair_bound sel)

theorem selection_query_eq (pk : StatefulPublicKey) (r : Node)
    (f : Bytes) :
    Oracle.selection (query .verification) pk r f =
      (do
        let inner ← query .verification (ForestCoverage.inner pk r f)
        let d ← query .verification
          (r.val ++ pk.seed.val ++ inner.val ++ [0,0,0,0])
        pure (Stateless.selectDigest d)) := by
  simp [Oracle.selection,ForestCoverage.inner,List.append_assoc]

theorem stateless_inspect_eq_verifier_map
    (pk : StatefulPublicKey) (x : Triple) (body : Bytes)
    (s : Stateless.Signature) (f : Bytes)
    (wire : x.signature = 255 :: body)
    (parsed : parseStatelessBody body = some s)
    (frame : boundMessage x.context pk.sfRoot x.message = .ok f) :
    inspect pk x =
      (fun _ : Bool => ()) <$>
        Oracle.verify (query .verification)
          x.message x.signature x.context pk.bytes := by
  simp [inspect,Oracle.verify,wire,decodeSignature,parsed,frame,
    parse_publicKey]
  rw [selection_query_eq]
  simp only [slTree_query_eq_all]
  simp [bind_assoc,List.append_assoc]

theorem stateless_inspect_inputs_eq_verify [HashSemantics]
    (pk : StatefulPublicKey) (x : Triple) (body : Bytes)
    (s : Stateless.Signature) (f : Bytes)
    (wire : x.signature = 255 :: body)
    (parsed : parseStatelessBody body = some s)
    (frame : boundMessage x.context pk.sfRoot x.message = .ok f) :
    inputs evalHash (inspect pk x) =
      inputs evalHash (Oracle.verify (query .verification)
        x.message x.signature x.context pk.bytes) := by
  rw [stateless_inspect_eq_verifier_map pk x body s f wire parsed frame]
  exact inputs_map evalHash _ _

theorem stateless_inspect_inputs_eq_verify_of_success [HashSemantics]
    (pk : StatefulPublicKey) (x : Triple) (body : Bytes)
    (wire : x.signature = 255 :: body)
    (ok : (Oracle.verify (query .verification)
      x.message x.signature x.context pk.bytes).read evalHash = true) :
    inputs evalHash (inspect pk x) =
      inputs evalHash (Oracle.verify (query .verification)
        x.message x.signature x.context pk.bytes) := by
  cases frame : boundMessage x.context pk.sfRoot x.message with
  | error e =>
      simp [Oracle.verify,wire,parse_publicKey,frame] at ok
      change false = true at ok
      cases ok
  | ok f =>
      cases parsed : parseStatelessBody body with
      | none =>
          simp [Oracle.verify,wire,parse_publicKey,frame,parsed] at ok
          change false = true at ok
          cases ok
      | some s =>
          exact stateless_inspect_inputs_eq_verify pk x body s f
            wire parsed frame

theorem query_endpoints_read_length (H : Bytes → Digest)
    (step : Nat → Nat → Node → Query Node)
    (ds : List Nat) (vs : List Node) (c : Nat)
    (len : vs.length = ds.length) :
    ((WotsC.endpoints step c ds vs).read H).length = ds.length := by
  induction ds generalizing vs c with
  | nil => rfl
  | cons digit rest ih =>
      cases vs with
      | nil => simp at len
      | cons v tail =>
          simp only [WotsC.endpoints,read_bind,read_pure]
          change ((WotsC.walk (step c) digit v (WotsC.remaining digit)).read H ::
            (WotsC.endpoints step (c+1) rest tail).read H).length = _
          simp [ih tail (c+1) (by simpa using len)]

theorem query_endpoints_sized (H : Bytes → Digest)
    (step : Nat → Nat → Node → Query Node)
    (ds : List Nat) (vs : List Node) (c : Nat)
    (len : vs.length = ds.length) (digits : ds.length = 32) :
    ∃ payload, sized Params.chainBytes
      (((WotsC.endpoints step c ds vs).read H).flatMap Subtype.val) =
        .ok payload := by
  have tipLength := query_endpoints_read_length H step ds vs c len
  have byteLength :
      (((WotsC.endpoints step c ds vs).read H).flatMap Subtype.val).length =
        Params.chainBytes := by
    rw [nodes_length,tipLength,digits]
    rfl
  have byteLength' :
      (((WotsC.endpoints step c ds vs).read H).unattach.map List.length).sum =
        Params.chainBytes := by
    simpa [List.length_flatMap, List.map_map] using byteLength
  refine ⟨⟨_,byteLength⟩,?_⟩
  simp [sized,byteLength']

theorem stateful_inspect_inputs_eq_verify [HashSemantics]
    (pk : StatefulPublicKey) (x : Triple) (s : StatefulSignature)
    (f : Bytes) (ds : List Nat)
    (tag : x.signature.head? ≠ some 255)
    (parsed : parseStateful x.signature = some s)
    (frame : boundMessage x.context pk.slRoot x.message = .ok f)
    (digits : wotsDigits (grindHash evalHash pk.seed s.position
      (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
      s.counter) = some ds)
    (vsLength : s.chains.length = 32) :
    inputs evalHash (inspect pk x) =
      inputs evalHash (Oracle.verify (query .verification)
        x.message x.signature x.context pk.bytes) := by
  have dsLength : ds.length = 32 := (WotsC.digit_facts digits).1
  have sameLength : s.chains.length = ds.length := vsLength.trans dsLength.symm
  have sizedTips := query_endpoints_sized evalHash
    (Oracle.sfStep (query .verification) pk.seed s.position)
    ds s.chains 0 sameLength dsLength
  have dec : decodeSignature x.signature = some (.stateful s) := by
    cases h : x.signature with
    | nil =>
        simpa [decodeSignature, h] using
          congrArg (Option.map Signature.stateful) parsed
    | cons head tail =>
        have ne : head ≠ 255 := by
          intro eq
          apply tag
          simp [h,eq]
        simpa [decodeSignature, h, ne] using
          congrArg (Option.map Signature.stateful) parsed
  have ctxLen : x.context.length ≤ 255 := by
    unfold boundMessage at frame
    split at frame <;> simp_all
  have verifyEq :
      Oracle.verify (query .verification) x.message x.signature x.context pk.bytes =
        verifyStatefulWith (query .verification)
          x.message x.signature x.context pk.bytes := by
    unfold Oracle.verify
    split
    · rename_i body heq
      exfalso
      apply tag
      rw [heq]
      rfl
    · rfl
  rw [verifyEq]
  have sizedBool : (s.chains.length == ds.length) = true := by
    simp [sameLength]
  rw [Security.Work.stateful_inspect_inputs pk x s f ds dec frame digits sizedBool]
  simp only [verifyStatefulWith, show ¬ x.context.length > 255 by omega,
    ite_false, parse_publicKey, parsed, frame]
  simp only [inputs_bind, shrincs_audit, messageHash, grindHash]
  simp only [WotsC.recover, inputs_bind, shrincs_audit, grindHash]
  simp [sameLength]
  rw [sfPath_tree_eq_rootFromPath, sfChainTree_query]
  have hm :
      evalHash (s.randomizer.val ++ pk.seed.val ++
        (evalHash (s.randomizer.val ++ pk.seed.val ++ pk.sfRoot.val ++
          s.position.bytes ++ f)).val ++ s.position.bytes) =
        messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f := rfl
  simp only [List.append_assoc] at hm ⊢
  rw [hm]
  have hg :
      truncate16 (evalHash (grindInput pk.seed s.position
        (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
        s.counter)) =
        grindHash evalHash pk.seed s.position
          (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
          s.counter := rfl
  rw [hg]
  simp only [digits, Option.getD_some, inputs_bind, inputs_map]
  rcases sizedTips with ⟨payload, hpayload⟩
  change sized Params.chainBytes
    ((Query.read evalHash (WotsC.endpoints
      (Oracle.sfStep (query .verification) pk.seed s.position) 0 ds s.chains)).unattach.flatten) =
        .ok payload at hpayload
  simp only [ite_true, inputs_bind, shrincs_audit]
  have stepEq :
      (fun c s_1 => chainHash (query .verification) pk.seed s.position
        c.toUInt32 s_1.toUInt32) =
        Oracle.sfStep (query .verification) pk.seed s.position := rfl
  rw [stepEq]
  rw [hpayload]
  have payloadEq : payload.val =
      (Query.read evalHash (WotsC.endpoints
        (Oracle.sfStep (query .verification) pk.seed s.position) 0 ds s.chains)).unattach.flatten :=
    sized_read (by rw [hpayload]; rfl)
  change payload.val = List.flatMap Subtype.val
    (Query.read evalHash (WotsC.endpoints
      (Oracle.sfStep (query .verification) pk.seed s.position) 0 ds s.chains)) at payloadEq
  rw [← payloadEq]
  simp [wotsPkHash_eq, shrincs_audit, List.append_assoc]

theorem stateful_inspect_inputs_eq_verify_of_success [HashSemantics]
    (pk : StatefulPublicKey) (x : Triple)
    (tag : x.signature.head? ≠ some 255)
    (ok : (Oracle.verify (query .verification)
      x.message x.signature x.context pk.bytes).read evalHash = true) :
    inputs evalHash (inspect pk x) =
      inputs evalHash (Oracle.verify (query .verification)
        x.message x.signature x.context pk.bytes) := by
  have verified : Shrincs.verify x.message x.signature x.context pk.bytes = true := by
    simpa only [read_verify, Oracle.verify_sha256] using ok
  obtain ⟨key,s,f,leaf,hpk,ps,fr,recov,_⟩ :=
    Binding.stateful_opening tag verified
  rw [parse_publicKey] at hpk
  cases hpk
  obtain ⟨ds,hd,len,_⟩ := Binding.recovered_tips recov
  change wotsDigits (grindHash evalHash pk.seed s.position
    (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
    s.counter) = some ds at hd
  have dsLen : ds.length = 32 := (WotsC.digit_facts hd).1
  have vsLen : s.chains.length = 32 := len.trans dsLen
  exact stateful_inspect_inputs_eq_verify pk x s f ds tag ps fr hd vsLen

theorem inspect_inputs_eq_verify_of_success [HashSemantics]
    (pk : StatefulPublicKey) (x : Triple)
    (ok : (Oracle.verify (query .verification)
      x.message x.signature x.context pk.bytes).read evalHash = true) :
    inputs evalHash (inspect pk x) =
      inputs evalHash (Oracle.verify (query .verification)
        x.message x.signature x.context pk.bytes) := by
  cases h : x.signature with
  | nil =>
      simpa only [h] using
        stateful_inspect_inputs_eq_verify_of_success pk x (by simp [h]) ok
  | cons head body =>
      by_cases isTag : head = 255
      · subst head
        simpa only [h] using
          stateless_inspect_inputs_eq_verify_of_success pk x body (by simp [h]) ok
      · simpa only [h] using
          stateful_inspect_inputs_eq_verify_of_success pk x (by simp [h,isTag]) ok

end Shrincs.Security.Replay
