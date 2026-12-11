import Proofs.OracleRefinement
import Model.OracleGame

namespace Shrincs.Security.Shared
open Oracle
attribute [local irreducible] sha256
set_option maxRecDepth 4096

/-- Reading the result of the free oracle program under a fixed byte function. -/
def Query.read (H : Bytes → Digest) : Query α → α
  | .done v => v
  | .ask _ k next => (next (H k)).read H

theorem audit_read (H : Bytes → Digest) (p : Query α) : (p.audit H).1 = p.read H := by
  induction p with
  | done => rfl
  | ask role k next ih => exact ih _

@[local simp, local shrincs_audit] private theorem read_bind (p : Query α) (f : α → Query β) :
    ((p >>= f).read H) = (f (p.read H)).read H := by
  induction p with
  | done => rfl
  | ask role k next ih => exact ih _

@[local simp, local shrincs_audit] private theorem read_map (p : Query α) (f : α → β) :
    (f <$> p).read H = f (p.read H) := read_bind _ _
@[local simp, local shrincs_audit] private theorem read_pure (v : α) : ((pure v : Query α).read H) = v := rfl
@[local simp, local shrincs_audit] private theorem read_query (phase input) : (query phase input).read H = H input := rfl

@[local simp, local shrincs_audit] private theorem id_bind (v : Id α) (f : α → Id β) : (v >>= f) = f v := rfl
@[local simp, local shrincs_audit] private theorem id_map (v : Id α) (f : α → β) : (f <$> v) = f v := rfl
@[local simp, local shrincs_audit] private theorem id_pure (v : α) : (pure v : Id α) = v := rfl

@[local simp, local shrincs_audit] private theorem read_list (xs : List α) (f : α → Query β) :
    (xs.mapM f).read H = xs.mapM (m := Id) (fun x => (f x).read H) := by
  induction xs <;> simp only [List.mapM_cons,List.mapM_nil,shrincs_audit, *]

@[local simp, local shrincs_audit] private theorem read_walk (step : Nat → Node → Query Node) (c v n) :
    (WotsC.walk step c v n).read H = WotsC.walk (m := Id) (fun j x => (step j x).read H) c v n := by
  induction n generalizing c v <;> simp [WotsC.walk, *]

@[local simp, local shrincs_audit] private theorem read_ends (step : Nat → Nat → Node → Query Node) (c ds vs) :
    (WotsC.endpoints step c ds vs).read H =
      WotsC.endpoints (m := Id) (fun i j x => (step i j x).read H) c ds vs := by
  induction ds generalizing c vs with
  | nil => rfl
  | cons a ds ih => cases vs <;> simp [WotsC.endpoints,ih]

@[local simp, local shrincs_audit] private theorem read_tree (leaf : Nat → Query Node) (parent h i) :
    (tree leaf parent h i).read H =
      tree (m := Id) (fun j => (leaf j).read H) (fun n j x y => (parent n j x y).read H) h i := by
  induction h generalizing i <;> simp [tree, *]

@[local simp, local shrincs_audit] private theorem read_path (leaf : Nat → Query Node) (parent h i n) :
    (path leaf parent h i n).read H =
      path (m := Id) (fun j => (leaf j).read H) (fun n j x y => (parent n j x y).read H) h i n := by
  induction n generalizing h i <;> simp [path, *]

@[local simp, local shrincs_audit] private theorem read_climb (parent : Nat → Nat → Node → Node → Query Node) (h i v vs) :
    (climb parent h i v vs).read H =
      climb (m := Id) (fun n j x y => (parent n j x y).read H) h i v vs := by
  induction vs generalizing h i v with
  | nil => rfl
  | cons a vs ih => simp only [climb]; split <;> simp [ih]

@[local simp, local shrincs_audit] private theorem read_chains (secret : Nat → Query Node) (step c ds) :
    (chains secret step c ds).read H = chains (m := Id) (fun i => (secret i).read H)
      (fun i j x => (step i j x).read H) c ds := by
  induction ds generalizing c <;> simp [chains, *]

@[local simp, local shrincs_audit] private theorem read_grind (test : UInt16 → Query (Option (List Nat))) (j n) :
    (grind test j n).read H = grind (m := Id) (fun c => (test c).read H) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [grind,read_bind,id_bind]; cases e : (test j.toUInt16).read H <;> simp only [read_pure,id_pure,ih]

@[local simp, local shrincs_audit] private theorem hash_chain (role seed p c j v) :
    (chainHash (query role) seed p c j v).read H = chainHash (m := Id) H seed p c j v := by
  change (truncate16 <$> query role _).read H = _; rw [read_map]; rfl
@[local simp, local shrincs_audit] private theorem hash_parent (role seed p x y) :
    (parentHash (query role) seed p x y).read H = parentHash (m := Id) H seed p x y := by
  change (truncate16 <$> query role _).read H = _; rw [read_map]; rfl

@[local simp, local shrincs_audit] private theorem read_sfLeaf (role k loc) :
    (sfLeaf (query role) k loc).read H = sfLeaf (m := Id) H k loc := by
  simp only [shrincs_audit,sfLeaf,sfSecret] <;> rfl

@[local simp, local shrincs_audit] private theorem read_fx (role k p n) :
    (fxValue (query role) k p n).read H = fxValue (m := Id) H k p n := by
  induction n generalizing p with
  | zero => exact read_sfLeaf ..
  | succ n ih => simp only [fxValue]; split <;> simp [ih]

@[local simp, local shrincs_audit] private theorem read_fxOpening (role k loc p n) :
    (fxOpening (query role) k loc p n).read H = fxOpening (m := Id) H k loc p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [fxOpening]; split
    · rfl
    · simp only [read_bind,id_bind,ih]; split <;> simp

@[local simp, local shrincs_audit] private theorem read_sfSign (role k loc f) :
    (sfSign (query role) k loc f).read H = sfSign (m := Id) H k loc f := by
  simp only [sfSign,read_bind,id_bind,hmac,messageHash,read_query,read_map,id_map,read_grind,grindHash]
  split <;> simp only [read_pure,id_pure,read_bind,read_fxOpening]
  split <;> simp only [shrincs_audit,sfSecret,sfStep] <;> rfl

@[local simp, local shrincs_audit] private theorem read_slLeaf (role seed sk p i) :
    (slLeaf (query role) seed sk p i).read H = slLeaf (m := Id) H seed sk p i := by
  simp only [shrincs_audit,slLeaf,slSecret,tweak] <;> rfl

@[local simp, local shrincs_audit] private theorem read_xmss (role seed s msg sig) :
    (xmss (query role) seed s msg sig).read H = xmss (m := Id) H seed s msg sig := by
  simp only [shrincs_audit,xmss,slParent,slStep,tweak] <;> rfl

@[local simp, local shrincs_audit] private theorem read_forsOpen (role seed sk s i) :
    (forsOpen (query role) seed sk s i).read H = forsOpen (m := Id) H seed sk s i := by
  simp only [shrincs_audit,forsOpen,forsParent,forsHash,tweak] <;> rfl

@[local simp, local shrincs_audit] private theorem read_forest (role seed s is vs) :
    (forest (query role) seed s is vs).read H = forest (m := Id) H seed s is vs := by
  induction is generalizing vs with
  | nil => rfl
  | cons i is ih => cases vs <;> simp only [shrincs_audit,forest,forsParent,forsHash,tweak,ih] <;> rfl

@[local simp, local shrincs_audit] private theorem read_layers (role seed msg sig ss) :
    (layers (query role) seed msg sig ss).read H = layers (m := Id) H seed msg sig ss := by
  induction ss generalizing msg sig <;> simp [layers, *]

@[local shrincs_audit] private theorem sl_parent_read (role seed p h i x y) :
    (slParent (query role) seed p h i x y).read H = slParent (m := Id) H seed p h i x y := by
  simp only [slParent,tweak,shrincs_audit]
@[local shrincs_audit] private theorem sl_step_read (role seed s c j x) :
    (slStep (query role) seed s c j x).read H = slStep (m := Id) H seed s c j x := by
  simp only [slStep,tweak,shrincs_audit]
@[local shrincs_audit] private theorem sl_secret_read (role seed sk s c) :
    (slSecret (query role) seed sk s c).read H = slSecret (m := Id) H seed sk s c := by
  simp only [slSecret,tweak,shrincs_audit]
@[local shrincs_audit] private theorem wpk_read (role seed p xs) :
    (wotsPkHash (query role) seed p xs).read H = wotsPkHash (m := Id) H seed p xs := by
  change (truncate16 <$> query role _).read H = _; rw [read_map]; rfl

attribute [local irreducible] slLeaf slParent slStep slSecret xmss path tree chains
private theorem leaf_fun (role seed sk p) : (fun j => (slLeaf (query role) seed sk p j).read H) = slLeaf (m := Id) H seed sk p :=
  funext fun _ => read_slLeaf ..
private theorem parent_fun (role seed p) :
    (fun n j x y => (slParent (query role) seed p n j x y).read H) = slParent (m := Id) H seed p :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => sl_parent_read ..
private theorem step_fun (role seed site) :
    (fun i j x => (slStep (query role) seed site i j x).read H) = slStep (m := Id) H seed site :=
  funext fun _ => funext fun _ => funext fun _ => sl_step_read ..
private theorem secret_fun (role seed sk site) :
    (fun i => (slSecret (query role) seed sk site i).read H) = slSecret (m := Id) H seed sk site :=
  funext fun _ => sl_secret_read ..

@[local simp, local shrincs_audit] private theorem read_signLayers (role seed sk msg ss) :
    (signLayers (query role) seed sk msg ss).read H = signLayers (m := Id) H seed sk msg ss := by
  induction ss generalizing msg <;> simp only [shrincs_audit,signLayers, *,leaf_fun,parent_fun,step_fun,secret_fun]

private theorem read_root (role seed p leaf vs) :
    (rootFromPath (query role) seed p leaf vs).read H = rootFromPath (m := Id) H seed p leaf vs := by
  induction vs generalizing p leaf with
  | nil => rfl
  | cons v vs ih => simp only [rootFromPath]; split <;> simp [ih]

private theorem read_recover (role seed p msg c vs) :
    (WotsC.recover (query role) seed p msg c vs).read H = WotsC.recover (m := Id) H seed p msg c vs := by
  simp only [WotsC.recover,grindHash,read_bind,read_map,read_query,id_bind,id_map]
  split <;> try rfl
  split <;> try rfl
  have stepEq : (fun (i j : Nat) x => (chainHash (query role) seed p i.toUInt32 j.toUInt32 x).read H) =
      (fun (i j : Nat) x => chainHash (m := Id) H seed p i.toUInt32 j.toUInt32 x) :=
    funext fun _ => funext fun _ => funext fun _ => hash_chain ..
  simp only [shrincs_audit,stepEq]
  split <;> simp_all only [shrincs_audit] <;> try rfl

private theorem read_sfVerify (role msg sig ctx pk) :
    (verifyStatefulWith (query role) msg sig ctx pk).read H = verifyStatefulWith (m := Id) H msg sig ctx pk := by
  simp only [verifyStatefulWith]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  simp only [read_bind,messageHash,read_query,id_bind,read_recover]
  split <;> simp [read_root]

theorem read_generateKey (role sk prf seed l) :
    (Oracle.generateKey (query role) sk prf seed l).read H = Oracle.generateKey (m := Id) H sk prf seed l := by
  simp only [shrincs_audit,Oracle.generateKey,leaf_fun,parent_fun]

attribute [local irreducible] sfSign signLayers grind fxValue fxOpening

private theorem fors_fun (role seed sk site) : (fun i => (forsOpen (query role) seed sk site i).read H) =
    forsOpen (m := Id) H seed sk site := funext fun _ => read_forsOpen ..

theorem read_sign (role msg ctx k q rand) :
    (Oracle.sign (query role) msg ctx k q rand).read H = Oracle.sign (m := Id) H msg ctx k q rand := by
  simp only [Oracle.sign]
  split <;> try rfl
  split
  · split <;> first | exact read_sfSign .. | rfl
  · split
    · rfl
    · simp only [shrincs_audit,slSign,hmac,selection,recoverForest,tweak,fors_fun]

theorem read_verify (role msg sig ctx pk) :
    (Oracle.verify (query role) msg sig ctx pk).read H = Oracle.verify (m := Id) H msg sig ctx pk := by
  simp only [Oracle.verify]
  split
  · split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    simp only [shrincs_audit,selection,recoverForest,tweak] <;> rfl
  · exact read_sfVerify ..

theorem interact_result (k b n t a) :
    (interact k b n t a).read sha256 = (run k b n t a).map fun (u,x) =>
      (u,x,Shrincs.verify x.message x.signature x.context k.publicKey.bytes) := by
  induction n generalizing t a with
  | zero => rfl
  | succ n ih =>
    cases a with
    | finish x => simp [interact,run,read_verify,Oracle.verify_sha256]
    | hash input next =>
      simp only [interact,run]
      split <;> rename_i h
      · have no : ¬(t.direct + Cost.blocks input.length ≤ b.hash) := by omega
        simp only [no,ite_false]; rfl
      · have ok : t.direct + Cost.blocks input.length ≤ b.hash := by omega
        simp only [ok,ite_true,shrincs_audit,ih]
    | sign req next =>
      simp only [interact,run]
      generalize hr : (if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)) = res
      split <;> simp only [shrincs_audit,read_sign,Oracle.sign_sha256,ih] <;> rfl

theorem experiment_result (l b) (A : Adversary n) (e r) :
    ((experiment l b A e r).audit sha256).1 = (play l b A e r).map fun (t,x) =>
      (t,x,Shrincs.verify x.message x.signature x.context (keyFromTape l e).publicKey.bytes) := by
  rw [audit_read]
  simp only [experiment,read_bind,read_generateKey,Oracle.generateKey_sha256,interact_result]
  rfl

end Shrincs.Security.Shared
