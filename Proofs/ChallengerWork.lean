import Proofs.PublicReplay
import Proofs.SigningQuota

namespace Shrincs.Security.Work
open Shared Oracle Stateless
set_option maxRecDepth 4096
variable (H : Bytes → Digest)

def calls (p : Query α) := (p.audit H).2.length

@[simp] theorem bind_calls (p : Query α) (f : α → Query β) :
    calls H (p >>= f) = calls H p + calls H (f (p.read H)) := by simp [calls,Replay.audit_bind]
@[simp] theorem map_calls (p : Query α) (f : α → β) : calls H (f <$> p) = calls H p := by
  change calls H (p >>= fun v => pure (f v)) = _; rw [bind_calls]; rfl
@[simp] theorem pure_calls (x : α) : calls H (pure x : Query α) = 0 := rfl
@[simp] theorem hash_calls (r bs) : calls H (query r bs) = 1 := rfl

theorem mapM_calls (xs : List α) (f : α → Query β) (cost : Nat)
    (h : ∀ x, calls H (f x) ≤ cost) : calls H (xs.mapM f) ≤ xs.length * cost := by
  induction xs with
  | nil => simp [List.mapM_nil]
  | cons x xs ih =>
    simp only [List.mapM_cons,bind_calls,map_calls,pure_calls,Nat.add_zero,List.length_cons,Nat.succ_mul]
    have := h x; omega

theorem walk_calls (step : Nat → Node → Query Node) (one : ∀ j x, calls H (step j x) = 1) (j x n) :
    calls H (WotsC.walk step j x n) = n := by
  induction n generalizing j x <;> simp [WotsC.walk,one, *,Nat.add_comm]

theorem tree_calls (leaf : Nat → Query Node) (parent : Nat → Nat → Node → Node → Query Node) (L : Nat)
    (leaves : ∀ i, calls H (leaf i) ≤ L) (nodes : ∀ h i x y, calls H (parent h i x y) = 1) (h i) :
    calls H (Oracle.tree leaf parent h i) + 1 ≤ 2^h*(L+1) := by
  induction h generalizing i with
  | zero => simpa [Oracle.tree] using leaves i
  | succ h ih =>
    have a := ih (2*i)
    have b := ih (2*i+1)
    simp only [Oracle.tree,bind_calls,nodes,Nat.pow_succ,Nat.mul_right_comm _ 2] 
    omega

theorem path_calls (leaf : Nat → Query Node) (parent : Nat → Nat → Node → Node → Query Node) L
    (leaves : ∀ i, calls H (leaf i) ≤ L) (nodes : ∀ h i x y, calls H (parent h i x y) = 1) (h i n) :
    calls H (path leaf parent h i n) + 2^h*(L+1) ≤ 2^(h+n)*(L+1) := by
  induction n generalizing h i with
  | zero => simp [path]
  | succ n ih =>
    have a := tree_calls H leaf parent L leaves nodes h (if i%2=0 then i+1 else i-1)
    have b := ih (h+1) (i/2)
    simp only [path,bind_calls,map_calls,pure_calls,Nat.add_zero]
    rw [show h+(n+1) = (h+1)+n by omega]
    rw [Nat.pow_succ,Nat.mul_right_comm _ 2] at b
    omega

theorem climb_calls (parent : Nat → Nat → Node → Node → Query Node) (nodes : ∀ h i x y, calls H (parent h i x y) = 1)
    (h i v vs) : calls H (climb parent h i v vs) = vs.length := by
  induction vs generalizing h i v with
  | nil => rfl
  | cons x xs ih =>
    simp only [climb]; split <;> simp [nodes,ih,Nat.add_comm]

theorem sf_leaf (r k loc) : calls H (sfLeaf (query r) k loc) ≤ 513 := by
  simp only [sfLeaf,bind_calls,map_calls,hash_calls]
  apply Nat.add_le_add_right (Nat.le_trans (mapM_calls H _ _ 16 ?_) (Nat.le_refl 512))
  intro c
  simp only [bind_calls,sfSecret,map_calls,hash_calls]
  rw [walk_calls H _ (fun _ _ => rfl)]; decide

theorem sl_leaf (r seed sk p i) : calls H (slLeaf (query r) seed sk p i) ≤ 561 := by
  simp only [slLeaf,bind_calls,tweak,map_calls,hash_calls]
  apply Nat.add_le_add_right (Nat.le_trans (mapM_calls H _ _ 16 ?_) (Nat.le_refl 560))
  intro c
  simp only [bind_calls,slSecret,tweak,map_calls,hash_calls]
  rw [walk_calls H _ (fun _ _ => rfl)]; decide

/-- Upper bounds for a complete tree and its authentication subtrees. The UX
    right child terminates at once, while BX doubles the subtree at each level. -/
def fxCap (s : TreeShape) (i : Nat) : Nat → Nat
  | 0 => 513
  | n+1 => if s = .ux ∧ i = 1 then 513 else fxCap s (2*i) n + fxCap s (2*i+1) n + 1

theorem fx_value (r k p n) : calls H (fxValue (query r) k p n) ≤ fxCap k.layout.shape p.index n := by
  induction n generalizing p with
  | zero => exact sf_leaf ..
  | succ n ih =>
    simp only [fxValue,fxCap]; split
    · exact sf_leaf ..
    · have parent (x y) : calls H (parentHash (query r) k.publicKey.seed p.position x y) = 1 := rfl
      simp only [bind_calls,parent]
      have a := ih (Fxmss.child p 0)
      have b := ih (Fxmss.child p 1)
      simp only [Fxmss.child,Nat.add_zero,Nat.mul_comm p.index 2] at a b ⊢
      omega

theorem fx_path (r k target p n) :
    calls H (fxOpening (query r) k target p n) ≤ fxCap k.layout.shape p.index n := by
  induction n generalizing p with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [fxOpening,fxCap]; split
    · exact Nat.zero_le _
    · simp only [bind_calls]
      split
      all_goals
        have a := ih (Fxmss.child p (target.index.testBit (target.depth-(p.depth+1))).toNat)
        have b := fx_value H r k (Fxmss.child p (!(target.index.testBit (target.depth-(p.depth+1)))).toNat) n
        cases hb : target.index.testBit (target.depth-(p.depth+1)) <;>
          simp [hb,Fxmss.child,Nat.mul_comm p.index 2,Bool.toNat] at a b ⊢ <;> omega

def keyCap (l : Layout) := 287743 + fxCap l.shape 0 l.depth

theorem keygen (r sk prf seed l) : calls H (Oracle.generateKey (query r) sk prf seed l) ≤ keyCap l := by
  let sl := Oracle.tree (slLeaf (query r) seed sk ⟨4,0⟩) (slParent (query r) seed ⟨4,0⟩) Params.xmssHeight 0
  let base : StatefulSecretKey := ⟨sk,prf,l,⟨seed,sl.read H,seed⟩⟩
  have a := tree_calls H _ (slParent (query r) seed ⟨4,0⟩) 561 (sl_leaf H r seed sk ⟨4,0⟩)
    (fun _ _ _ _ => rfl) Params.xmssHeight 0
  change calls H sl+1 ≤ 287744 at a
  have b := fx_value H r base Fxmss.root l.depth
  change calls H (fxValue (query r) base Fxmss.root l.depth) ≤ fxCap l.shape 0 l.depth at b
  simp only [Oracle.generateKey,bind_calls,map_calls,keyCap]
  exact Nat.add_le_add (by omega : calls H sl ≤ 287743) b


theorem chain_calls (secret : Nat → Query Node) (step : Nat → Nat → Node → Query Node)
    (hs : ∀ c, calls H (secret c) = 1) (hf : ∀ c j x, calls H (step c j x) = 1) (c ds) :
    calls H (chains secret step c ds) = ds.length + ds.sum := by
  induction ds generalizing c with
  | nil => rfl
  | cons d ds ih => simp [chains,hs,walk_calls H _ (hf _),ih]; omega

theorem chain_size (secret : Nat → Query Node) (step c ds) :
    ((chains secret step c ds).read H).length = ds.length := by
  induction ds generalizing c <;> simp [chains,shrincs_audit, *]

theorem path_size (leaf : Nat → Query Node) (parent h i n) :
    ((path leaf parent h i n).read H).length = n := by
  induction n generalizing i h <;> simp [path,shrincs_audit, *]

theorem grind_calls (test : UInt16 → Query (Option (List Nat))) (ht : ∀ j, calls H (test j) = 1) (j n) :
    calls H (grind test j n) ≤ n := by
  induction n generalizing j with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [grind,bind_calls,ht]
    split
    · simp
    · have := ih (j+1); omega

theorem grind_answer (test : UInt16 → Query (Option (List Nat))) (P : List Nat → Prop)
    (ht : ∀ j ds, (test j).read H = some ds → P ds) {j n c ds}
    (h : (grind test j n).read H = some (c,ds)) : P ds := by
  induction n generalizing j with
  | zero => cases h
  | succ n ih =>
    simp only [grind,read_bind] at h
    split at h
    · cases h; exact ht _ _ (by assumption)
    · exact ih h

attribute [local irreducible] grind fxOpening chains path Oracle.tree

def sfCap (l : Layout) := 65812 + fxCap l.shape 0 l.depth

theorem sf_sign (r k loc f) : calls H (sfSign (query r) k loc f) ≤ sfCap k.layout := by
  let pk := k.publicKey
  let test := fun (msg : Digest) (j : UInt16) => wotsDigits <$> grindHash (query r) pk.seed loc.position msg j
  have grindBound (msg) := grind_calls H (test msg) (fun _ => rfl) 0 65536
  have success (msg c ds) (h : (grind (test msg) 0 65536).read H = some (c,ds)) : ds.length = 32 ∧ ds.sum = 240 :=
    grind_answer H (test msg) (fun ds => ds.length = 32 ∧ ds.sum = 240) (fun j ds eq =>
      ⟨(WotsC.digit_facts (word := truncate16 (H (grindInput pk.seed loc.position msg j))) eq).1,
       (WotsC.digit_facts (word := truncate16 (H (grindInput pk.seed loc.position msg j))) eq).2.1⟩) h
  have mac (a z) : calls H (hmac (query r) a z) = 2 := rfl
  have message (a z v pos f) : calls H (messageHash (query r) a z v pos f) = 2 := rfl
  simp only [sfSign,bind_calls,mac,message]
  generalize hm : Query.read H (messageHash (query r) _ _ _ _ _) = msg
  change 2+(2+(calls H (grind (test msg) 0 65536) + _)) ≤ _
  split
  · rename_i counter ds found
    obtain ⟨len,sum⟩ := success _ _ _ found
    have gs := grindBound msg
    have path := fx_path H r k loc Fxmss.root k.layout.depth
    simp only [bind_calls]
    cases pathEq : Query.read H (fxOpening (query r) k loc Fxmss.root k.layout.depth) <;>
      simp only [bind_calls,pure_calls,Nat.add_zero,chain_calls H (sfSecret (query r) k loc.position) (sfStep (query r) k.publicKey.seed loc.position) (fun _ => rfl) (fun _ _ _ => rfl)]
    all_goals change _ ≤ fxCap k.layout.shape 0 k.layout.depth at path; unfold sfCap; change _ ≤ 65812 + fxCap _ 0 _; omega
  · have gs := grindBound msg
    simp only [pure_calls,sfCap]; omega

theorem ends_calls (step : Nat → Nat → Node → Query Node) (one : ∀ c j v, calls H (step c j v) = 1) (c ds vs) :
    calls H (WotsC.endpoints step c ds vs) ≤ 15*ds.length := by
  induction ds generalizing c vs with
  | nil => simp [WotsC.endpoints]
  | cons d ds ih =>
    cases vs with
    | nil => simp [WotsC.endpoints]
    | cons v vs =>
      simp only [WotsC.endpoints,bind_calls,map_calls,pure_calls,Nat.add_zero,walk_calls H _ (one _),WotsC.remaining,List.length_cons,Nat.mul_succ]
      have := ih (c+1) vs
      omega

theorem xmss_calls (r seed site msg vs) : calls H (xmss (query r) seed site msg vs) ≤ 526 + (vs.drop 35).length := by
  have e := ends_calls H (slStep (query r) seed site) (fun _ _ _ => rfl) 0 (twDigits msg) (vs.take 35)
  rw [twDigits_length] at e
  simp only [xmss,bind_calls,tweak,map_calls,hash_calls,climb_calls H (slParent (query r) seed site.position) (fun _ _ _ _ => rfl)]
  omega

theorem tw_sum (msg : Node) : (twDigits msg).sum ≤ 525 := by
  have le (xs : List Nat) (h : ∀ x ∈ xs, x ≤ 15) : xs.sum ≤ 15*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := h x List.mem_cons_self
      have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.sum_cons,List.length_cons,Nat.mul_succ]; omega
  have bound (v n : Nat) {x} (hx : x ∈ digits v 4 n) : x ≤ 15 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have := Nat.mod_lt (v >>> (4*i)) (by decide : 0 < 2^4)
    omega
  simpa using le (twDigits msg) (fun x hx => (List.mem_append.mp hx).elim (bound _ _) (bound _ _))

theorem sign_layers (r seed sk msg ss) : calls H (signLayers (query r) seed sk msg ss) ≤ ss.length*288839 := by
  induction ss generalizing msg with
  | nil => simp [Oracle.signLayers]
  | cons s ss ih =>
    let cs := chains (slSecret (query r) seed sk s) (slStep (query r) seed s) 0 (twDigits msg)
    let pa := path (slLeaf (query r) seed sk s.position) (slParent (query r) seed s.position) 0 s.keypair Params.xmssHeight
    have cp := chain_calls H (slSecret (query r) seed sk s) (slStep (query r) seed s) (fun _ => rfl) (fun _ _ _ => rfl) 0 (twDigits msg)
    have hs := tw_sum msg
    rw [twDigits_length] at cp
    have pp := path_calls H _ (slParent (query r) seed s.position) 561 (sl_leaf H r seed sk s.position) (fun _ _ _ _ => rfl) 0 s.keypair Params.xmssHeight
    change calls H pa + 562 ≤ 287744 at pp
    have len : ((cs.read H ++ pa.read H).drop 35).length = 9 := by
      simp [cs,pa,chain_size,path_size,Params.xmssHeight]
    have xm := xmss_calls H r seed s msg (cs.read H ++ pa.read H)
    rw [len] at xm
    simp only [Oracle.signLayers,bind_calls,map_calls,List.length_cons,Nat.succ_mul]
    generalize hm : Query.read H (xmss _ _ _ _ _) = root
    have tailBound := ih root
    change calls H cs = _ at cp
    simp only [pure_calls,Nat.add_zero]
    change calls H cs + (calls H pa + (calls H (xmss (query r) seed s msg (cs.read H ++ pa.read H)) + _)) ≤ _
    omega

theorem fors_open (r seed sk s i) : calls H (forsOpen (query r) seed sk s i) ≤ 24574 := by
  let leaf := fun (j : Nat) => do
    let v ← tweak (query r) seed s.position (.forsPrf s.keypair.toUInt32 j.toUInt32) sk.val
    forsHash (query r) seed s 0 j v.val
  have leafBound (j) : calls H (leaf j) ≤ 2 := Nat.le_refl 2
  have p := path_calls H leaf (forsParent (query r) seed s) 2 leafBound
    (fun _ _ _ _ => rfl) 0 i Params.forsHeight
  change calls H (path leaf (forsParent (query r) seed s) 0 i Params.forsHeight) + 3 ≤ 24576 at p
  have bound : calls H (path leaf (forsParent (query r) seed s) 0 i Params.forsHeight) ≤ 24573 := by omega
  have tweakCost (p role payload) : calls H (tweak (query r) seed p role payload) = 1 := rfl
  simp only [Oracle.forsOpen,bind_calls,pure_calls,Nat.add_zero,tweakCost]
  exact Nat.add_le_add_left bound 1

theorem forest_calls (r seed s is vs) : calls H (Oracle.forest (query r) seed s is vs) ≤ 14*is.length := by
  induction is generalizing vs with
  | nil => simp [Oracle.forest]
  | cons i is ih =>
    cases vs with
    | nil => simp [Oracle.forest]
    | cons v vs =>
      simp only [Oracle.forest,bind_calls,map_calls,pure_calls,Nat.add_zero,forsHash,tweak,hash_calls,climb_calls H (forsParent (query r) seed s) (fun _ _ _ _ => rfl),
        List.length_cons,Nat.mul_succ,List.length_take]
      have := ih (vs.drop Params.forsHeight)
      change _ + (min 13 _ + _) ≤ _
      omega

def slCap := 1690080

private theorem sl_tail (r : Phase) (k : StatefulSecretKey) (sel : Selection) (rv : Node)
    (count : sel.indices.length = 10) :
    calls H (do
      let fs ← sel.indices.mapM (Oracle.forsOpen (query r) k.publicKey.seed k.skSeed sel.bottom)
      let root ← recoverForest (query r) k.publicKey.seed sel fs.flatten
      let ht ← Oracle.signLayers (query r) k.publicKey.seed k.skSeed root sel.sites
      return 255 :: (rv.val ++ ((fs.flatten.flatMap Subtype.val) ++ ht.flatMap Subtype.val))) ≤ 1690076 := by
  have fs := mapM_calls H sel.indices (Oracle.forsOpen (query r) k.publicKey.seed k.skSeed sel.bottom)
    24574 (fors_open H r _ _ _)
  rw [count] at fs
  have fr (sig) : calls H (recoverForest (query r) k.publicKey.seed sel sig) ≤ 141 := by
    simp only [recoverForest,bind_calls,tweak,map_calls,hash_calls]
    have h := forest_calls H r k.publicKey.seed sel.bottom sel.indices sig
    rw [count] at h
    exact Nat.add_le_add_right h 1
  have layers (msg) : calls H (Oracle.signLayers (query r) k.publicKey.seed k.skSeed msg sel.sites) ≤ 1444195 := by
    simpa only [Selection.sites,List.length_map,List.length_range,Params.layers] using sign_layers H r k.publicKey.seed k.skSeed msg sel.sites
  simp only [bind_calls,map_calls,pure_calls,Nat.add_zero]
  exact Nat.add_le_add fs (Nat.add_le_add (fr _) (layers _))

theorem sl_sign (r k f rand) : calls H (slSign (query r) k f rand) ≤ slCap := by
  have mac (a z) : calls H (hmac (query r) a z) = 2 := rfl
  have selCost (rv) : calls H (selection (query r) k.publicKey rv f) = 2 := rfl
  have len (rv) : ((selection (query r) k.publicKey rv f).read H).indices.length = 10 := by
    simp only [selection,shrincs_audit,selectDigest,List.length_mapIdx,digits_length]
  unfold slSign
  rw [bind_calls,mac,bind_calls,selCost]
  exact Nat.add_le_add_left (Nat.add_le_add_left (sl_tail H r k _ _ (len _)) 2) 2

end Shrincs.Security.Work
