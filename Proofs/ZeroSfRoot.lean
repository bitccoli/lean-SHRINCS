import Proofs.BadSeedMass
import Statements.Binding
import Statements.BitcoinProfiles

namespace Shrincs.Security.ROM.ZeroSfRoot
open Shared Replay DigestSpace FirstHidden Grinding
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
attribute [local irreducible] domain Grinding.draws

/-- Fixed 16-byte all-zero `sf_root` sentinel prescribed by `SHRINCS.md` R1 L321
    for stateless-only keys (`FND-000853`). -/
def zeroNode : Node := ⟨List.replicate 16 0, by simp⟩

/-- Key derived from 384-bit entropy with `sfRoot = zeros(16)` and no FXMSS tree. -/
def zeroSfKeyFromTape [HashSemantics] (layout : Layout) (e : Fin (2^384)) : StatefulSecretKey :=
  let node := fun v => (⟨beBytes 16 v, beBytes_length ..⟩ : Node)
  let sk := node (e.val / 2^256)
  let prf := node (e.val / 2^128)
  let seed := node e.val
  ⟨sk, prf, layout, ⟨seed, Stateless.root seed sk, zeroNode⟩⟩

/-- Key-generation query program for `sf_root = 0^16`: only `slRoot` is generated. -/
def zeroSfKeyGen (layout : Layout) (e : Fin (2^384)) : Query StatefulSecretKey := do
  let node := fun v => (⟨beBytes 16 v, beBytes_length ..⟩ : Node)
  let sk := node (e.val / 2^256)
  let prf := node (e.val / 2^128)
  let seed := node e.val
  let sl ← Oracle.tree (Oracle.slLeaf (query .keygen) seed sk ⟨4, 0⟩)
    (Oracle.slParent (query .keygen) seed ⟨4, 0⟩) Params.xmssHeight 0
  return ⟨sk, prf, layout, ⟨seed, sl, zeroNode⟩⟩

private theorem read_tree_id [HashSemantics] (leaf : Nat → Query Node)
    (parent : Nat → Nat → Node → Node → Query Node) (h i : Nat) :
    (Oracle.tree leaf parent h i).read evalHash =
      Oracle.tree (m := Id) (fun j => (leaf j).read evalHash)
        (fun n j x y => (parent n j x y).read evalHash) h i := by
  induction h generalizing i with
  | zero => exact rfl
  | succ h ih => simp only [Oracle.tree, read_bind, id_bind, ih]

theorem read_zeroSfKeyGen [HashSemantics] (layout : Layout) (e : Fin (2^384)) :
    (zeroSfKeyGen layout e).read evalHash = zeroSfKeyFromTape layout e := by
  simp only [zeroSfKeyGen, zeroSfKeyFromTape, Stateless.root, Stateless.xmssRoot,
    read_bind, read_pure, read_tree_id]
  have hleaf : ∀ seed sk p,
      (fun j => (Oracle.slLeaf (query .keygen) seed sk p j).read evalHash) =
      Stateless.xmssLeaf seed sk p := by
    intro seed sk p; funext j
    have hmapM : ∀ (xs : List Nat) (f : Nat → Query Node),
        (xs.mapM f).read evalHash = xs.map (fun x => (f x).read evalHash) := by
      intro xs f
      induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.mapM_cons, read_bind, read_pure, ih, List.map_cons]
    have hw : ∀ c n k x,
        (WotsC.walk (Oracle.slStep (query .keygen) seed ⟨p, j⟩ c) k x n).read evalHash =
        WotsC.walk (Stateless.chainStep seed ⟨p, j⟩ c) k x n := by
      intro c n
      induction n with
      | zero => intro k x; rfl
      | succ n ihn =>
        intro k x
        simp only [WotsC.walk, read_bind, id_bind, ihn]
        rfl
    have htips :
        ((List.range 35).mapM fun c => do
            let x ← Oracle.slSecret (query .keygen) seed sk ⟨p, j⟩ c
            let __do_lift ← WotsC.walk (Oracle.slStep (query .keygen) seed ⟨p, j⟩ c) 0 x 15
            pure __do_lift).read evalHash =
        List.map (fun c => WotsC.walk (Stateless.chainStep seed ⟨p, j⟩ c) 0
          (Stateless.chainSecret seed sk ⟨p, j⟩ c) 15) (List.range 35) := by
      rw [hmapM]
      congr 1
    unfold Oracle.slLeaf
    simp only [read_bind, Oracle.tweak, read_map, read_query]
    rw [htips]
    rfl
  have hpar : ∀ seed p,
      (fun h i l r => (Oracle.slParent (query .keygen) seed p h i l r).read evalHash) =
      Stateless.xmssBranch seed p := by
    intro seed p; funext h i l r; rfl
  simp only [hleaf, hpar]
  have heq_tree : ∀ lf br h i,
      Oracle.tree (m := Id) lf br h i = Merkle.value lf br h i := by
    intro lf br h; induction h with
    | zero => intro i; rfl
    | succ h ih => intro i; simp only [Oracle.tree, Merkle.value, id_bind, ih]
  rw [heq_tree]

-- Section 1: Domain separation under `sfRoot = zeroNode` and `goodSeedConst`.

private theorem paddedSeed_middle_zero (seed : Node) :
    ((paddedSeed seed).drop 16).take 16 = List.replicate 16 0 := by
  have hs : seed.val.length = 16 := seed.property
  simp only [paddedSeed]
  rw [List.drop_append, List.drop_of_length_le (by omega), hs, Nat.sub_self, List.drop_zero,
    List.nil_append, List.take_replicate, Nat.min_eq_left (by decide)]

private theorem addressBytes_len (p : Position) (sr : StatefulRole) :
    (addressBytes p sr).length = 22 := by
  have hp : p.bytes.length = 9 := by
    simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes]
  have hu (x : UInt32) : (LeanSVM.Sha256.u32ToBeBytes x).length = 4 := by
    simp [LeanSVM.Sha256.u32ToBeBytes]
  cases sr <;> simp [addressBytes, packAddress, StatefulRole.fields, hp, hu]

theorem stateful_ne_stateless_domain (seed : Node) (p q : Position)
    (sr : StatefulRole) (slr : StatelessRole) (a b : Bytes) :
    paddedSeed seed ++ addressBytes p sr ++ a ≠
      paddedSeed seed ++ statelessAddressBytes q slr ++ b :=
  Binding.addressed_domains_disjoint seed p q sr slr a b

theorem stateful_ne_slHmac_domain (seed prf : Node) (p : Position) (sr : StatefulRole)
    {xorByte : UInt8} (hxor : xorByte = 0x36 ∨ xorByte = 0x5c) (a tail : Bytes) :
    paddedSeed seed ++ addressBytes p sr ++ a ≠
      ((prf.val ++ List.replicate 48 (0 : UInt8)).map (· ^^^ xorByte)) ++ tail := by
  intro h
  have h16 := congrArg (fun xs => (xs.drop 16).take 16) h
  have hps : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  have hL : (((paddedSeed seed ++ addressBytes p sr ++ a).drop 16).take 16) =
      List.replicate 16 0 := by
    rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop, hps]; omega)]
    exact paddedSeed_middle_zero seed
  have hprf : prf.val.length = 16 := prf.property
  have hk : ((prf.val ++ List.replicate 48 (0 : UInt8)).map (· ^^^ xorByte)).length = 64 := by
    simp [hprf]
  have hR : (((((prf.val ++ List.replicate 48 (0 : UInt8)).map (· ^^^ xorByte)) ++ tail).drop 16).take 16) =
      List.replicate 16 xorByte := by
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop, hk]; omega),
      List.map_append, List.drop_append, List.drop_of_length_le (by simp [hprf]),
      List.length_map, hprf, Nat.sub_self, List.drop_zero, List.nil_append,
      List.map_replicate, List.take_replicate, Nat.min_eq_left (by decide)]
    rcases hxor with rfl | rfl <;> rfl
  rw [hL, hR] at h16
  have h0 : (0 : UInt8) = xorByte := by
    have := congrArg List.head? h16
    simpa using this
  rcases hxor with rfl | rfl <;> contradiction

theorem stateful_ne_slSelectInner_domain {seed r slRoot : Node}
    (hgood : goodSeedConst seed) (p : Position) (sr : StatefulRole) (a framed : Bytes) :
    paddedSeed seed ++ addressBytes p sr ++ a ≠ r.val ++ seed.val ++ slRoot.val ++ framed := by
  intro h
  have h16 := congrArg (fun xs => (xs.drop 16).take 16) h
  have hps : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  have hL : (((paddedSeed seed ++ addressBytes p sr ++ a).drop 16).take 16) =
      List.replicate 16 0 := by
    rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop, hps]; omega)]
    exact paddedSeed_middle_zero seed
  have hr : r.val.length = 16 := r.property
  have hs : seed.val.length = 16 := seed.property
  have hR : (((r.val ++ seed.val ++ slRoot.val ++ framed).drop 16).take 16) = seed.val := by
    simp only [List.append_assoc]
    rw [List.drop_append, List.drop_of_length_le (by omega), hr, Nat.sub_self, List.drop_zero,
      List.nil_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [hL, hR] at h16
  exact hgood.1 h16.symm

theorem stateful_ne_slSelectOuter_domain (seed r : Node) (inner : Digest)
    (p : Position) (sr : StatefulRole) (a : Bytes) :
    paddedSeed seed ++ addressBytes p sr ++ a ≠ r.val ++ inner.val ++ [0, 0, 0, 0] := by
  intro h
  have hl := congrArg List.length h
  have hps : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  have haddr := addressBytes_len p sr
  have hr : r.val.length = 16 := r.property
  have hi : inner.val.length = 32 := inner.property
  simp only [List.length_append, hps, haddr, hr, hi, List.length_cons, List.length_nil] at hl
  omega

-- Section 2: Open stateful verification branch under `sf_root = 0^16` (`FND-000853`).

private theorem parentHash_query_input [HashSemantics] (role : Phase) (seed : Node)
    (l r : Node) (pos : Position) :
    paddedSeed seed ++ addressBytes pos .tree ++ (l.val ++ r.val) ∈
      inputs evalHash (parentHash (query role) seed pos l r) := by
  change paddedSeed seed ++ addressBytes pos .tree ++ (l.val ++ r.val) ∈
    inputs evalHash (truncate16 <$> query role (paddedSeed seed ++ addressBytes pos .tree ++ (l.val ++ r.val)))
  rw [inputs_map]
  exact List.mem_cons_self

private theorem rootFromPath_nonempty_parent_input [HashSemantics]
    (role : Phase) (seed : Node) (p : Position) (node sib : Node) (rest : List Node) :
    ∃ (parent : Position) (l r : Node),
      let a := paddedSeed seed ++ addressBytes parent .tree ++ (l.val ++ r.val)
      rootFromPath evalHash seed p node (sib :: rest) = truncate16 (evalHash a) ∧
      a ∈ inputs evalHash (rootFromPath (query role) seed p node (sib :: rest)) := by
  induction rest generalizing p node sib with
  | nil =>
    let parent : Position := ⟨p.height + 1, p.index >>> 1⟩
    by_cases hbit : (p.index &&& 1 == 0) = true
    · refine ⟨parent, node, sib, ?_, ?_⟩
      · simp only [rootFromPath, hbit, ↓reduceIte, bind, pure]
        rfl
      · simp only [rootFromPath, hbit, ↓reduceIte, inputs_bind]
        exact List.mem_append_left _ (parentHash_query_input role seed node sib parent)
    · refine ⟨parent, sib, node, ?_, ?_⟩
      · simp only [rootFromPath, hbit, Bool.false_eq_true, ↓reduceIte, bind, pure]
        rfl
      · simp only [rootFromPath, hbit, Bool.false_eq_true, ↓reduceIte, inputs_bind]
        exact List.mem_append_left _ (parentHash_query_input role seed sib node parent)
  | cons next sibs ih =>
    let parent : Position := ⟨p.height + 1, p.index >>> 1⟩
    by_cases hbit : (p.index &&& 1 == 0) = true
    · let step := parentHash evalHash seed parent node sib
      obtain ⟨parent', l, r, heval, hmem⟩ := ih parent step next
      refine ⟨parent', l, r, ?_, ?_⟩
      · simp only [rootFromPath, hbit, ↓reduceIte, id_bind]
        exact heval
      · have hstepRead : (parentHash (query role) seed parent node sib).read evalHash = step := by
          change (truncate16 <$> query role _).read evalHash = _
          rw [read_map]
          rfl
        simp only [rootFromPath, hbit, ↓reduceIte, inputs_bind]
        rw [hstepRead]
        exact List.mem_append_right _ hmem
    · let step := parentHash evalHash seed parent sib node
      obtain ⟨parent', l, r, heval, hmem⟩ := ih parent step next
      refine ⟨parent', l, r, ?_, ?_⟩
      · simp only [rootFromPath, hbit, Bool.false_eq_true, ↓reduceIte, id_bind]
        exact heval
      · have hstepRead : (parentHash (query role) seed parent sib node).read evalHash = step := by
          change (truncate16 <$> query role _).read evalHash = _
          rw [read_map]
          rfl
        simp only [rootFromPath, hbit, Bool.false_eq_true, ↓reduceIte, inputs_bind]
        rw [hstepRead]
        exact List.mem_append_right _ hmem

private theorem parseStateful_path_nonempty {sig : Bytes} {s : StatefulSignature}
    (hs : parseStateful sig = some s) : s.path ≠ [] := by
  cases sig with
  | nil => cases hs
  | cons _ _ =>
    have wf := (stateful_bytes_parsed hs).1
    intro hnil
    have h1 := wf.1
    have h2 := wf.2.2.2
    rw [hnil] at h2
    simp at h2
    omega

private theorem read_chainHash_id [HashSemantics] (role : Phase) (seed : Node) (p : Position)
    (c j : UInt32) (v : Node) :
    (chainHash (query role) seed p c j v).read evalHash =
      chainHash (m := Id) evalHash seed p c j v := by
  change (truncate16 <$> query role _).read evalHash = _
  rw [read_map]
  rfl

private theorem read_endpoints_id [HashSemantics] (role : Phase) (seed : Node) (p : Position)
    (c : Nat) (ds : List Nat) (vs : List Node) :
    (WotsC.endpoints (fun i j x => chainHash (query role) seed p i.toUInt32 j.toUInt32 x) c ds vs).read evalHash =
      WotsC.endpoints (m := Id) (fun i j x => chainHash evalHash seed p i.toUInt32 j.toUInt32 x) c ds vs := by
  induction ds generalizing c vs with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [WotsC.endpoints, read_bind, id_bind]
      have hw : ∀ n j x,
          (WotsC.walk (fun j' x' => chainHash (query role) seed p c.toUInt32 j'.toUInt32 x') j x n).read evalHash =
          WotsC.walk (m := Id) (fun j' x' => chainHash evalHash seed p c.toUInt32 j'.toUInt32 x') j x n := by
        intro n
        induction n with
        | zero => intro j x; rfl
        | succ n ihn =>
          intro j x
          simp only [WotsC.walk, read_bind, id_bind, read_chainHash_id, ihn]
      simp only [hw, ih, read_pure]
      rfl

private theorem read_recover_id [HashSemantics] (role : Phase) (seed : Node) (p : Position)
    (msg : Digest) (c : UInt16) (vs : List Node) :
    (WotsC.recover (query role) seed p msg c vs).read evalHash =
      WotsC.recover (m := Id) evalHash seed p msg c vs := by
  simp only [WotsC.recover, grindHash, read_bind, read_map, read_query, id_bind, id_map]
  cases wotsDigits (truncate16 (evalHash (grindInput seed p msg c))) with
  | none => rfl
  | some ds =>
    dsimp only
    by_cases hlen : vs.length ≠ ds.length
    · have hb : (vs.length != ds.length) = true := bne_iff_ne.mpr hlen
      simp only [hb, ↓reduceIte, read_pure]
      rfl
    · have hlen' : vs.length = ds.length := Classical.not_not.mp hlen
      have hb : (vs.length != ds.length) = false := by simp [hlen']
      simp only [hb, Bool.false_eq_true, ↓reduceIte, read_bind, read_endpoints_id]
      cases sized Params.chainBytes (List.flatMap Subtype.val
          (WotsC.endpoints (fun i j x => chainHash evalHash seed p i.toUInt32 j.toUInt32 x) 0 ds vs)) with
      | error _ => rfl
      | ok payload =>
        simp only [read_bind, read_pure]
        congr 1

theorem verifyStateful_zeroSf_preimage_input [HashSemantics]
    {msg sig ctx : Bytes} {pk : StatefulPublicKey}
    (hz : pk.sfRoot = zeroNode)
    (ok : verifyStateful msg sig ctx pk.bytes = true) :
    ∃ a ∈ inputs evalHash (verifyStatefulWith (query .verification) msg sig ctx pk.bytes),
      truncate16 (evalHash a) = zeroNode := by
  unfold verifyStateful verifyStatefulWith at ok
  simp only [bind, pure, Id.run] at ok
  by_cases hctx : ctx.length > 255
  · simp [hctx] at ok
  · simp only [hctx, ↓reduceIte] at ok
    cases hpk : StatefulPublicKey.parse pk.bytes with
    | none => simp [hpk] at ok
    | some key =>
      have hkey : key = pk := Option.some.inj (hpk.symm.trans (parse_publicKey pk))
      subst hkey
      simp only [hpk] at ok
      cases hs : parseStateful sig with
      | none => simp [hs] at ok
      | some s =>
        simp only [hs] at ok
        cases hf : boundMessage ctx key.slRoot msg with
        | error _ => simp [hf] at ok
        | ok framed =>
          simp only [hf] at ok
          cases hr : WotsC.recover evalHash key.seed s.position
              (messageHash evalHash s.randomizer key.seed key.sfRoot s.position framed)
              s.counter s.chains with
          | none => simp [hr] at ok
          | some leaf =>
            simp only [hr, beq_iff_eq] at ok
            have hne := parseStateful_path_nonempty hs
            cases hpath : s.path with
            | nil => exact False.elim (hne hpath)
            | cons sib rest =>
              obtain ⟨parent, l, r, heval, hin⟩ :=
                rootFromPath_nonempty_parent_input .verification key.seed s.position leaf sib rest
              rw [hpath] at ok
              rw [heval] at ok
              refine ⟨_, ?_, Subtype.ext (ok.trans (congrArg Subtype.val hz))⟩
              unfold verifyStatefulWith
              simp only [hctx, ↓reduceIte, hpk, hs, hf, inputs_bind]
              have hmsg :
                  (messageHash (query .verification) s.randomizer key.seed key.sfRoot s.position framed).read evalHash =
                    messageHash evalHash s.randomizer key.seed key.sfRoot s.position framed := by
                simp only [messageHash, read_bind, read_query, id_bind]
              have hrec :
                  (WotsC.recover (query .verification) key.seed s.position
                    (messageHash evalHash s.randomizer key.seed key.sfRoot s.position framed)
                    s.counter s.chains).read evalHash = some leaf := by
                rw [read_recover_id]
                exact hr
              apply List.mem_append_right
              rw [hmsg]
              apply List.mem_append_right
              rw [hrec]
              simp only [hpath, inputs_bind]
              exact List.mem_append_left _ hin

-- Section 3: Sampled `zeroSf` game and unconditional stateful-branch bound (`FND-000853`).

def zeroSfGame (l : Layout) (b : Budget) (A : Adversary n) (e : Fin (2^384)) (r : Fin n) :
    Query Output := do
  let k ← zeroSfKeyGen l e
  let out ← interact k b (b.stateful + b.stateless + b.hash + 1) {} (A r k.publicKey.bytes)
  finish k.publicKey out

noncomputable def zeroSfStatefulWin (l : Layout) (b : Budget) (A : Adversary n)
    (w : Trial n) : Bool := by
  classical
  exact match (zeroSfGame l b A w.1 w.2.1).sample ⟨[], w.2.2⟩ with
    | some (out, _, last) =>
      match out.2 with
      | some (t, x, true) =>
        @within (world last) b out.1 t x && t.fresh x && decide (x.signature.head? ≠ some 255)
      | _ => false
    | none => false

private theorem interact_verify_inputs [HashSemantics] {k b fuel t a u x}
    (runEq : (interact k b fuel t a).read evalHash = some (u, x, true)) :
    inputs evalHash (Oracle.verify (query .verification) x.message x.signature x.context k.publicKey.bytes) ⊆
      inputs evalHash (interact k b fuel t a) := by
  induction fuel generalizing t a with
  | zero => cases runEq
  | succ n ih =>
    cases a with
    | finish z =>
      simp only [interact, read_bind, read_verify, Oracle.verify_sha256, read_pure,
        Option.some.injEq, Prod.mk.injEq] at runEq
      rcases runEq with ⟨rfl, rfl, _⟩
      simp only [interact, inputs_bind]
      exact List.subset_append_left _ _
    | hash bs next =>
      simp only [interact] at runEq ⊢
      split at runEq
      · cases runEq
      · rename_i lim
        simp only [lim, ↓reduceIte, inputs_bind, read_query] at runEq ⊢
        exact List.Subset.trans (ih runEq) (List.subset_append_right _ _)
    | sign req next =>
      simp only [interact] at runEq ⊢
      generalize er : (if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet, none)) = res at runEq ⊢
      split at runEq
      · cases runEq
      · rename_i lim
        simp only [lim, Bool.false_eq_true, ↓reduceIte, read_bind, read_sign, Oracle.sign_sha256,
          inputs_bind] at runEq ⊢
        exact List.Subset.trans (ih runEq) (List.subset_append_right _ _)

private theorem zeroSfGame_stateful_hit_tape {l : Layout} {b : Budget} {A : Adversary n}
    {w : Trial n} (hwin : zeroSfStatefulWin l b A w = true) :
    ∃ d ∈ w.2.2, truncate16 d = zeroNode := by
  classical
  rcases w with ⟨e, r, ds⟩
  cases hrun : (zeroSfGame l b A e r).sample ⟨[], ds⟩ with
  | none => simp [zeroSfStatefulWin, hrun] at hwin
  | some res =>
    rcases res with ⟨⟨pk, out⟩, tr, last⟩
    cases out with
    | none => simp [zeroSfStatefulWin, hrun] at hwin
    | some val =>
      rcases val with ⟨t, x, ok⟩
      cases ok with
      | false => simp [zeroSfStatefulWin, hrun] at hwin
      | true =>
        simp only [zeroSfStatefulWin, hrun, Bool.and_eq_true, decide_eq_true_eq] at hwin
        rcases hwin with ⟨⟨_, _⟩, htag⟩
        letI : HashSemantics := world last
        have hau : (zeroSfGame l b A e r).audit evalHash = ((pk, some (t, x, true)), tr) :=
          sampled_audit hrun
        have hread : (zeroSfGame l b A e r).read evalHash = (pk, some (t, x, true)) := by
          rw [← audit_read, hau]
        have hk : (zeroSfKeyGen l e).read evalHash = zeroSfKeyFromTape l e :=
          read_zeroSfKeyGen l e
        simp only [zeroSfGame, finish, read_bind, hk] at hread
        cases hint : (interact (zeroSfKeyFromTape l e) b (b.stateful + b.stateless + b.hash + 1) {}
            (A r (zeroSfKeyFromTape l e).publicKey.bytes)).read evalHash with
        | none =>
          simp only [hint, read_pure] at hread
          cases hread
        | some ires =>
          rcases ires with ⟨t', x', ok'⟩
          cases ok' with
          | false =>
            simp only [hint, read_pure] at hread
            cases hread
          | true =>
            simp only [hint, read_bind, read_pure, Prod.mk.injEq, Option.some.injEq] at hread
            rcases hread with ⟨rfl, htx⟩
            rcases htx with ⟨rfl, rfl, _⟩
            have hres := (interact_result (zeroSfKeyFromTape l e) b
              (b.stateful + b.stateless + b.hash + 1) {}
              (A r (zeroSfKeyFromTape l e).publicKey.bytes)).symm.trans hint
            cases hp : run (zeroSfKeyFromTape l e) b (b.stateful + b.stateless + b.hash + 1) {}
                (A r (zeroSfKeyFromTape l e).publicKey.bytes) with
            | none => simp [hp] at hres
            | some rx =>
              simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hres
              have hver : Shrincs.verify x'.message x'.signature x'.context
                  (zeroSfKeyFromTape l e).publicKey.bytes = true := by
                simpa [hres.2.1] using hres.2.2.symm
              have hsf : verifyStateful x'.message x'.signature x'.context
                  (zeroSfKeyFromTape l e).publicKey.bytes = true := by
                unfold Shrincs.verify at hver
                cases hsig : x'.signature with
                | nil => simpa [hsig] using hver
                | cons hd tl =>
                  have hne : hd ≠ 255 := by
                    intro heq; apply htag; simp [hsig, heq]
                  rw [hsig] at hver
                  split at hver
                  · rename_i heq
                    exact False.elim (hne (by cases heq; rfl))
                  · exact hver
              have hz : (zeroSfKeyFromTape l e).publicKey.sfRoot = zeroNode := rfl
              obtain ⟨a, ha_ver, hzero⟩ := verifyStateful_zeroSf_preimage_input hz hsf
              have hsub_ver :
                  inputs evalHash (Oracle.verify (query .verification) x'.message x'.signature x'.context
                    (zeroSfKeyFromTape l e).publicKey.bytes) ⊆
                  inputs evalHash (zeroSfGame l b A e r) := by
                simp only [zeroSfGame, inputs_bind, hk]
                apply List.Subset.trans (interact_verify_inputs hint)
                apply List.Subset.trans (List.subset_append_left _ _) (List.subset_append_right _ _)
              have ha_or :
                  inputs evalHash (verifyStatefulWith (query .verification) x'.message x'.signature
                    x'.context (zeroSfKeyFromTape l e).publicKey.bytes) =
                  inputs evalHash (Oracle.verify (query .verification) x'.message x'.signature x'.context
                    (zeroSfKeyFromTape l e).publicKey.bytes) := by
                unfold Oracle.verify
                cases hsig : x'.signature with
                | nil => rfl
                | cons hd tl =>
                  have hne : hd ≠ 255 := by
                    intro heq; apply htag; simp [hsig, heq]
                  split
                  · rename_i heq
                    exact False.elim (hne (by cases heq; rfl))
                  · rfl
              have ha_game : a ∈ inputs evalHash (zeroSfGame l b A e r) :=
                hsub_ver (ha_or ▸ ha_ver)
              have hau' : (zeroSfGame l b A e r).audit evalHash =
                  (((zeroSfKeyFromTape l e).publicKey, some (t', x', true)), tr) := hau
              simp only [inputs, hau'] at ha_game
              obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp ha_game
              have hmem_ans := (sample_facts hrun).1 ent hent
              have heq_out : (world last).digest ent.input = ent.output := by
                change (last.answers.lookup ent.input).getD _ = ent.output
                rw [(sample_lookup hrun).1 ent hent]
                rfl
              have htape : last.tape = ds := (sample_facts hrun).2.2
              have hd_mem : ent.output ∈ ds := by
                rw [← htape]
                unfold Table.tape
                apply List.mem_append_left
                rw [List.mem_reverse]
                exact List.mem_map_of_mem (f := Prod.snd) hmem_ans
              exact ⟨ent.output, hd_mem, heq_out ▸ hzero⟩

private theorem length_flatMap_finRange {α β : Type} (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs.flatMap fun x => ys.map (f x)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih,
      Nat.succ_mul, Nat.add_comm]

private theorem tapes_length (coins : Nat) : (tapes coins).length = 2^384 * coins := by
  unfold tapes
  rw [length_flatMap_finRange]
  simp [List.length_finRange]

theorem zeroSf_stateful_branch_bound
    (l : Layout) (b : Budget) (A : Adversary coins) (q : Nat) :
    (jointWorlds coins q).countP (zeroSfStatefulWin l b A) * domain.length ≤
      total coins q * (q * 2^128) := by
  let bad : Unit → Digest → Bool := fun _ d => decide (truncate16 d = zeroNode)
  have hcap : ∀ s : Unit, domain.countP (bad s) ≤ 2^128 := fun _ => prefix_fiber zeroNode
  have hadapt := Probability.adaptive_hits domain bad (fun _ _ => ()) (2^128) hcap () q
  have hits_eq : ∀ ds : List Digest,
      Probability.hits bad (fun _ _ => ()) () ds =
        ds.any (fun d => decide (truncate16 d = zeroNode)) := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d ds ih => simp [Probability.hits, bad, ih]
  have hds :
      (draws domain q).countP (fun ds => ds.any (fun d => decide (truncate16 d = zeroNode))) *
        domain.length ≤ domain.length^q * (q * 2^128) := by
    have heq :
        (draws domain q).countP (fun ds => ds.any (fun d => decide (truncate16 d = zeroNode))) =
        (draws domain q).countP (Probability.hits bad (fun _ _ => ()) ()) := by
      apply List.countP_congr
      intro ds _
      simp [hits_eq ds]
    rw [heq]
    exact hadapt
  have hsub :
      (jointWorlds coins q).countP (zeroSfStatefulWin l b A) ≤
      (jointWorlds coins q).countP (fun w =>
        w.2.2.any (fun d => decide (truncate16 d = zeroNode))) := by
    apply List.countP_mono_left
    intro w _ hw
    obtain ⟨d, hd, hdz⟩ := zeroSfGame_stateful_hit_tape hw
    exact List.any_eq_true.mpr ⟨d, hd, decide_eq_true hdz⟩
  have hcount :
      (jointWorlds coins q).countP (fun w =>
        w.2.2.any (fun d => decide (truncate16 d = zeroNode))) =
      (tapes coins).length *
        (draws domain q).countP (fun ds => ds.any (fun d => decide (truncate16 d = zeroNode))) := by
    simp only [jointWorlds, List.countP_map, Function.comp_def]
    change ((tapes coins).flatMap fun er => (draws domain q).map (er, ·)).countP
        (fun pair : (Fin (2^384) × Fin coins) × List Digest =>
          pair.2.any (fun d => decide (truncate16 d = zeroNode))) = _
    induction tapes coins with
    | nil => simp
    | cons er ers ih =>
      simp only [List.flatMap_cons, List.countP_append, List.countP_map, List.length_cons,
        Nat.succ_mul]
      rw [ih]
      simp [Function.comp_def, Nat.add_comm]
  have hlen_tapes := tapes_length coins
  apply Nat.le_trans (Nat.mul_le_mul_right domain.length hsub)
  rw [hcount, Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left (tapes coins).length hds)
  rw [hlen_tapes, total, samples, domain_length]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  exact Nat.le_refl _

end Shrincs.Security.ROM.ZeroSfRoot
