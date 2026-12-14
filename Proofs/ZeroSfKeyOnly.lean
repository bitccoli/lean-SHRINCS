import Proofs.ZeroSfRoot
import Proofs.KeygenAddresses
import Proofs.GameWork
import Proofs.JointStopReduction

namespace Shrincs.Security.ROM.ZeroSfRoot
open Shared Replay DigestSpace FirstHidden Grinding
open scoped Classical

set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private theorem draws_len {α : Type} {D : List α} :
    ∀ {n : Nat} {xs : List α}, xs ∈ draws D n → xs.length = n
  | 0, xs, hx => by simp [Grinding.draws] at hx; subst hx; rfl
  | k + 1, xs, hx => by
    change xs ∈ D.flatMap (fun d => (draws D k).map (d :: ·)) at hx
    obtain ⟨d, _, hmem⟩ := List.mem_flatMap.mp hx
    obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp hmem
    simp [draws_len hys]

attribute [local irreducible] domain Grinding.draws Wallet.reserve List.finRange

abbrev zeroQueryBudget : Budget := ⟨0, 0, 65536⟩

-- Common small helpers

private theorem audit_pure_snd (H : Bytes → Digest) (x : α) :
    ((pure x : Query α).audit H).2 = [] := rfl

private theorem audit_map_snd (H : Bytes → Digest) (p : Query α) (f : α → β) :
    ((f <$> p).audit H).2 = (p.audit H).2 := by
  change ((p >>= fun a => pure (f a)).audit H).2 = _
  rw [audit_bind, audit_pure_snd, List.append_nil]

private theorem mapM_audit_snd_cons (H : Bytes → Digest) (f : α → Query β) (x : α) (xs : List α) :
    (((x :: xs).mapM f).audit H).2 = ((f x).audit H).2 ++ ((xs.mapM f).audit H).2 := by
  rw [List.mapM_cons, audit_bind, audit_bind]
  simp only [audit_pure_snd, List.append_nil]

private theorem list_sum_le_of_forall {α : Type} (xs : List α) (f : α → Nat) (M : Nat)
    (h : ∀ x ∈ xs, f x ≤ M) : (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hrest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem countP_or_le_add {α : Type} (xs : List α) (f g : α → Bool) :
    xs.countP (fun z => f z || g z) ≤ xs.countP f + xs.countP g := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    cases hf : f z <;> cases hg : g z <;> simp [hf, hg] <;> omega

private theorem countP_any_le_sum {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) :
    xs.countP (fun x => ys.any (p x)) ≤ (ys.map fun y => xs.countP fun x => p x y).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact Nat.le_trans (countP_or_le_add xs (fun x => p x y) (fun x => ys.any (p x)))
      (Nat.add_le_add_left ih _)

private theorem hits_const_eq_any {α : Type} (f : α → Bool) (xs : List α) :
    Probability.hits (fun (_ : Unit) x => f x) (fun _ _ => ()) () xs = xs.any f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Probability.hits, ih]

theorem mem_jointWorlds_draws_len {coins q : Nat} {w : Trial coins}
    (hw : w ∈ jointWorlds coins q) : w.2.2.length = q := by
  unfold jointWorlds experiments at hw
  rw [List.mem_map] at hw
  obtain ⟨⟨⟨e0, r0⟩, ds⟩, hpair, rfl⟩ := hw
  rw [List.mem_flatMap] at hpair
  obtain ⟨_, _, hdsMap⟩ := hpair
  rw [List.mem_map] at hdsMap
  obtain ⟨ds', hds', eqp⟩ := hdsMap
  have heq : ds' = ds := congrArg Prod.snd eqp
  subst heq
  exact draws_len hds'

-- Section 1: Stateless verification preimage hit on `pk.slRoot`.

private theorem slParent_query_input [HashSemantics] (role : Phase) (seed : Node)
    (p : Position) (h j : Nat) (l r : Node) :
    let a := paddedSeed seed ++ statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32) ++ (l.val ++ r.val)
    (Oracle.slParent (query role) seed p h j l r).read evalHash = truncate16 (evalHash a) ∧
      a ∈ inputs evalHash (Oracle.slParent (query role) seed p h j l r) := by
  refine ⟨rfl, ?_⟩
  change _ ∈ inputs evalHash (truncate16 <$> query role _)
  rw [inputs_map]
  exact List.mem_cons_self

private theorem climb_nonempty_input [HashSemantics] (role : Phase) (seed : Node)
    (p : Position) (h i : Nat) (v sib : Node) (rest : List Node) :
    ∃ a ∈ inputs evalHash (Oracle.climb (Oracle.slParent (query role) seed p) h i v (sib :: rest)),
      (Oracle.climb (Oracle.slParent (query role) seed p) h i v (sib :: rest)).read evalHash =
        truncate16 (evalHash a) := by
  induction rest generalizing h i v sib with
  | nil =>
    by_cases heven : i % 2 = 0
    · let inp := paddedSeed seed ++
        statelessAddressBytes p (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (v.val ++ sib.val)
      have hspec := slParent_query_input role seed p (h + 1) (i / 2) v sib
      refine ⟨inp, ?_, ?_⟩
      · simp only [Oracle.climb, heven, ↓reduceIte, inputs_bind]
        exact List.mem_append_left _ hspec.2
      · simp only [Oracle.climb, heven, ↓reduceIte, read_bind, read_pure]
        exact hspec.1
    · let inp := paddedSeed seed ++
        statelessAddressBytes p (.xmss (h + 1).toUInt32 (i / 2).toUInt32) ++ (sib.val ++ v.val)
      have hspec := slParent_query_input role seed p (h + 1) (i / 2) sib v
      refine ⟨inp, ?_, ?_⟩
      · simp only [Oracle.climb, heven, ↓reduceIte, inputs_bind]
        exact List.mem_append_left _ hspec.2
      · simp only [Oracle.climb, heven, ↓reduceIte, read_bind, read_pure]
        exact hspec.1
  | cons next rest ih =>
    by_cases heven : i % 2 = 0
    · let step := (Oracle.slParent (query role) seed p (h + 1) (i / 2) v sib).read evalHash
      obtain ⟨a, ha, hread⟩ := ih (h + 1) (i / 2) step next
      refine ⟨a, ?_, ?_⟩
      · simp only [Oracle.climb, heven, ↓reduceIte, inputs_bind]
        exact List.mem_append_right _ ha
      · simp only [Oracle.climb, heven, ↓reduceIte, read_bind]
        exact hread
    · let step := (Oracle.slParent (query role) seed p (h + 1) (i / 2) sib v).read evalHash
      obtain ⟨a, ha, hread⟩ := ih (h + 1) (i / 2) step next
      refine ⟨a, ?_, ?_⟩
      · simp only [Oracle.climb, heven, ↓reduceIte, inputs_bind]
        exact List.mem_append_right _ ha
      · simp only [Oracle.climb, heven, ↓reduceIte, read_bind]
        exact hread

private theorem xmss_nonempty_input [HashSemantics] (role : Phase) (seed : Node)
    (s : Stateless.Site) (msg : Node) (sig : List Node) (hlen : sig.length = 44) :
    ∃ a ∈ inputs evalHash (Oracle.xmss (query role) seed s msg sig),
      (Oracle.xmss (query role) seed s msg sig).read evalHash = truncate16 (evalHash a) := by
  have hdrop : (sig.drop 35).length = 9 := by simp [hlen]
  cases hd : sig.drop 35 with
  | nil => simp [hd] at hdrop
  | cons sib rest =>
    let leaf :=
      (Oracle.tweak (query role) seed s.position (.wotsPk s.keypair.toUInt32)
        (((WotsC.endpoints (Oracle.slStep (query role) seed s) 0
          (Stateless.twDigits msg) (sig.take 35)).read evalHash).flatMap Subtype.val)).read evalHash
    obtain ⟨a, ha, hclimb⟩ := climb_nonempty_input role seed s.position 0 s.keypair leaf sib rest
    refine ⟨a, ?_, ?_⟩
    · simp only [Oracle.xmss, inputs_bind]
      apply List.mem_append_right
      apply List.mem_append_right
      simpa only [hd] using ha
    · simp only [Oracle.xmss, read_bind]
      simpa only [hd] using hclimb

private theorem layers_nonempty_input [HashSemantics] (role : Phase) (seed : Node)
    (msg : Node) (sig : List Node) (s : Stateless.Site) (ss : List Stateless.Site)
    (hlen : sig.length = (s :: ss).length * 44) :
    ∃ a ∈ inputs evalHash (Oracle.layers (query role) seed msg sig (s :: ss)),
      (Oracle.layers (query role) seed msg sig (s :: ss)).read evalHash = truncate16 (evalHash a) := by
  induction ss generalizing s sig msg with
  | nil =>
    have hs44 : sig.length = 44 := by simpa using hlen
    have htake : (sig.take 44).length = 44 := by simp [hs44]
    obtain ⟨a, ha, hxmss⟩ := xmss_nonempty_input role seed s msg (sig.take 44) htake
    refine ⟨a, ?_, ?_⟩
    · simp only [Oracle.layers, inputs_bind]
      exact List.mem_append_left _ ha
    · simp only [Oracle.layers, read_bind, read_pure]
      exact hxmss
  | cons s' ss' ih =>
    have hdrop : (sig.drop 44).length = (s' :: ss').length * 44 := by
      simp only [List.length_drop, hlen, List.length_cons, Nat.succ_mul]
      omega
    obtain ⟨a, ha, hrest⟩ :=
      ih ((Oracle.xmss (query role) seed s msg (sig.take 44)).read evalHash) (sig.drop 44) s' hdrop
    refine ⟨a, ?_, ?_⟩
    · rw [Oracle.layers, inputs_bind]
      exact List.mem_append_right _ ha
    · rw [Oracle.layers, read_bind]
      exact hrest

theorem verifyStateless_preimage_input [HashSemantics]
    {msg ctx : Bytes} {body : Bytes} {pk : StatefulPublicKey}
    (ok : (Oracle.verify (query .verification) msg (255 :: body) ctx pk.bytes).read evalHash = true) :
    ∃ a ∈ inputs evalHash (Oracle.verify (query .verification) msg (255 :: body) ctx pk.bytes),
      truncate16 (evalHash a) = pk.slRoot := by
  unfold Oracle.verify at ok ⊢
  cases hpk : StatefulPublicKey.parse pk.bytes with
  | none =>
    simp [hpk, read_pure] at ok
  | some key =>
    have hkey : key = pk := Option.some.inj (hpk.symm.trans (parse_publicKey pk))
    subst hkey
    simp only [hpk] at ok
    cases hf : boundMessage ctx key.sfRoot msg with
    | error _ => simp [hf, read_pure] at ok
    | ok framed =>
      simp only [hf] at ok
      cases hs : parseStatelessBody body with
      | none => simp [hs, read_pure] at ok
      | some s =>
        simp only [hs, read_bind, read_pure, beq_iff_eq] at ok
        let sel := (Oracle.selection (query .verification) key s.r framed).read evalHash
        let root := (Oracle.recoverForest (query .verification) key.seed sel s.fors.val).read evalHash
        let s0 := Stateless.layerSite sel.tree sel.leaf 0
        let sRest :=
          [Stateless.layerSite sel.tree sel.leaf 1,
           Stateless.layerSite sel.tree sel.leaf 2,
           Stateless.layerSite sel.tree sel.leaf 3,
           Stateless.layerSite sel.tree sel.leaf 4]
        have hsites : sel.sites = s0 :: sRest := by
          simp [s0, sRest, Stateless.Selection.sites, Params.layers, List.range_succ]
        have hlen : s.ht.val.length = (s0 :: sRest).length * 44 := by
          simpa [s0, sRest] using s.ht.property
        obtain ⟨a, ha, hl⟩ := layers_nonempty_input .verification key.seed root s.ht.val s0 sRest hlen
        have hlay : inputs evalHash (Oracle.layers (query .verification) key.seed root s.ht.val sel.sites) =
            inputs evalHash (Oracle.layers (query .verification) key.seed root s.ht.val (s0 :: sRest)) := by
          rw [hsites]
        have hreadEq : (Oracle.layers (query .verification) key.seed root s.ht.val sel.sites).read evalHash =
            (Oracle.layers (query .verification) key.seed root s.ht.val (s0 :: sRest)).read evalHash := by
          rw [hsites]
        refine ⟨a, ?_, ?_⟩
        · simp only [hf, hs, inputs_bind]
          apply List.mem_append_right
          apply List.mem_append_right
          exact List.mem_append_left _ (hlay ▸ ha)
        · rw [hreadEq] at ok
          exact hl.symm.trans (Subtype.ext ok)

-- Section 2: `zeroSfKeyGen` input provenance and tape semantics.

private theorem statelessAddressBytes_length (p : Position) (role : StatelessRole) :
    (statelessAddressBytes p role).length = 22 := by
  have hp : p.bytes.length = 9 := by simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes]
  have hu (x : UInt32) : (LeanSVM.Sha256.u32ToBeBytes x).length = 4 := by
    simp [LeanSVM.Sha256.u32ToBeBytes]
  cases role <;> simp [statelessAddressBytes, packAddress, StatelessRole.fields, hp, hu]

private theorem tweak_payload_prefix (seed : Node) (p : Position) (role : StatelessRole)
    (payload : Bytes) :
    ((paddedSeed seed ++ statelessAddressBytes p role ++ payload).drop 86).take 16 =
      payload.take 16 := by
  have hps : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  have ha := statelessAddressBytes_length p role
  have hlen : (paddedSeed seed ++ statelessAddressBytes p role).length = 86 := by
    rw [List.length_append, hps, ha]
  rw [List.drop_left' hlen]

private def TreePayloadOk (sk : Node) (front : Trace) (a : Bytes) : Prop :=
  (a.drop 86).take 16 = sk.val ∨
    ∃ prev ∈ front, (a.drop 86).take 16 = (truncate16 prev.output).val

private theorem treePayloadOk_mono {sk : Node} {front front' : Trace} {a : Bytes}
    (hsub : ∀ e ∈ front, e ∈ front') (hok : TreePayloadOk sk front a) :
    TreePayloadOk sk front' a :=
  hok.elim Or.inl fun ⟨prev, hp, heq⟩ => Or.inr ⟨prev, hsub prev hp, heq⟩

private theorem walk_slStep_audit_spec (H : Bytes → Digest) (r : Phase)
    (seed : Node) (s : Stateless.Site) (c n k : Nat) (x : Node) :
    (∀ e ∈ ((WotsC.walk (Oracle.slStep (query r) seed s c) k x n).audit H).2,
      (e.input.drop 86).take 16 = x.val ∨
        ∃ prev ∈ ((WotsC.walk (Oracle.slStep (query r) seed s c) k x n).audit H).2,
          (e.input.drop 86).take 16 = (truncate16 prev.output).val) ∧
    (n = 0 ∨ ∃ ent ∈ ((WotsC.walk (Oracle.slStep (query r) seed s c) k x n).audit H).2,
      (WotsC.walk (Oracle.slStep (query r) seed s c) k x n).read H = truncate16 ent.output) := by
  induction n generalizing k x with
  | zero => exact ⟨fun _ he => (by cases he), Or.inl rfl⟩
  | succ n ih =>
    have ih' := ih (k + 1) ((Oracle.slStep (query r) seed s c k x).read H)
    let firstRow : Entry :=
      ⟨r, paddedSeed seed ++ statelessAddressBytes s.position
        (.chain s.keypair.toUInt32 c.toUInt32 k.toUInt32) ++ x.val,
        H (paddedSeed seed ++ statelessAddressBytes s.position
          (.chain s.keypair.toUInt32 c.toUInt32 k.toUInt32) ++ x.val)⟩
    have hsplit :
        ((WotsC.walk (Oracle.slStep (query r) seed s c) k x (n + 1)).audit H).2 =
        firstRow ::
          ((WotsC.walk (Oracle.slStep (query r) seed s c) (k + 1)
            ((Oracle.slStep (query r) seed s c k x).read H) n).audit H).2 := rfl
    have hread :
        (WotsC.walk (Oracle.slStep (query r) seed s c) k x (n + 1)).read H =
        (WotsC.walk (Oracle.slStep (query r) seed s c) (k + 1)
          ((Oracle.slStep (query r) seed s c k x).read H) n).read H := rfl
    refine ⟨?_, Or.inr ?_⟩
    · intro e he
      rw [hsplit] at he
      rcases List.mem_cons.mp he with rfl | heTail
      · left
        change ((paddedSeed seed ++ _ ++ x.val).drop 86).take 16 = x.val
        rw [tweak_payload_prefix, List.take_of_length_le (by simp [x.property])]
      · rcases ih'.1 e heTail with heHead | ⟨prev, hprev, heq⟩
        · right
          refine ⟨firstRow, by rw [hsplit]; exact List.mem_cons_self, ?_⟩
          exact heHead
        · right
          exact ⟨prev, by rw [hsplit]; exact List.mem_cons_of_mem _ hprev, heq⟩
    · rcases ih'.2 with rfl | ⟨ent, hent, hrec⟩
      · refine ⟨firstRow, by rw [hsplit]; exact List.mem_cons_self, ?_⟩
        rw [hread]
        rfl
      · refine ⟨ent, by rw [hsplit]; exact List.mem_cons_of_mem _ hent, ?_⟩
        rw [hread, hrec]

private theorem slChain_audit_spec (H : Bytes → Digest) (r : Phase)
    (seed sk : Node) (s : Stateless.Site) (c : Nat) :
    (∀ e ∈ ((Oracle.slSecret (query r) seed sk s c >>= fun x =>
        WotsC.walk (Oracle.slStep (query r) seed s c) 0 x 15).audit H).2,
      TreePayloadOk sk
        ((Oracle.slSecret (query r) seed sk s c >>= fun x =>
          WotsC.walk (Oracle.slStep (query r) seed s c) 0 x 15).audit H).2 e.input) ∧
    ∃ ent ∈ ((Oracle.slSecret (query r) seed sk s c >>= fun x =>
        WotsC.walk (Oracle.slStep (query r) seed s c) 0 x 15).audit H).2,
      (Oracle.slSecret (query r) seed sk s c >>= fun x =>
        WotsC.walk (Oracle.slStep (query r) seed s c) 0 x 15).read H = truncate16 ent.output := by
  let secretP := Oracle.slSecret (query r) seed sk s c
  let x := secretP.read H
  let walkP := WotsC.walk (Oracle.slStep (query r) seed s c) 0 x 15
  let firstRow : Entry :=
    ⟨r, paddedSeed seed ++ statelessAddressBytes s.position
      (.wotsPrf s.keypair.toUInt32 c.toUInt32) ++ sk.val,
      H (paddedSeed seed ++ statelessAddressBytes s.position
        (.wotsPrf s.keypair.toUInt32 c.toUInt32) ++ sk.val)⟩
  have htr : ((secretP >>= fun x =>
      WotsC.walk (Oracle.slStep (query r) seed s c) 0 x 15).audit H).2 =
      firstRow :: (walkP.audit H).2 := rfl
  have hw := walk_slStep_audit_spec H r seed s c 15 0 x
  refine ⟨?_, ?_⟩
  · intro e he
    rw [htr] at he
    rcases List.mem_cons.mp he with rfl | heWalk
    · left
      change ((paddedSeed seed ++ _ ++ sk.val).drop 86).take 16 = sk.val
      rw [tweak_payload_prefix, List.take_of_length_le (by simp [sk.property])]
    · right
      rcases hw.1 e heWalk with hx | ⟨prev, hprev, heq⟩
      · exact ⟨firstRow, by rw [htr]; exact List.mem_cons_self, hx⟩
      · exact ⟨prev, by rw [htr]; exact List.mem_cons_of_mem _ hprev, heq⟩
  · rcases hw.2 with hzero | ⟨ent, hent, hrec⟩
    · cases hzero
    · refine ⟨ent, by rw [htr]; exact List.mem_cons_of_mem _ hent, ?_⟩
      change walkP.read H = _
      exact hrec

private theorem mapM_slChain_audit_spec (H : Bytes → Digest) (r : Phase)
    (seed sk : Node) (s : Stateless.Site) (cs : List Nat) :
    (∀ e ∈ ((cs.mapM fun c =>
        Oracle.slSecret (query r) seed sk s c >>= fun x =>
          WotsC.walk (Oracle.slStep (query r) seed s c) 0 x 15).audit H).2,
      TreePayloadOk sk ((cs.mapM fun c =>
        Oracle.slSecret (query r) seed sk s c >>= fun x =>
          WotsC.walk (Oracle.slStep (query r) seed s c) 0 x 15).audit H).2 e.input) ∧
    (∀ tip ∈ (cs.mapM fun c =>
        Oracle.slSecret (query r) seed sk s c >>= fun x =>
          WotsC.walk (Oracle.slStep (query r) seed s c) 0 x 15).read H,
      ∃ ent ∈ ((cs.mapM fun c =>
          Oracle.slSecret (query r) seed sk s c >>= fun x =>
            WotsC.walk (Oracle.slStep (query r) seed s c) 0 x 15).audit H).2,
        tip = truncate16 ent.output) := by
  induction cs with
  | nil =>
    refine ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | cons c rest ih =>
    have hc := slChain_audit_spec H r seed sk s c
    have htrMapM := mapM_audit_snd_cons H
      (fun c' => Oracle.slSecret (query r) seed sk s c' >>= fun v =>
        WotsC.walk (Oracle.slStep (query r) seed s c') 0 v 15) c rest
    refine ⟨?_, ?_⟩
    · intro e he
      rw [htrMapM] at he
      rcases List.mem_append.mp he with heHead | heTail
      · exact treePayloadOk_mono (fun _ hx => by rw [htrMapM]; exact List.mem_append_left _ hx) (hc.1 e heHead)
      · exact treePayloadOk_mono (fun _ hx => by rw [htrMapM]; exact List.mem_append_right _ hx) (ih.1 e heTail)
    · intro tip htip
      rw [List.mapM_cons] at htip
      simp only [read_bind, read_pure] at htip
      rcases List.mem_cons.mp htip with rfl | htail
      · obtain ⟨ent, hent, heq⟩ := hc.2
        exact ⟨ent, by rw [htrMapM]; exact List.mem_append_left _ hent, heq⟩
      · obtain ⟨ent, hent, heq⟩ := ih.2 tip htail
        exact ⟨ent, by rw [htrMapM]; exact List.mem_append_right _ hent, heq⟩

private theorem dropLast_append_singleton (xs : List α) (x : α) :
    (xs ++ [x]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.cons_append]
    rw [List.dropLast_cons_of_ne_nil (by simp), ih]

private theorem slTree_audit_last (H : Bytes → Digest) (r : Phase)
    (seed sk : Node) (p : Position) (h i : Nat) :
    (((Oracle.tree (Oracle.slLeaf (query r) seed sk p)
      (Oracle.slParent (query r) seed p) h i).audit H).2.getLast?.map
        fun e => truncate16 e.output) =
      some ((Oracle.tree (Oracle.slLeaf (query r) seed sk p)
        (Oracle.slParent (query r) seed p) h i).read H) := by
  cases h with
  | zero =>
    change (((Oracle.slLeaf (query r) seed sk p i).audit H).2.getLast?.map
        fun e => truncate16 e.output) =
      some ((Oracle.slLeaf (query r) seed sk p i).read H)
    let tipsP := (List.range 35).mapM fun c =>
      Oracle.slSecret (query r) seed sk ⟨p, i⟩ c >>= fun x =>
        WotsC.walk (Oracle.slStep (query r) seed ⟨p, i⟩ c) 0 x 15
    let topInp := paddedSeed seed ++ statelessAddressBytes p (.wotsPk i.toUInt32) ++
      ((tipsP.read H).flatMap Subtype.val)
    have htr : ((Oracle.slLeaf (query r) seed sk p i).audit H).2 =
        (tipsP.audit H).2 ++ [⟨r, topInp, H topInp⟩] := by
      unfold Oracle.slLeaf
      simp only [audit_bind, Oracle.tweak, audit_map_snd]
      rfl
    have hread : (Oracle.slLeaf (query r) seed sk p i).read H = truncate16 (H topInp) := by
      unfold Oracle.slLeaf
      simp only [read_bind, Oracle.tweak, read_map]
      rfl
    rw [htr, hread, List.getLast?_append]
    rfl
  | succ h =>
    let slL := Oracle.tree (Oracle.slLeaf (query r) seed sk p) (Oracle.slParent (query r) seed p) h (2 * i)
    let slR := Oracle.tree (Oracle.slLeaf (query r) seed sk p) (Oracle.slParent (query r) seed p) h (2 * i + 1)
    let topInp := paddedSeed seed ++ statelessAddressBytes p (.xmss (h + 1).toUInt32 i.toUInt32) ++
      ((slL.read H).val ++ (slR.read H).val)
    have htr : ((Oracle.tree (Oracle.slLeaf (query r) seed sk p)
        (Oracle.slParent (query r) seed p) (h + 1) i).audit H).2 =
        (slL.audit H).2 ++ ((slR.audit H).2 ++ [⟨r, topInp, H topInp⟩]) := by
      simp only [Oracle.tree, audit_bind, Oracle.slParent, Oracle.tweak, audit_map_snd]
      rfl
    have hread : (Oracle.tree (Oracle.slLeaf (query r) seed sk p)
        (Oracle.slParent (query r) seed p) (h + 1) i).read H = truncate16 (H topInp) := by
      simp only [Oracle.tree, read_bind, Oracle.slParent, Oracle.tweak, read_map]
      rfl
    rw [htr, hread, List.getLast?_append, List.getLast?_append]
    rfl

private theorem slTree_audit_spec (H : Bytes → Digest) (r : Phase)
    (seed sk : Node) (p : Position) (h i : Nat) :
    ∀ e ∈ ((Oracle.tree (Oracle.slLeaf (query r) seed sk p)
      (Oracle.slParent (query r) seed p) h i).audit H).2,
      TreePayloadOk sk ((Oracle.tree (Oracle.slLeaf (query r) seed sk p)
        (Oracle.slParent (query r) seed p) h i).audit H).2.dropLast e.input := by
  induction h generalizing i with
  | zero =>
    change ∀ e ∈ ((Oracle.slLeaf (query r) seed sk p i).audit H).2,
      TreePayloadOk sk ((Oracle.slLeaf (query r) seed sk p i).audit H).2.dropLast e.input
    let tipsP := (List.range 35).mapM fun c =>
      Oracle.slSecret (query r) seed sk ⟨p, i⟩ c >>= fun x =>
        WotsC.walk (Oracle.slStep (query r) seed ⟨p, i⟩ c) 0 x 15
    let front := (tipsP.audit H).2
    let tips := tipsP.read H
    let topEnt : Entry :=
      ⟨r, paddedSeed seed ++ statelessAddressBytes p (.wotsPk i.toUInt32) ++
        (tips.flatMap Subtype.val),
        H (paddedSeed seed ++ statelessAddressBytes p (.wotsPk i.toUInt32) ++
          (tips.flatMap Subtype.val))⟩
    have hsplit : ((Oracle.slLeaf (query r) seed sk p i).audit H).2 = front ++ [topEnt] := by
      unfold Oracle.slLeaf
      simp only [audit_bind, Oracle.tweak, audit_map_snd]
      rfl
    have hdl : (((Oracle.slLeaf (query r) seed sk p i).audit H).2).dropLast = front := by
      rw [hsplit, dropLast_append_singleton]
    have hmap := mapM_slChain_audit_spec H r seed sk ⟨p, i⟩ (List.range 35)
    rw [hdl]
    intro e he
    rw [hsplit] at he
    rcases List.mem_append.mp he with heFront | heTop
    · exact hmap.1 e heFront
    · rcases List.mem_singleton.mp heTop with rfl
      have hlen : tips.length = 35 := by
        have hm : ∀ (xs : List Nat) (f : Nat → Query Node),
            (xs.mapM f).read H = xs.map (fun a => (f a).read H) := by
          intro xs f
          induction xs with
          | nil => rfl
          | cons a xs ihxs => simp only [List.mapM_cons, read_bind, read_pure, ihxs, List.map_cons]
        change (tipsP.read H).length = 35
        rw [show tipsP = (List.range 35).mapM _ from rfl, hm]
        simp
      cases htips : tips with
      | nil => simp [htips] at hlen
      | cons tip0 restTips =>
        have hmem0 : tip0 ∈ tips := by simp [htips]
        obtain ⟨ent, hent, htrunc⟩ := hmap.2 tip0 hmem0
        right
        refine ⟨ent, hent, ?_⟩
        change ((paddedSeed seed ++ statelessAddressBytes p (.wotsPk i.toUInt32) ++
            (tips.flatMap Subtype.val)).drop 86).take 16 = _
        rw [tweak_payload_prefix, htips, List.flatMap_cons,
          List.take_append_of_le_length (by simp [tip0.property]),
          List.take_of_length_le (by simp [tip0.property]), htrunc]
  | succ h ih =>
    let slL := Oracle.tree (Oracle.slLeaf (query r) seed sk p) (Oracle.slParent (query r) seed p) h (2 * i)
    let slR := Oracle.tree (Oracle.slLeaf (query r) seed sk p) (Oracle.slParent (query r) seed p) h (2 * i + 1)
    let l := slL.read H
    let rNode := slR.read H
    let parEnt : Entry :=
      ⟨r, paddedSeed seed ++ statelessAddressBytes p (.xmss (h + 1).toUInt32 i.toUInt32) ++
          (l.val ++ rNode.val),
        H (paddedSeed seed ++ statelessAddressBytes p (.xmss (h + 1).toUInt32 i.toUInt32) ++
          (l.val ++ rNode.val))⟩
    have htr : ((Oracle.tree (Oracle.slLeaf (query r) seed sk p)
        (Oracle.slParent (query r) seed p) (h + 1) i).audit H).2 =
        ((slL.audit H).2 ++ (slR.audit H).2) ++ [parEnt] := by
      have h0 : ((Oracle.tree (Oracle.slLeaf (query r) seed sk p)
          (Oracle.slParent (query r) seed p) (h + 1) i).audit H).2 =
          (slL.audit H).2 ++ ((slR.audit H).2 ++ [parEnt]) := by
        simp only [Oracle.tree, audit_bind, Oracle.slParent, Oracle.tweak, audit_map_snd]
        rfl
      rw [h0, ← List.append_assoc]
    have hdl : (((Oracle.tree (Oracle.slLeaf (query r) seed sk p)
        (Oracle.slParent (query r) seed p) (h + 1) i).audit H).2).dropLast =
        (slL.audit H).2 ++ (slR.audit H).2 := by
      rw [htr, dropLast_append_singleton]
    have ihL := ih (2 * i)
    have ihR := ih (2 * i + 1)
    rw [hdl]
    intro e he
    rw [htr] at he
    rcases List.mem_append.mp he with heLR | hePar
    · rcases List.mem_append.mp heLR with heL | heR
      · exact treePayloadOk_mono (fun _ hx => List.mem_append_left _ (List.dropLast_subset _ hx))
          (ihL e heL)
      · exact treePayloadOk_mono (fun _ hx => List.mem_append_right _ (List.dropLast_subset _ hx))
          (ihR e heR)
    · rcases List.mem_singleton.mp hePar with rfl
      have hlast := slTree_audit_last H r seed sk p h (2 * i)
      cases hlq : (slL.audit H).2.getLast? with
      | none => rw [hlq] at hlast; cases hlast
      | some lastEnt =>
        rw [hlq] at hlast
        have hlastEq : truncate16 lastEnt.output = l := Option.some.inj hlast
        have hmemL : lastEnt ∈ (slL.audit H).2 := List.mem_of_getLast? hlq
        right
        refine ⟨lastEnt, List.mem_append_left _ hmemL, ?_⟩
        change ((paddedSeed seed ++ statelessAddressBytes p (.xmss (h + 1).toUInt32 i.toUInt32) ++
            (l.val ++ rNode.val)).drop 86).take 16 = _
        rw [tweak_payload_prefix, List.take_append_of_le_length (by simp [l.property]),
          List.take_of_length_le (by simp [l.property]), ← hlastEq]

private theorem sample_answers_subset {p : Query α} {t : Table} {out : α} {tr : Trace}
    {last : Table} (h : p.sample t = some (out, tr, last)) :
    ∀ kv ∈ last.answers, kv ∈ t.answers ∨ kv.1 ∈ tr.map Entry.input := by
  induction p generalizing t out tr last with
  | done _ => cases h; exact fun _ hk => Or.inl hk
  | ask role a next ih =>
    simp only [Query.sample, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨d, u⟩, ans, ⟨y, es, ft⟩, sub, eq⟩ := h
    cases eq
    intro kv hkv
    rcases ih d sub kv hkv with hInU | hInEs
    · unfold Table.answer at ans
      split at ans
      · cases ans
        exact Or.inl hInU
      · split at ans <;> try contradiction
        cases ans
        rcases List.mem_cons.mp hInU with rfl | hInT
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hInT
    · exact Or.inr (List.mem_cons_of_mem _ hInEs)

attribute [local irreducible] Oracle.tree

private theorem zeroSfKeyGen_sample_spec (l : Layout) (e : Fin (2^384))
    (ds : List Digest) (hlen : Work.topTreeDraws ≤ ds.length) :
    ∃ k kgTr kgLast dMid,
      (zeroSfKeyGen l e).sample ⟨[], ds⟩ = some (k, kgTr, kgLast) ∧
      kgTr.length = Work.topTreeDraws ∧
      kgLast.fresh = ds.drop Work.topTreeDraws ∧
      ds[287742]? = some dMid ∧
      k = ⟨⟨beBytes 16 (e.val / 2^256), beBytes_length ..⟩,
           ⟨beBytes 16 (e.val / 2^128), beBytes_length ..⟩,
           l,
           ⟨⟨beBytes 16 e.val, beBytes_length ..⟩, truncate16 dMid, zeroNode⟩⟩ ∧
      (∀ kv ∈ kgLast.answers,
        (kv.1.drop 86).take 16 = (beBytes 16 (e.val / 2^256)) ∨
          ∃ d ∈ ds.take 287742, (kv.1.drop 86).take 16 = (truncate16 d).val) := by
  let sk : Node := ⟨beBytes 16 (e.val / 2^256), beBytes_length ..⟩
  let prf : Node := ⟨beBytes 16 (e.val / 2^128), beBytes_length ..⟩
  let seed : Node := ⟨beBytes 16 e.val, beBytes_length ..⟩
  obtain ⟨slRoot, kgTr, kgLast, slRun, slLen, slFresh, slLabels, slRootEq⟩ :=
    Work.top_tree_tape_and_root seed sk ⟨4, 0⟩ ds hlen
  have hlt : 287742 < ds.length := by unfold Work.topTreeDraws at hlen; omega
  have hdMid : ds[287742]? = some ds[287742] := List.getElem?_eq_getElem hlt
  rw [hdMid, Option.map_some, Option.some.injEq] at slRootEq
  have hkgRun : (zeroSfKeyGen l e).sample ⟨[], ds⟩ =
      some (⟨sk, prf, l, ⟨seed, slRoot, zeroNode⟩⟩, kgTr, kgLast) := by
    simp only [zeroSfKeyGen, Params.xmssHeight]
    rw [sample_bind_trace, slRun]
    simp only [Option.bind_eq_bind, Option.bind_some]
    change some (_, kgTr ++ [], kgLast) = _
    rw [List.append_nil]
  refine ⟨⟨sk, prf, l, ⟨seed, truncate16 ds[287742], zeroNode⟩⟩, kgTr, kgLast, ds[287742],
    ?_, slLen, slFresh, hdMid, rfl, ?_⟩
  · simpa only [slRootEq] using hkgRun
  · intro kv hkv
    have hmemInput : kv.1 ∈ kgTr.map Entry.input := by
      rcases sample_answers_subset slRun kv hkv with hnil | hmem
      · cases hnil
      · exact hmem
    obtain ⟨ent, hent, hkvEq⟩ := List.mem_map.mp hmemInput
    let H := (world kgLast).digest
    have hau : ((Oracle.tree (Oracle.slLeaf (query .keygen) seed sk ⟨4, 0⟩)
        (Oracle.slParent (query .keygen) seed ⟨4, 0⟩) 9 0).audit H).2 = kgTr :=
      congrArg Prod.snd (sampled_audit slRun)
    have hspec := slTree_audit_spec H .keygen seed sk ⟨4, 0⟩ 9 0 ent (hau ▸ hent)
    rw [hau] at hspec
    rcases hspec with hsk | ⟨prev, hprev, hprevEq⟩
    · left; rw [← hkvEq]; exact hsk
    · right
      have htake : ds.take Work.topTreeDraws = ds.take 287742 ++ [ds[287742]] := by
        unfold Work.topTreeDraws
        rw [List.take_add_one, hdMid, Option.toList_some]
      have hdrop : (kgTr.map Entry.output).dropLast = ds.take 287742 := by
        rw [slLabels, htake, dropLast_append_singleton]
      have hout : prev.output ∈ ds.take 287742 := by
        rw [← hdrop, ← List.map_dropLast]
        exact List.mem_map_of_mem hprev
      exact ⟨prev.output, hout, by rw [← hkvEq]; exact hprevEq⟩

-- Section 3: Zero-budget ordinary reduction & 3-way case split.

private theorem interact_eq_zero_budget {k₁ k₂ : StatefulSecretKey} {b : Budget}
    (hbSf : b.stateful = 0) (hbSl : b.stateless = 0) (hpk : k₁.publicKey = k₂.publicKey)
    (fuel : Nat) (t : Transcript) (a : Program) :
    interact k₁ b fuel t a = interact k₂ b fuel t a := by
  induction fuel generalizing t a with
  | zero => rfl
  | succ n ih =>
    cases a with
    | finish x => simp [interact, hpk]
    | hash bs next =>
      simp only [interact]
      split
      · rfl
      · exact congrArg _ (funext fun d => ih _ _)
    | sign req next =>
      simp only [interact]
      generalize hres1 : (if req.reserve then Wallet.reserve k₁.layout t.wallet else (t.wallet, none)) = r1
      generalize hres2 : (if req.reserve then Wallet.reserve k₂.layout t.wallet else (t.wallet, none)) = r2
      have h1 : (t.stateful + r1.2.isSome.toNat > b.stateful || t.stateless + r1.2.isNone.toNat > b.stateless) = true := by
        cases r1.2 <;> simp [hbSf, hbSl]
      have h2 : (t.stateful + r2.2.isSome.toNat > b.stateful || t.stateless + r2.2.isNone.toNat > b.stateless) = true := by
        cases r2.2 <;> simp [hbSf, hbSl]
      simp [h1, h2]

def zeroSfPublicRun (l : Layout) (b : Budget) (A : Adversary n) (seed slRoot : Node) (r : Fin n) :
    Query Output :=
  let pk : StatefulPublicKey := ⟨seed, slRoot, zeroNode⟩
  let kPub : StatefulSecretKey := ⟨zeroNode, zeroNode, l, pk⟩
  interact kPub b (b.stateful + b.stateless + b.hash + 1) {} (A r pk.bytes) >>= finish pk

def pubPrefixBounded : Nat → Query α → Table → List Bytes
  | 0, _, _ => []
  | _, .done _, _ => []
  | n + 1, .ask _ a next, t =>
    a :: match t.answer a with
      | none => []
      | some (d, u) => pubPrefixBounded n (next d) u

private theorem pubPrefixBounded_length (n : Nat) (p : Query α) (t : Table) :
    (pubPrefixBounded n p t).length ≤ n := by
  induction n generalizing p t with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    cases p with
    | done _ => simp [pubPrefixBounded]
    | ask role a next =>
      simp only [pubPrefixBounded, List.length_cons]
      cases h : t.answer a with
      | none => simp
      | some v => exact Nat.succ_le_succ (ih (next v.1) v.2)

def zeroSfPubQueries (l : Layout) (b : Budget) (A : Adversary n) (seed dMid : Node) (r : Fin n)
    (dsTail : List Digest) : List Bytes :=
  pubPrefixBounded (b.hash + 134659) (zeroSfPublicRun l b A seed dMid r) ⟨[], dsTail⟩

private theorem list_lookup_append_left_eq {α β : Type} [BEq α]
    {xs ys : List (α × β)} {k : α} {v : β}
    (h : xs.lookup k = some v) : (xs ++ ys).lookup k = some v := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    unfold List.lookup at h ⊢
    cases hk : (k == p.1) <;> simp [hk] at h ⊢
    · exact ih h
    · exact h

private theorem list_lookup_append_none_left {α β : Type} [BEq α]
    {xs ys : List (α × β)} {k : α} (h : xs.lookup k = none) :
    (xs ++ ys).lookup k = ys.lookup k := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p with
    | mk k0 v0 =>
      simp only [List.cons_append, List.lookup_cons] at h ⊢
      cases hk : (k == k0)
      · simp only [hk] at h ⊢; exact ih h
      · simp [hk] at h

private theorem sample_outputs_from_fresh_of_disjoint
    {p : Query α} {bodyAcc base : List (Bytes × Digest)} {remDs origDs : List Digest}
    {res : α} {tr : Trace} {last : Table}
    (hrun : p.sample ({ answers := bodyAcc ++ base, fresh := remDs } : Table) = some (res, tr, last))
    (hdisj : ∀ e ∈ tr, base.lookup e.input = none)
    (hacc : ∀ kv ∈ bodyAcc, kv.2 ∈ origDs)
    (hrem : ∀ d ∈ remDs, d ∈ origDs) :
    ∀ e ∈ tr, e.output ∈ origDs := by
  induction p generalizing bodyAcc remDs res tr last with
  | done _ => cases hrun; intro _ he; cases he
  | ask role a next ih =>
    simp only [Query.sample, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
    obtain ⟨⟨d, u⟩, ans, ⟨y, es, ft⟩, sub, eq⟩ := hrun
    cases eq
    have haNone : base.lookup a = none := hdisj _ List.mem_cons_self
    have hdisjTail : ∀ e ∈ es, base.lookup e.input = none :=
      fun e he => hdisj e (List.mem_cons_of_mem _ he)
    cases hbody : bodyAcc.lookup a with
    | some d0 =>
      have hfull : (bodyAcc ++ base).lookup a = some d0 := list_lookup_append_left_eq hbody
      have hans : Table.answer { answers := bodyAcc ++ base, fresh := remDs } a =
          some (d0, { answers := bodyAcc ++ base, fresh := remDs }) := by
        simp [Table.answer, hfull]
      have hans' : some (d0, { answers := bodyAcc ++ base, fresh := remDs }) = some (d, u) :=
        hans.symm.trans ans
      have hdEq : d0 = d := congrArg Prod.fst (Option.some.inj hans')
      have huEq : { answers := bodyAcc ++ base, fresh := remDs } = u :=
        congrArg Prod.snd (Option.some.inj hans')
      obtain ⟨l0, w0, hl0, _⟩ := List.lookup_eq_some_iff.mp hbody
      have hmemBody : (a, d0) ∈ bodyAcc := by
        rw [hl0]
        exact List.mem_append_right _ List.mem_cons_self
      have hdOrig : d ∈ origDs := hdEq ▸ hacc (a, d0) hmemBody
      intro e he
      rcases List.mem_cons.mp he with rfl | heTail
      · exact hdOrig
      · exact ih d (huEq ▸ sub) hdisjTail hacc hrem e heTail
    | none =>
      have hfull : (bodyAcc ++ base).lookup a = none := by
        rw [list_lookup_append_none_left hbody, haNone]
      cases remDs with
      | nil =>
        simp [Table.answer, hfull] at ans
      | cons d0 remTail =>
        have hans : Table.answer { answers := bodyAcc ++ base, fresh := d0 :: remTail } a =
            some (d0, { answers := (a, d0) :: (bodyAcc ++ base), fresh := remTail }) := by
          simp [Table.answer, hfull]
        have hans' : some (d0, { answers := (a, d0) :: (bodyAcc ++ base), fresh := remTail }) = some (d, u) :=
          hans.symm.trans ans
        have hdEq : d0 = d := congrArg Prod.fst (Option.some.inj hans')
        have huEq : { answers := (a, d0) :: bodyAcc ++ base, fresh := remTail } = u :=
          congrArg Prod.snd (Option.some.inj hans')
        have hdOrig : d ∈ origDs := hdEq ▸ hrem d0 List.mem_cons_self
        have hremTail : ∀ x ∈ remTail, x ∈ origDs :=
          fun x hx => hrem x (List.mem_cons_of_mem _ hx)
        have hacc' : ∀ kv ∈ (a, d0) :: bodyAcc, kv.2 ∈ origDs := by
          intro kv hkv
          rcases List.mem_cons.mp hkv with rfl | htail
          · exact hdEq.symm ▸ hdOrig
          · exact hacc kv htail
        intro e he
        rcases List.mem_cons.mp he with rfl | heTail
        · exact hdOrig
        · exact ih (bodyAcc := (a, d0) :: bodyAcc) d (huEq ▸ sub) hdisjTail hacc' hremTail e heTail

private theorem pubPrefixBounded_first_hit
    {p : Query α} {bodyAcc base : List (Bytes × Digest)} {remDs : List Digest}
    {res : α} {tr : Trace} {last : Table} {N : Nat}
    (hrun : p.sample ({ answers := bodyAcc ++ base, fresh := remDs } : Table) = some (res, tr, last))
    (hlen : tr.length ≤ N)
    (hdisj : ∀ y, (bodyAcc.lookup y).isSome = true → base.lookup y = none)
    (hhit : ∃ e ∈ tr, (base.lookup e.input).isSome = true) :
    ∃ a ∈ pubPrefixBounded N p ⟨bodyAcc, remDs⟩, (base.lookup a).isSome = true := by
  induction p generalizing bodyAcc remDs res tr last N with
  | done _ =>
    cases hrun
    obtain ⟨_, he, _⟩ := hhit
    cases he
  | ask role a next ih =>
    simp only [Query.sample, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
    obtain ⟨⟨d, u⟩, ans, ⟨y, es, ft⟩, sub, eq⟩ := hrun
    cases eq
    simp only [List.length_cons] at hlen
    cases N with
    | zero => omega
    | succ N' =>
      by_cases haHit : (base.lookup a).isSome = true
      · exact ⟨a, List.mem_cons_self, haHit⟩
      · have haNone : base.lookup a = none := by
          cases hba : base.lookup a with
          | none => rfl
          | some _ => simp [hba] at haHit
        have htailHit : ∃ e ∈ es, (base.lookup e.input).isSome = true := by
          obtain ⟨e, he, hbe⟩ := hhit
          rcases List.mem_cons.mp he with rfl | heTail
          · simp [haNone] at hbe
          · exact ⟨e, heTail, hbe⟩
        cases hbody : bodyAcc.lookup a with
        | some d0 =>
          have hfull : (bodyAcc ++ base).lookup a = some d0 := list_lookup_append_left_eq hbody
          have hans1 : Table.answer { answers := bodyAcc ++ base, fresh := remDs } a =
              some (d0, { answers := bodyAcc ++ base, fresh := remDs }) := by
            simp [Table.answer, hfull]
          have hans1' : some (d0, { answers := bodyAcc ++ base, fresh := remDs }) = some (d, u) :=
            hans1.symm.trans ans
          have hdEq : d0 = d := congrArg Prod.fst (Option.some.inj hans1')
          have huEq : { answers := bodyAcc ++ base, fresh := remDs } = u :=
            congrArg Prod.snd (Option.some.inj hans1')
          have hans2 : Table.answer ⟨bodyAcc, remDs⟩ a = some (d0, ⟨bodyAcc, remDs⟩) := by
            simp [Table.answer, hbody]
          obtain ⟨q, hq, hqHit⟩ := ih d (N := N') (huEq ▸ sub) (by omega) hdisj htailHit
          exact ⟨q, List.mem_cons_of_mem _ (by simpa only [pubPrefixBounded, hans2, hdEq] using hq), hqHit⟩
        | none =>
          have hfull : (bodyAcc ++ base).lookup a = none := by
            rw [list_lookup_append_none_left hbody, haNone]
          cases remDs with
          | nil => simp [Table.answer, hfull] at ans
          | cons d0 remTail =>
            have hans1 : Table.answer { answers := bodyAcc ++ base, fresh := d0 :: remTail } a =
                some (d0, { answers := (a, d0) :: (bodyAcc ++ base), fresh := remTail }) := by
              simp [Table.answer, hfull]
            have hans1' : some (d0, { answers := (a, d0) :: (bodyAcc ++ base), fresh := remTail }) = some (d, u) :=
              hans1.symm.trans ans
            have hdEq : d0 = d := congrArg Prod.fst (Option.some.inj hans1')
            subst hdEq
            have huEq : { answers := (a, d0) :: bodyAcc ++ base, fresh := remTail } = u :=
              congrArg Prod.snd (Option.some.inj hans1')
            have hans2 : Table.answer ⟨bodyAcc, d0 :: remTail⟩ a =
                some (d0, ⟨(a, d0) :: bodyAcc, remTail⟩) := by
              simp [Table.answer, hbody]
            have hdisj' : ∀ y, (((a, d0) :: bodyAcc).lookup y).isSome = true → base.lookup y = none := by
              intro y hy
              simp only [List.lookup_cons] at hy
              cases hyEq : (y == a)
              · simp only [hyEq] at hy
                exact hdisj y hy
              · rw [beq_iff_eq.mp hyEq]
                exact haNone
            obtain ⟨q, hq, hqHit⟩ :=
              ih (bodyAcc := (a, d0) :: bodyAcc) d0 (N := N') (huEq ▸ sub) (by omega) hdisj' htailHit
            have hpub : pubPrefixBounded (N' + 1) (.ask role a next) ⟨bodyAcc, d0 :: remTail⟩ =
                a :: pubPrefixBounded N' (next d0) ⟨(a, d0) :: bodyAcc, remTail⟩ := by
              simp [pubPrefixBounded, hans2]
            rw [hpub]
            exact ⟨q, List.mem_cons_of_mem _ hq, hqHit⟩

private theorem body_run_calls_le [HashSemantics]
    {k : StatefulSecretKey} {b : Budget} (hbSf : b.stateful = 0) (hbSl : b.stateless = 0)
    {fuel : Nat} {prog : Program} {t : Transcript} {x : Triple} {ok : Bool}
    (hread : (interact k b fuel {} prog >>= finish k.publicKey).read evalHash =
      (k.publicKey, some (t, x, ok)))
    (hwithin : within b k.publicKey t x = true) :
    ((interact k b fuel {} prog >>= finish k.publicKey).audit evalHash).2.length ≤
      b.hash + 134659 := by
  have hint : (interact k b fuel {} prog).read evalHash = some (t, x, ok) := by
    rw [read_bind] at hread
    cases h0 : (interact k b fuel {} prog).read evalHash with
    | none =>
      simp only [h0, finish, read_pure, Prod.mk.injEq] at hread
      cases hread.2
    | some val =>
      rw [h0, finish_read, Prod.mk.injEq] at hread
      simp only [hread.2]
  have hbc := Work.body_calls hint hwithin
  simp only [hbSf, hbSl, Nat.mul_zero, Nat.zero_add] at hbc
  exact hbc

private theorem interact_verify_inputs_local [HashSemantics] {k b fuel t a u x}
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

theorem zeroSf_zeroQuery_win_cases {l : Layout} {b : Budget} (hbSf : b.stateful = 0)
    (hbSl : b.stateless = 0) {A : Adversary n} {e : Fin (2^384)} {r : Fin n}
    {ds : List Digest} {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (hlen : Work.topTreeDraws ≤ ds.length)
    (hgame : (zeroSfGame l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    (hwithin : @within (world last) b pk t x = true)
    (htag : x.signature.head? = some 255) :
    ∃ dMid, ds[287742]? = some dMid ∧
      ((∃ d ∈ ds.drop Work.topTreeDraws, truncate16 d = truncate16 dMid) ∨
       (∃ a ∈ zeroSfPubQueries l b A (seedNode (splitSeed e).2.2) (truncate16 dMid) r
            (ds.drop Work.topTreeDraws),
          (a.drop 86).take 16 = beBytes 16 (e.val / 2^256)) ∨
       (∃ d ∈ ds.take 287742,
         ∃ a ∈ zeroSfPubQueries l b A (seedNode (splitSeed e).2.2) (truncate16 dMid) r
              (ds.drop Work.topTreeDraws),
            (a.drop 86).take 16 = (truncate16 d).val)) := by
  obtain ⟨k, kgTr, kgLast, dMid, hkg, _, hkgFresh, hdMid, hkEq, hkgSrc⟩ :=
    zeroSfKeyGen_sample_spec l e ds hlen
  have hdecomp : (zeroSfGame l b A e r).sample ⟨[], ds⟩ =
      do
        let (k', kgTr', kgLast') ← (zeroSfKeyGen l e).sample ⟨[], ds⟩
        let (res', bodyTr', last') ←
          (interact k' b (b.stateful + b.stateless + b.hash + 1) {}
            (A r k'.publicKey.bytes) >>= finish k'.publicKey).sample kgLast'
        return (res', kgTr' ++ bodyTr', last') := by
    change ((zeroSfKeyGen l e) >>= fun k' =>
      interact k' b (b.stateful + b.stateless + b.hash + 1) {}
        (A r k'.publicKey.bytes) >>= finish k'.publicKey).sample ⟨[], ds⟩ = _
    exact sample_bind_trace ..
  rw [hdecomp, hkg] at hgame
  simp only [Option.bind_eq_bind, Option.bind_some] at hgame
  cases hbody : (interact k b (b.stateful + b.stateless + b.hash + 1) {}
      (A r k.publicKey.bytes) >>= finish k.publicKey).sample kgLast with
  | none => simp [hbody] at hgame
  | some bres =>
    rcases bres with ⟨res', bodyTr, last'⟩
    simp only [hbody, Option.bind_some] at hgame
    rcases hgame with ⟨rfl, _, rfl⟩
    letI : HashSemantics := world last
    have hbodyAudit : (interact k b (b.stateful + b.stateless + b.hash + 1) {}
        (A r k.publicKey.bytes) >>= finish k.publicKey).audit evalHash =
        ((pk, some (t, x, true)), bodyTr) := by
      simpa only [evalHash] using sampled_audit hbody
    have hbodyRead : (interact k b (b.stateful + b.stateless + b.hash + 1) {}
        (A r k.publicKey.bytes) >>= finish k.publicKey).read evalHash =
        (pk, some (t, x, true)) := by
      rw [← audit_read, hbodyAudit]
    have hpkEq : k.publicKey = pk := by
      rw [read_bind] at hbodyRead
      cases h0 : (interact k b (b.stateful + b.stateless + b.hash + 1) {}
          (A r k.publicKey.bytes)).read evalHash with
      | none =>
        simp only [h0, finish, read_pure, Prod.mk.injEq] at hbodyRead
        cases hbodyRead.2
      | some val =>
        rw [h0, finish_read, Prod.mk.injEq] at hbodyRead
        exact hbodyRead.1
    have hbodyReadK : (interact k b (b.stateful + b.stateless + b.hash + 1) {}
        (A r k.publicKey.bytes) >>= finish k.publicKey).read evalHash =
        (k.publicKey, some (t, x, true)) :=
      hbodyRead.trans (congrArg (·, some (t, x, true)) hpkEq.symm)
    have hwithinK : within b k.publicKey t x = true := hpkEq ▸ hwithin
    have hlenBody : bodyTr.length ≤ b.hash + 134659 := by
      have h1 := body_run_calls_le hbSf hbSl hbodyReadK hwithinK
      rw [congrArg Prod.snd hbodyAudit] at h1
      exact h1
    have hkgEta : kgLast = ⟨kgLast.answers, ds.drop Work.topTreeDraws⟩ := by
      cases kgLast
      simp at hkgFresh
      simp [hkgFresh]
    refine ⟨dMid, hdMid, ?_⟩
    by_cases hhit : ∃ ent ∈ bodyTr, (kgLast.answers.lookup ent.input).isSome = true
    · right
      have hseedEq : seedNode (splitSeed e).2.2 = k.publicKey.seed := by
        rw [hkEq]
        apply Subtype.ext
        change beBytes 16 (e.val % SeedRange) = beBytes 16 e.val
        rw [show SeedRange = 256^16 by decide, seedWordBytes]
      have hslRootEq : truncate16 dMid = k.publicKey.slRoot := by
        rw [hkEq]
      have hprogEq :
          (interact k b (b.stateful + b.stateless + b.hash + 1) {}
            (A r k.publicKey.bytes) >>= finish k.publicKey) =
          zeroSfPublicRun l b A (seedNode (splitSeed e).2.2) (truncate16 dMid) r := by
        simp only [zeroSfPublicRun, hseedEq, hslRootEq]
        let pkPub : StatefulPublicKey := ⟨k.publicKey.seed, k.publicKey.slRoot, zeroNode⟩
        let kPub : StatefulSecretKey := ⟨zeroNode, zeroNode, l, pkPub⟩
        have hpkPub : k.publicKey = kPub.publicKey := by
          dsimp only [kPub, pkPub]
          rw [hkEq]
        rw [interact_eq_zero_budget (k₂ := kPub) hbSf hbSl hpkPub, hpkPub]
      have hbodyRun' : (zeroSfPublicRun l b A (seedNode (splitSeed e).2.2)
          (truncate16 dMid) r).sample ⟨[] ++ kgLast.answers, ds.drop Work.topTreeDraws⟩ =
          some ((pk, some (t, x, true)), bodyTr, last) := by
        simpa only [hprogEq, List.nil_append, ← hkgEta] using hbody
      obtain ⟨a, haMem, haKg⟩ := pubPrefixBounded_first_hit hbodyRun' hlenBody
        (fun _ h => by cases h) hhit
      obtain ⟨kv, hkvMem, hkvEq⟩ := List.lookup_isSome_iff.mp haKg
      have haEq : kv.1 = a := (beq_iff_eq.mp hkvEq).symm
      rcases hkgSrc kv hkvMem with hsk | ⟨dPrev, hdPrev, hdEq⟩
      · left
        refine ⟨a, haMem, ?_⟩
        rw [← haEq]
        exact hsk
      · right
        refine ⟨dPrev, hdPrev, a, haMem, ?_⟩
        rw [← haEq]
        exact hdEq
    · left
      have hdisj : ∀ ent ∈ bodyTr, kgLast.answers.lookup ent.input = none := by
        intro ent hent
        cases hl : kgLast.answers.lookup ent.input with
        | none => rfl
        | some _ => exact False.elim (hhit ⟨ent, hent, by simp [hl]⟩)
      have hbodyOutOrig : ∀ ent ∈ bodyTr, ent.output ∈ ds.drop Work.topTreeDraws := by
        have hbody0 : (interact k b (b.stateful + b.stateless + b.hash + 1) {}
            (A r k.publicKey.bytes) >>= finish k.publicKey).sample
              ⟨[] ++ kgLast.answers, ds.drop Work.topTreeDraws⟩ =
            some ((pk, some (t, x, true)), bodyTr, last) := by
          simpa only [List.nil_append, ← hkgEta] using hbody
        exact sample_outputs_from_fresh_of_disjoint hbody0 hdisj (fun _ h => by cases h)
          (fun _ hd => hd)
      have hbodyHead : ∃ body, x.signature = 255 :: body := by
        cases hs : x.signature with
        | nil => simp [hs] at htag
        | cons hd tl =>
          have : hd = 255 := by simpa [hs] using htag
          exact ⟨tl, by rw [this]⟩
      obtain ⟨body, hsig⟩ := hbodyHead
      have hintRead : (interact k b (b.stateful + b.stateless + b.hash + 1) {}
          (A r k.publicKey.bytes)).read evalHash = some (t, x, true) := by
        rw [read_bind] at hbodyRead
        cases h0 : (interact k b (b.stateful + b.stateless + b.hash + 1) {}
            (A r k.publicKey.bytes)).read evalHash with
        | none =>
          simp only [h0, finish, read_pure, Prod.mk.injEq] at hbodyRead
          cases hbodyRead.2
        | some val =>
          rw [h0, finish_read, Prod.mk.injEq] at hbodyRead
          simp only [hbodyRead.2]
      have hres := (interact_result k b (b.stateful + b.stateless + b.hash + 1) {}
        (A r k.publicKey.bytes)).symm.trans hintRead
      cases hp : run k b (b.stateful + b.stateless + b.hash + 1) {}
          (A r k.publicKey.bytes) with
      | none => simp [hp] at hres
      | some rx =>
        simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hres
        have hver : Shrincs.verify x.message x.signature x.context k.publicKey.bytes = true := by
          simpa [hres.2.1] using hres.2.2.symm
        have hvor : (Oracle.verify (query .verification) x.message (255 :: body)
            x.context k.publicKey.bytes).read evalHash = true := by
          rw [read_verify, Oracle.verify_sha256, ← hsig]
          exact hver
        obtain ⟨a, haVer, haRoot⟩ := verifyStateless_preimage_input hvor
        have haInt : a ∈ inputs evalHash (interact k b (b.stateful + b.stateless + b.hash + 1) {}
            (A r k.publicKey.bytes)) := by
          have hsub := interact_verify_inputs_local (k := k) (b := b)
            (fuel := b.stateful + b.stateless + b.hash + 1) (t := {})
            (a := A r k.publicKey.bytes) hintRead
          exact hsub (hsig ▸ haVer)
        have haBody : a ∈ bodyTr.map Entry.input := by
          have h1 : inputs evalHash (interact k b (b.stateful + b.stateless + b.hash + 1) {}
              (A r k.publicKey.bytes)) ⊆
              inputs evalHash (interact k b (b.stateful + b.stateless + b.hash + 1) {}
                (A r k.publicKey.bytes) >>= finish k.publicKey) := by
            rw [inputs_bind]
            exact List.subset_append_left _ _
          have h2 := h1 haInt
          unfold inputs at h2
          rw [congrArg Prod.snd hbodyAudit] at h2
          exact h2
        obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp haBody
        have hev : evalHash ent.input = ent.output := by
          change (last.answers.lookup ent.input).getD _ = ent.output
          rw [(sample_lookup hbody).1 ent hent]
          rfl
        have hslR : k.publicKey.slRoot = truncate16 dMid := by rw [hkEq]
        exact ⟨ent.output, hbodyOutOrig ent hent, by rw [← hev, haRoot, hslR]⟩

-- Section 4: Finite ensemble counts for all three zero-query branches.

private theorem sum_map_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem draws_add_countP {α : Type} (dom : List α) (a b : Nat)
    (p : List α → List α → Bool) :
    (draws dom (a + b)).countP (fun xs => p (xs.take a) (xs.drop a)) =
      ((draws dom a).map fun ys => (draws dom b).countP (fun zs => p ys zs)).sum := by
  induction a generalizing p with
  | zero =>
    simp [Grinding.draws]
  | succ a ih =>
    rw [Nat.succ_add, Grinding.draws, Grinding.draws, List.countP_flatMap, sum_map_flatMap]
    congr 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_def, List.countP_map, List.map_map]
    have hstep : (fun xs : List α => p ((x :: xs).take (a + 1)) ((x :: xs).drop (a + 1))) =
        (fun xs => p (x :: xs.take a) (xs.drop a)) := by
      funext xs
      rfl
    simpa only [hstep] using ih (fun ys zs => p (x :: ys) zs)

private theorem countP_jointWorlds_of_draws_add
    (coins a b : Nat) (P : Fin (2^384) → Fin coins → List Digest → List Digest → Bool)
    (M : Nat)
    (hbound : ∀ (e : Fin (2^384)) (r : Fin coins) (ys : List Digest),
      ys ∈ draws domain a →
      (draws domain b).countP (fun zs => P e r ys zs) * domain.length ≤ domain.length^b * M) :
    (jointWorlds coins (a + b)).countP
        (fun w => P w.1 w.2.1 (w.2.2.take a) (w.2.2.drop a)) * domain.length ≤
      total coins (a + b) * M := by
  apply countP_jointWorlds_of_draws_bound coins (a + b) M
  intro e r
  rw [draws_add_countP domain a b (P e r)]
  have hlen : ((draws domain a).map fun ys =>
      (draws domain b).countP (fun zs => P e r ys zs)).sum * domain.length =
      ((draws domain a).map fun ys =>
        (draws domain b).countP (fun zs => P e r ys zs) * domain.length).sum := by
    induction draws domain a with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]
  rw [hlen]
  apply Nat.le_trans (list_sum_le_of_forall _ _ (domain.length^b * M) (fun ys hys => hbound e r ys hys))
  rw [draws_length, Nat.pow_add]
  simp only [Nat.mul_assoc]
  exact Nat.le_refl _

private theorem countP_jointWorlds_of_draws_add_left
    (coins a b : Nat) (P : Fin (2^384) → Fin coins → List Digest → List Digest → Bool)
    (M : Nat)
    (hbound : ∀ (e : Fin (2^384)) (r : Fin coins) (zs : List Digest),
      zs ∈ draws domain b →
      (draws domain a).countP (fun ys => P e r ys zs) * domain.length ≤ domain.length^a * M) :
    (jointWorlds coins (a + b)).countP
        (fun w => P w.1 w.2.1 (w.2.2.take a) (w.2.2.drop a)) * domain.length ≤
      total coins (a + b) * M := by
  apply countP_jointWorlds_of_draws_bound coins (a + b) M
  intro e r
  rw [draws_add_countP domain a b (P e r)]
  have swapSum : ((draws domain a).map fun ys =>
        (draws domain b).countP (fun zs => P e r ys zs)).sum =
      ((draws domain b).map fun zs =>
        (draws domain a).countP (fun ys => P e r ys zs)).sum := by
    induction draws domain a with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction draws domain b with
      | nil => rfl
      | cons z zs ihz =>
        simp only [List.map_cons, List.sum_cons]
        rw [← ihz]
        simp [List.countP_nil]
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hstep : (fun zs => List.countP (fun ys' => P e r ys' zs) (y :: ys)) =
          (fun zs => List.countP (fun ys' => P e r ys' zs) ys + if P e r y zs = true then 1 else 0) := by
        funext zs
        simp only [List.countP_cons]
      have hsplitSum : ∀ l : List (List Digest),
          (l.map fun zs => List.countP (fun ys' => P e r ys' zs) ys +
              if P e r y zs = true then 1 else 0).sum =
          (l.map fun zs => List.countP (fun ys' => P e r ys' zs) ys).sum +
            l.countP (fun zs => P e r y zs) := by
        intro l
        induction l with
        | nil => simp
        | cons z zs ihz =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, ihz]
          cases P e r y z <;> simp <;> omega
      rw [hstep, hsplitSum]
      omega
  rw [swapSum]
  have hlen : ((draws domain b).map fun zs =>
      (draws domain a).countP (fun ys => P e r ys zs)).sum * domain.length =
      ((draws domain b).map fun zs =>
        (draws domain a).countP (fun ys => P e r ys zs) * domain.length).sum := by
    induction draws domain b with
    | nil => simp
    | cons z zs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]
  rw [hlen]
  apply Nat.le_trans (list_sum_le_of_forall _ _ (domain.length^a * M) (fun zs hzs => hbound e r zs hzs))
  rw [draws_length, Nat.pow_add]
  simp only [Nat.mul_assoc, Nat.mul_comm]
  exact Nat.le_refl _

private theorem fixed_sk_seed_count (target : Node) (seedWord : Fin SeedRange) :
    (List.finRange (2^384)).countP (fun e =>
      decide (beBytes 16 (e.val / 2^256) = target.val ∧ (splitSeed e).2.2 = seedWord)) ≤
      2^128 := by
  let filtered := (List.finRange (2^384)).filter (fun e =>
    decide (beBytes 16 (e.val / 2^256) = target.val ∧ (splitSeed e).2.2 = seedWord))
  let middleWord := fun e : Fin (2^384) => (splitSeed e).2.1
  have distinct : filtered.Nodup := (List.nodup_finRange _).filter _
  have injective : (filtered.map middleWord).Nodup := by
    apply List.pairwise_map.mpr
    apply distinct.imp_of_mem
    intro e f he hf ne same
    obtain ⟨hskE, hloE⟩ := of_decide_eq_true (List.mem_filter.mp he).2
    obtain ⟨hskF, hloF⟩ := of_decide_eq_true (List.mem_filter.mp hf).2
    have hdivE : e.val / 2^256 < 2^128 := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      exact e.isLt
    have hdivF : f.val / 2^256 < 2^128 := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      exact f.isLt
    have hiEq : e.val / 2^256 = f.val / 2^256 := by
      have h1 := congrArg fromBytes hskE
      have h2 := congrArg fromBytes hskF
      rw [show (2^128 : Nat) = 256^16 by decide] at hdivE hdivF
      rw [from_beBytes 16 _ hdivE] at h1
      rw [from_beBytes 16 _ hdivF] at h2
      exact h1.trans h2.symm
    apply ne
    have hs : splitSeed e = splitSeed f := by
      exact Prod.ext (Fin.ext hiEq) (Prod.ext same (hloE.trans hloF.symm))
    calc
      e = joinSeed (splitSeed e) := (join_split_seed e).symm
      _ = joinSeed (splitSeed f) := by rw [hs]
      _ = f := join_split_seed f
  have lim := injective.length_le_of_subset
    (l₂ := List.finRange SeedRange) (fun ⦃x⦄ _ => List.mem_finRange x)
  simpa only [filtered, List.length_map, List.length_finRange,
    List.countP_eq_length_filter] using lim

def zeroSfTailEvent (ds : List Digest) : Bool :=
  match ds[287742]? with
  | none => false
  | some dMid => (ds.drop 287743).any fun d => decide (truncate16 d = truncate16 dMid)

def zeroSfSkEvent (l : Layout) (b : Budget) (A : Adversary n) (w : Trial n) : Bool :=
  match w.2.2[287742]? with
  | none => false
  | some dMid =>
    (zeroSfPubQueries l b A (seedNode (splitSeed w.1).2.2) (truncate16 dMid) w.2.1
      (w.2.2.drop 287743)).any fun a =>
        decide ((a.drop 86).take 16 = beBytes 16 (w.1.val / 2^256))

def zeroSfPrefixEvent (l : Layout) (b : Budget) (A : Adversary n) (w : Trial n) : Bool :=
  match w.2.2[287742]? with
  | none => false
  | some dMid =>
    let qs := zeroSfPubQueries l b A (seedNode (splitSeed w.1).2.2) (truncate16 dMid) w.2.1
      (w.2.2.drop 287743)
    (w.2.2.take 287742).any fun d =>
      qs.any fun a => decide ((a.drop 86).take 16 = (truncate16 d).val)

theorem hitTail_bound (coins q : Nat) (hle : 287743 ≤ q) :
    (jointWorlds coins q).countP (fun w => zeroSfTailEvent w.2.2) * domain.length ≤
      total coins q * ((q - 287743) * 2^128) := by
  let a := 287743
  let b := q - 287743
  have hadd : a + b = q := Nat.add_sub_of_le hle
  let P : Fin (2^384) → Fin coins → List Digest → List Digest → Bool :=
    fun _ _ ys zs => match ys[287742]? with
      | none => false
      | some dMid => zs.any fun d => decide (truncate16 d = truncate16 dMid)
  have hrew : (jointWorlds coins q).countP (fun w => zeroSfTailEvent w.2.2) =
      (jointWorlds coins (a + b)).countP
        (fun w => P w.1 w.2.1 (w.2.2.take a) (w.2.2.drop a)) := by
    rw [hadd]
    apply List.countP_congr
    intro w _
    have hy : (w.2.2.take a)[287742]? = w.2.2[287742]? := by
      rw [List.getElem?_take]
      rfl
    dsimp only [P, zeroSfTailEvent]
    rw [hy]
  rw [hrew]
  have hmain := countP_jointWorlds_of_draws_add coins a b P (b * 2^128) (by
    intro e r ys _
    cases hm : ys[287742]? with
    | none => simp [P, hm]
    | some dMid =>
      let bad : Unit → Digest → Bool := fun _ d => decide (truncate16 d = truncate16 dMid)
      have hcap : ∀ s : Unit, domain.countP (bad s) ≤ 2^128 := fun _ => prefix_fiber (truncate16 dMid)
      have hadapt := Probability.adaptive_hits domain bad (fun _ _ => ()) (2^128) hcap () b
      have heq : (draws domain b).countP (fun zs => P e r ys zs) =
          (draws domain b).countP (Probability.hits bad (fun _ _ => ()) ()) := by
        apply List.countP_congr
        intro zs _
        dsimp only [P]
        rw [hm]
        exact iff_of_eq (congrArg (· = true)
          (hits_const_eq_any (fun d => decide (truncate16 d = truncate16 dMid)) zs).symm)
      rw [heq]
      exact hadapt)
  simpa only [hadd] using hmain

theorem hitSk_bound (l : Layout) (b : Budget) (A : Adversary n) (q : Nat)
    (hle : 287743 ≤ q) :
    (jointWorlds n q).countP (zeroSfSkEvent l b A) * domain.length ≤
      total n q * ((b.hash + 134659) * 2^128) := by
  apply countP_jointWorlds_of_entropy_bound n q (b.hash + 134659)
  intro r ds hds
  have hdsLen : 287743 ≤ ds.length := by rw [draws_len hds]; exact hle
  have hlt : 287742 < ds.length := by omega
  have hdMid : ds[287742]? = some ds[287742] := List.getElem?_eq_getElem hlt
  let P := fun (seedWord : Fin SeedRange) (e : Fin (2^384)) =>
    decide ((splitSeed e).2.2 = seedWord) &&
    (zeroSfPubQueries l b A (seedNode seedWord) (truncate16 ds[287742]) r (ds.drop 287743)).any fun a =>
      decide ((a.drop 86).take 16 = beBytes 16 (e.val / 2^256))
  have hsum : (List.finRange (2^384)).countP (fun e => zeroSfSkEvent l b A (e, r, ds)) ≤
      ((List.finRange SeedRange).map fun sw => (List.finRange (2^384)).countP (P sw)).sum := by
    have hin : ∀ e ∈ List.finRange (2^384),
        zeroSfSkEvent l b A (e, r, ds) = true →
        (List.finRange SeedRange).any (fun sw => P sw e) = true := by
      intro e _ he
      dsimp only [zeroSfSkEvent] at he
      rw [hdMid] at he
      refine List.any_eq_true.mpr ⟨(splitSeed e).2.2, List.mem_finRange _, ?_⟩
      simp [P, he]
    exact Nat.le_trans (List.countP_mono_left hin)
      (@countP_any_le_sum (Fin (2^384)) (Fin SeedRange)
        (List.finRange (2^384)) (List.finRange SeedRange) (fun e sw => P sw e))
  have hperSw : ∀ sw ∈ List.finRange SeedRange,
      (List.finRange (2^384)).countP (P sw) ≤ (b.hash + 134659) * 2^128 := by
    intro sw _
    let qs := zeroSfPubQueries l b A (seedNode sw) (truncate16 ds[287742]) r (ds.drop 287743)
    have hqsLen : qs.length ≤ b.hash + 134659 := pubPrefixBounded_length ..
    have hcover : (List.finRange (2^384)).countP (P sw) ≤
        (qs.map fun a => (List.finRange (2^384)).countP (fun e =>
          decide (beBytes 16 (e.val / 2^256) = (a.drop 86).take 16 ∧
            (splitSeed e).2.2 = sw))).sum := by
      have hin : ∀ e ∈ List.finRange (2^384), P sw e = true →
          qs.any (fun a =>
            decide (beBytes 16 (e.val / 2^256) = (a.drop 86).take 16 ∧
              (splitSeed e).2.2 = sw)) = true := by
        intro e _ he
        simp only [P, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at he
        rcases he with ⟨hsw, a, ha, hsk⟩
        exact List.any_eq_true.mpr ⟨a, ha, decide_eq_true ⟨hsk.symm, hsw⟩⟩
      exact Nat.le_trans (List.countP_mono_left hin)
        (countP_any_le_sum (List.finRange (2^384)) qs
          (fun e a => decide (beBytes 16 (e.val / 2^256) = (a.drop 86).take 16 ∧ (splitSeed e).2.2 = sw)))
    apply Nat.le_trans hcover
    apply Nat.le_trans (list_sum_le_of_forall _ _ (2^128) ?_) (Nat.mul_le_mul_right _ hqsLen)
    intro a _
    by_cases ha16 : ((a.drop 86).take 16).length = 16
    · exact fixed_sk_seed_count ⟨(a.drop 86).take 16, ha16⟩ sw
    · have hzero : (List.finRange (2^384)).countP (fun e =>
          decide (beBytes 16 (e.val / 2^256) = (a.drop 86).take 16 ∧
            (splitSeed e).2.2 = sw)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro e _ he
        have heq := (of_decide_eq_true he).1
        apply ha16
        rw [← heq, beBytes_length]
      rw [hzero]
      exact Nat.zero_le _
  apply Nat.le_trans hsum
  apply Nat.le_trans (list_sum_le_of_forall _ _ ((b.hash + 134659) * 2^128) hperSw)
  rw [List.length_finRange, show (SeedRange * ((b.hash + 134659) * 2^128) : Nat) =
      (b.hash + 134659) * 2^256 by unfold SeedRange; ac_rfl]
  exact Nat.le_refl _

theorem hitPrefix_bound (l : Layout) (b : Budget) (A : Adversary n) (q : Nat)
    (hle : 287743 ≤ q) :
    (jointWorlds n q).countP (zeroSfPrefixEvent l b A) * domain.length ≤
      total n q * (287742 * ((b.hash + 134659) * 2^128)) := by
  let aLen := 287742
  let bLen := q - 287742
  have hadd : aLen + bLen = q := Nat.add_sub_of_le (by omega)
  let P : Fin (2^384) → Fin n → List Digest → List Digest → Bool :=
    fun e r ys zs => match zs with
      | [] => false
      | dMid :: tail =>
        let qs := zeroSfPubQueries l b A (seedNode (splitSeed e).2.2) (truncate16 dMid) r tail
        ys.any fun d => qs.any fun inp => decide ((inp.drop 86).take 16 = (truncate16 d).val)
  have hrew : (jointWorlds n q).countP (zeroSfPrefixEvent l b A) =
      (jointWorlds n (aLen + bLen)).countP
        (fun w => P w.1 w.2.1 (w.2.2.take aLen) (w.2.2.drop aLen)) := by
    rw [hadd]
    apply List.countP_congr
    intro w hw
    have hwLen : w.2.2.length = q := mem_jointWorlds_draws_len hw
    have hlt287 : 287742 < w.2.2.length := by omega
    have hdMid : w.2.2[287742]? = some w.2.2[287742] := List.getElem?_eq_getElem hlt287
    have hdrop287 : w.2.2.drop aLen = w.2.2[287742] :: w.2.2.drop 287743 :=
      List.drop_eq_getElem_cons hlt287
    dsimp only [zeroSfPrefixEvent, P]
    rw [hdMid, hdrop287]
  rw [hrew]
  have hmain := countP_jointWorlds_of_draws_add_left n aLen bLen P
    (287742 * ((b.hash + 134659) * 2^128)) (by
    intro e r zs _
    cases zs with
    | nil => simp [P]
    | cons dMid tail =>
      let qs := zeroSfPubQueries l b A (seedNode (splitSeed e).2.2) (truncate16 dMid) r tail
      let bad : Unit → Digest → Bool := fun _ d =>
        qs.any fun inp => decide ((inp.drop 86).take 16 = (truncate16 d).val)
      have hcap : ∀ s : Unit, domain.countP (bad s) ≤ (b.hash + 134659) * 2^128 := by
        intro _
        have hcov : domain.countP (bad ()) ≤
            (qs.map fun inp => domain.countP fun d =>
              decide ((inp.drop 86).take 16 = (truncate16 d).val)).sum :=
          countP_any_le_sum domain qs (fun d inp => decide ((inp.drop 86).take 16 = (truncate16 d).val))
        have hterm : ∀ inp ∈ qs,
            domain.countP (fun d => decide ((inp.drop 86).take 16 = (truncate16 d).val)) ≤ 2^128 := by
          intro inp _
          by_cases h16 : ((inp.drop 86).take 16).length = 16
          · have hf := prefix_fiber ⟨(inp.drop 86).take 16, h16⟩
            have hEq : domain.countP (fun d => decide ((inp.drop 86).take 16 = (truncate16 d).val)) =
                domain.countP (fun d => decide (truncate16 d = ⟨(inp.drop 86).take 16, h16⟩)) := by
              apply List.countP_congr
              intro d _
              simp [Subtype.ext_iff, eq_comm]
            rw [hEq]
            exact hf
          · have hzero : domain.countP (fun d => decide ((inp.drop 86).take 16 = (truncate16 d).val)) = 0 := by
              apply List.countP_eq_zero.mpr
              intro d _ hd
              apply h16
              rw [of_decide_eq_true hd, (truncate16 d).property]
            rw [hzero]
            exact Nat.zero_le _
        exact Nat.le_trans hcov
          (Nat.le_trans (list_sum_le_of_forall _ _ (2^128) hterm)
            (Nat.mul_le_mul_right _ (pubPrefixBounded_length ..)))
      have hadapt := Probability.adaptive_hits domain bad (fun _ _ => ())
        ((b.hash + 134659) * 2^128) hcap () aLen
      have heq : (draws domain aLen).countP (fun ys => P e r ys (dMid :: tail)) =
          (draws domain aLen).countP (Probability.hits bad (fun _ _ => ()) ()) := by
        apply List.countP_congr
        intro ys _
        exact iff_of_eq (congrArg (· = true) (hits_const_eq_any (bad ()) ys).symm)
      rw [heq]
      exact hadapt)
  simpa only [hadd] using hmain

end Shrincs.Security.ROM.ZeroSfRoot
