import Statements.Binding
import Proofs.DigestSpace

namespace Shrincs.Security.RogueMbs
open Shrincs Shrincs.Binding Shrincs.Security Shrincs.Security.DigestSpace

/-- Splitting multi-tree hypertree verification along prefix `xs` and suffix `ys`
    (`FND-002215`: layers `0..3` vs top layer `4`). -/
theorem recoverLayers_append [HashSemantics] (seed msg : Node) (sig : List Node)
    (xs ys : List Stateless.Site) :
    Stateless.recoverLayers seed msg sig (xs ++ ys) =
      Stateless.recoverLayers seed
        (Stateless.recoverLayers seed msg sig xs)
        (sig.drop (44 * xs.length)) ys := by
  induction xs generalizing msg sig with
  | nil => simp [Stateless.recoverLayers]
  | cons site rest ih =>
    simp only [List.cons_append, List.length_cons]
    change Stateless.recoverLayers seed (Stateless.xmssRecover seed site msg (sig.take 44))
        (sig.drop 44) (rest ++ ys) =
      Stateless.recoverLayers seed
        (Stateless.recoverLayers seed (Stateless.xmssRecover seed site msg (sig.take 44))
          (sig.drop 44) rest)
        (sig.drop (44 * (rest.length + 1))) ys
    rw [ih, List.drop_drop]
    congr 2
    omega

/-- For any tree selector `tree < 2^36`, layer `4` of SHRINCS has XMSS height `4`,
    index `0`, and `keypair` determined exclusively by the top `9` bits
    `(tree / 512^3) % 512`. -/
theorem layerSite_layer4 {tree leaf : Nat} (htree : tree < 2^36) :
    Stateless.layerSite tree leaf 4 =
      { position := { height := 4, index := 0 }, keypair := (tree / 512^3) % 512 } := by
  unfold Stateless.layerSite
  have hdiv : tree / 512^4 = 0 :=
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le htree (by decide))
  simp [hdiv]

private theorem selection_sites_split (sel : Stateless.Selection) :
    sel.sites = sel.sites.take 4 ++ sel.sites.drop 4 := by
  exact (List.take_append_drop 4 sel.sites).symm

private theorem selection_sites_take4_len (sel : Stateless.Selection) :
    (sel.sites.take 4).length = 4 := by
  have hlen : sel.sites.length = 5 := by
    simp [Stateless.Selection.sites, Params.layers]
  rw [List.length_take, hlen]
  decide

private theorem selection_sites_drop4_eq {sel : Stateless.Selection} (ht : sel.tree < 2^36) :
    sel.sites.drop 4 =
      [{ position := { height := 4, index := 0 }, keypair := (sel.tree / 512^3) % 512 }] := by
  have hsites : sel.sites =
      [Stateless.layerSite sel.tree sel.leaf 0,
       Stateless.layerSite sel.tree sel.leaf 1,
       Stateless.layerSite sel.tree sel.leaf 2,
       Stateless.layerSite sel.tree sel.leaf 3,
       Stateless.layerSite sel.tree sel.leaf 4] := by
    simp [Stateless.Selection.sites, Params.layers, List.range_succ]
  rw [hsites]
  simp [layerSite_layer4 ht]

private theorem selectDigest_tree_lt (d : Digest) :
    (Stateless.selectDigest d).tree < 2^36 := by
  unfold Stateless.selectDigest
  exact Nat.mod_lt _ (by decide)

/-- Stateless rogue-signer MBS equivocation (`FND-002215`):
    for a fixed `pk` and single stateless signature `255 :: body`, if two message-context
    pairs `(msg₁, ctx₁)` and `(msg₂, ctx₂)` agree on the top 9 bits `sel.tree / 512^3`
    AND collide at the 128-bit layer-3 `recoverLayers` output node, then `255 :: body`
    verifies identically for both messages (showing `stateless_opening` does not prevent
    rogue-signer multi-message binding failure). -/
theorem rogue_stateless_mbs_of_layer3_collision [HashSemantics]
    {pk body msg₁ ctx₁ msg₂ ctx₂ : Bytes}
    {key : StatefulPublicKey} {s : Stateless.Signature} {f₁ f₂ : Bytes}
    (hpk : StatefulPublicKey.parse pk = some key)
    (hsig : parseStatelessBody body = some s)
    (hf₁ : boundMessage ctx₁ key.sfRoot msg₁ = Except.ok f₁)
    (hf₂ : boundMessage ctx₂ key.sfRoot msg₂ = Except.ok f₂)
    (htop : (Stateless.select key s.r f₁).tree / 512^3 =
            (Stateless.select key s.r f₂).tree / 512^3)
    (hcol :
      let sel₁ := Stateless.select key s.r f₁
      let sel₂ := Stateless.select key s.r f₂
      Stateless.recoverLayers key.seed
          (Stateless.forsRecover key.seed sel₁.bottom sel₁.indices s.fors.val)
          s.ht.val (sel₁.sites.take 4) =
        Stateless.recoverLayers key.seed
          (Stateless.forsRecover key.seed sel₂.bottom sel₂.indices s.fors.val)
          s.ht.val (sel₂.sites.take 4)) :
    Shrincs.verify msg₁ (255 :: body) ctx₁ pk =
      Shrincs.verify msg₂ (255 :: body) ctx₂ pk := by
  let sel₁ := Stateless.select key s.r f₁
  let sel₂ := Stateless.select key s.r f₂
  have ht1 : sel₁.tree < 2^36 := selectDigest_tree_lt _
  have ht2 : sel₂.tree < 2^36 := selectDigest_tree_lt _
  have hdrop : sel₁.sites.drop 4 = sel₂.sites.drop 4 := by
    rw [selection_sites_drop4_eq ht1, selection_sites_drop4_eq ht2, htop]
  have hlen1 := selection_sites_take4_len sel₁
  have hlen2 := selection_sites_take4_len sel₂
  have hrec :
      Stateless.recoverLayers key.seed
          (Stateless.forsRecover key.seed sel₁.bottom sel₁.indices s.fors.val)
          s.ht.val sel₁.sites =
        Stateless.recoverLayers key.seed
          (Stateless.forsRecover key.seed sel₂.bottom sel₂.indices s.fors.val)
          s.ht.val sel₂.sites := by
    rw [selection_sites_split sel₁, selection_sites_split sel₂,
      recoverLayers_append, recoverLayers_append, hlen1, hlen2, hdrop]
    change Stateless.recoverLayers key.seed _ _ _ = Stateless.recoverLayers key.seed _ _ _
    rw [hcol]
  simp only [Shrincs.verify, hpk, hf₁, hf₂, hsig, Id.run, pure, Stateless.verify]
  rw [hrec]

/-- Helper: every byte splits cleanly into its high and low 4-bit nibbles. -/
private theorem nibbles_injective (xs ys : Bytes)
    (h : xs.flatMap (fun b => [b.toNat / 16, b.toNat % 16]) =
         ys.flatMap (fun b => [b.toNat / 16, b.toNat % 16])) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨hhi, hlo, htail⟩
      have hx : x = y := by
        have hd1 := Nat.div_add_mod x.toNat 16
        have hd2 := Nat.div_add_mod y.toNat 16
        have hnat : x.toNat = y.toNat := by omega
        exact UInt8.ofBitVec.injEq _ _ |>.mpr (BitVec.eq_of_toNat_eq hnat)
      rw [hx, ih ys htail]

/-- Valid `wotsDigits` decompositions are injective on 16-byte `Node`s. -/
theorem wotsDigits_injective {n₁ n₂ : Node} {d : List Nat}
    (h₁ : wotsDigits n₁ = some d) (h₂ : wotsDigits n₂ = some d) : n₁ = n₂ := by
  unfold wotsDigits at h₁ h₂
  by_cases hs₁ : (List.flatMap (fun byte => [byte.toNat / 16, byte.toNat % 16]) n₁.val).sum = Params.targetSum
  · simp only [hs₁, ↓reduceIte, Option.some.injEq] at h₁
    by_cases hs₂ : (List.flatMap (fun byte => [byte.toNat / 16, byte.toNat % 16]) n₂.val).sum = Params.targetSum
    · simp only [hs₂, ↓reduceIte, Option.some.injEq] at h₂
      exact Subtype.ext (nibbles_injective n₁.val n₂.val (h₁.trans h₂.symm))
    · simp only [hs₂, ↓reduceIte] at h₂
      cases h₂
  · simp only [hs₁, ↓reduceIte] at h₁
    cases h₁

/-- The all-zero 16-byte word is filtered out by `wotsDigits` (`0 ≠ Params.targetSum`). -/
theorem zeroNode_not_wotsValid :
    wotsDigits ⟨List.replicate 16 0, by simp⟩ = none := by
  decide

/-- Stateful rogue-signer MBS equivalence (`FND-000020`):
    for a fixed `pk` and stateful signature `sig` (`head? ≠ some 255`), once two
    message-context pairs `(msg₁, ctx₁)` and `(msg₂, ctx₂)` produce equal `wotsDigits`
    (equivalently, collide on the 128-bit `grindHash` `Node`), `verifyStateful`
    produces the exact same boolean verdict for both pairs. -/
theorem rogue_stateful_mbs_of_grind_equal [HashSemantics]
    {pk sig msg₁ ctx₁ msg₂ ctx₂ : Bytes}
    {key : StatefulPublicKey} {s : StatefulSignature} {f₁ f₂ : Bytes}
    (hctx₁ : ctx₁.length ≤ 255) (hctx₂ : ctx₂.length ≤ 255)
    (htag : sig.head? ≠ some 255)
    (hpk : StatefulPublicKey.parse pk = some key)
    (hsig : parseStateful sig = some s)
    (hf₁ : boundMessage ctx₁ key.slRoot msg₁ = Except.ok f₁)
    (hf₂ : boundMessage ctx₂ key.slRoot msg₂ = Except.ok f₂)
    (hgrind :
      grindHash evalHash key.seed s.position
          (messageHash evalHash s.randomizer key.seed key.sfRoot s.position f₁) s.counter =
        grindHash evalHash key.seed s.position
          (messageHash evalHash s.randomizer key.seed key.sfRoot s.position f₂) s.counter) :
    Shrincs.verify msg₁ sig ctx₁ pk = Shrincs.verify msg₂ sig ctx₂ pk := by
  have hvis : ∀ msg sig ctx pk, sig.head? ≠ some 255 →
      Shrincs.verify msg sig ctx pk = Shrincs.verifyStateful msg sig ctx pk := by
    intro m sg c p hne
    cases sg with
    | nil => rfl
    | cons b bs =>
      have hb : b ≠ 255 := fun h => hne (by simp [h])
      simp only [Shrincs.verify]
      split
      · next h => cases h; exact False.elim (hb rfl)
      · rfl
  rw [hvis _ _ _ _ htag, hvis _ _ _ _ htag]
  have hnc₁ : ¬ ctx₁.length > 255 := Nat.not_lt.mpr hctx₁
  have hnc₂ : ¬ ctx₂.length > 255 := Nat.not_lt.mpr hctx₂
  simp only [Shrincs.verifyStateful, Shrincs.verifyStatefulWith, hnc₁, hnc₂, ↓reduceIte,
    hpk, hsig, hf₁, hf₂, Bind.bind, Pure.pure, Id.run, WotsC.recover]
  dsimp only [grindHash, Functor.map] at hgrind ⊢
  rw [hgrind]

/-- Exact 128-bit target-table fiber bound via `DigestSpace.prefix_fiber`:
    any list `targets : List Node` of 16-byte candidate prefixes matches at most
    `targets.length * 2^128` digests out of `2^256`. -/
theorem table_prefix_fiber (targets : List Node) :
    domain.countP (fun d => targets.any (fun y => decide (truncate16 d = y))) ≤
      targets.length * 2^128 := by
  induction targets with
  | nil => simp
  | cons y ys ih =>
    have hsplit : ∀ d : Digest,
        ((y :: ys).any (fun z => decide (truncate16 d = z))) =
          (decide (truncate16 d = y) || ys.any (fun z => decide (truncate16 d = z))) := by
      intro d; rfl
    have hle : domain.countP (fun d => (y :: ys).any (fun z => decide (truncate16 d = z))) ≤
        domain.countP (fun d => decide (truncate16 d = y)) +
          domain.countP (fun d => ys.any (fun z => decide (truncate16 d = z))) := by
      have hcongr : domain.countP (fun d => (y :: ys).any (fun z => decide (truncate16 d = z))) =
          domain.countP (fun d => decide (truncate16 d = y) ||
            ys.any (fun z => decide (truncate16 d = z))) :=
        List.countP_congr (fun d _ => by simp only [hsplit])
      rw [hcongr]
      clear hcongr
      induction domain with
      | nil => simp
      | cons d ds ihd =>
        simp only [List.countP_cons]
        cases decide (truncate16 d = y) <;> cases ys.any (fun z => decide (truncate16 d = z)) <;>
          simp <;> omega
    have hhead := prefix_fiber y
    simp only [List.length_cons]
    calc
      domain.countP (fun d => (y :: ys).any (fun z => decide (truncate16 d = z)))
          ≤ 2^128 + ys.length * 2^128 := Nat.le_trans hle (Nat.add_le_add hhead ih)
      _ = (ys.length + 1) * 2^128 := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Ideal-oracle birthday bound for rogue-signer MBS (`FND-002215`, `FND-000020`):
    in `q` adaptive digest draws against a candidate table `targets` of size at most `Q`
    (e.g. valid layer-3 `Node`s or valid constant-sum `grindHash` `Node`s), a 128-bit
    prefix match occurs with probability at most `(q * Q * 2^128) / 2^256`, yielding
    the `Q ≈ 2^64` collision threshold (and `2^67` raw `grindHash` calls when filtering
    by constant-sum density `~2^-6` -> `~2^3` penalty factor). -/
theorem adaptive_mbs_collision_bound (targets : List Node) (q : Nat) :
    (Grinding.draws domain q).countP
        (fun ds => ds.any (fun d => targets.any (fun y => decide (truncate16 d = y)))) *
        domain.length ≤
      domain.length^q * (q * targets.length * 2^128) := by
  let hit : Unit → Digest → Bool := fun _ d =>
    targets.any (fun y => decide (truncate16 d = y))
  have hcap : ∀ s : Unit, domain.countP (hit s) ≤ targets.length * 2^128 :=
    fun _ => table_prefix_fiber targets
  have hadapt := Probability.adaptive_hits domain hit (fun _ _ => ()) (targets.length * 2^128) hcap () q
  have heq : ∀ ds : List Digest,
      Probability.hits hit (fun _ _ => ()) () ds =
        ds.any (fun d => targets.any (fun y => decide (truncate16 d = y))) := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d ds ih => simp [Probability.hits, hit, ih]
  have hcongr :
      (Grinding.draws domain q).countP
          (fun ds => ds.any (fun d => targets.any (fun y => decide (truncate16 d = y)))) =
        (Grinding.draws domain q).countP (Probability.hits hit (fun _ _ => ()) ()) :=
    List.countP_congr (fun ds _ => by simp only [heq])
  rw [hcongr]
  simpa only [Nat.mul_assoc] using hadapt

end Shrincs.Security.RogueMbs
