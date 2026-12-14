import Statements.Binding
import Proofs.DigestSpace

namespace Shrincs.Security.RogueMbs
open Shrincs Shrincs.Binding Shrincs.Security Shrincs.Security.DigestSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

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

-- Exact constant-sum (`wotsDigits`) density for `FND-000020` (`< 1/64` of `2^128` nodes / `2^256` digests).

def wotsZipAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: wotsZipAdd xs ys

def wotsAddShifts : Nat → List Nat → List Nat
  | 0, _ => []
  | k + 1, xs => wotsZipAdd xs (0 :: wotsAddShifts k xs)

def wotsDpList : Nat → List Nat
  | 0 => [1]
  | n + 1 => (wotsAddShifts 16 (wotsDpList n)).take 241

def wotsValidNodeCount : Nat := (wotsDpList 32)[240]?.getD 0

private theorem getElem?_getD_take (xs : List Nat) (n s : Nat) (hs : s < n) :
    (xs.take n)[s]?.getD 0 = xs[s]?.getD 0 := by
  rw [List.getElem?_take_of_lt hs]

private theorem zipAdd_getD (xs ys : List Nat) (s : Nat) :
    (wotsZipAdd xs ys)[s]?.getD 0 = xs[s]?.getD 0 + ys[s]?.getD 0 := by
  induction xs generalizing ys s with
  | nil => simp [wotsZipAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [wotsZipAdd]
    | cons y ys =>
      cases s with
      | zero => simp [wotsZipAdd]
      | succ s => simp [wotsZipAdd, ih ys s]

private theorem range_succ_cons (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ihn =>
    calc
      List.range (n + 2) = List.range (n + 1) ++ [n + 1] := @List.range_succ (n + 1)
      _ = (0 :: (List.range n).map (· + 1)) ++ [n + 1] := by rw [ihn]
      _ = 0 :: ((List.range n).map (· + 1) ++ [n + 1]) := rfl
      _ = 0 :: (List.range (n + 1)).map (· + 1) := by
        rw [@List.range_succ n, List.map_append, List.map_singleton]

private theorem addShifts_getD (k : Nat) (xs : List Nat) (s : Nat) :
    (wotsAddShifts k xs)[s]?.getD 0 =
      ((List.range k).map fun d => if d ≤ s then xs[s - d]?.getD 0 else 0).sum := by
  induction k generalizing s with
  | zero => simp [wotsAddShifts]
  | succ k ih =>
    rw [wotsAddShifts, zipAdd_getD, range_succ_cons k, List.map_cons, List.map_map, List.sum_cons]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Function.comp_def]
    congr 1
    cases s with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some]
      symm
      have h0 : ∀ rs : List Nat,
          (rs.map fun x => if x + 1 ≤ 0 then xs[0 - (x + 1)]?.getD 0 else 0).sum = 0 := by
        intro rs
        induction rs with
        | nil => simp
        | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; rfl
      exact h0 (List.range k)
    | succ s =>
      simp only [List.getElem?_cons_succ, ih s]
      congr 1
      apply List.map_congr_left
      intro d _
      by_cases hd : d ≤ s
      · have hd' : d + 1 ≤ s + 1 := Nat.succ_le_succ hd
        simp [hd, hd', Nat.succ_sub_succ]
      · have hd' : ¬ d + 1 ≤ s + 1 := fun h => hd (Nat.le_of_succ_le_succ h)
        simp [hd, hd']

private theorem dpList_succ_getD (n s : Nat) (hs : s ≤ 240) :
    (wotsDpList (n + 1))[s]?.getD 0 =
      ((List.range 16).map fun d => if d ≤ s then (wotsDpList n)[s - d]?.getD 0 else 0).sum := by
  rw [wotsDpList, getElem?_getD_take _ 241 s (by omega), addShifts_getD]

/-- Exact verified `FND-000020` density ratio: fewer than `1/64` (`2^-6`) of all
    `2^128` 16-byte nodes pass the WOTS+C constant-sum check (`targetSum = 240`),
    raising the ideal-oracle collision cost factor by `> 8×` (`2^64` → `~2^67`). -/
theorem wotsValidNodeCount_ratio : wotsValidNodeCount * 64 < 2^128 := by
  decide

private theorem wotsValidNodeCount_def_eq :
    wotsValidNodeCount = (wotsDpList (2 * 16))[240]?.getD 0 := rfl

attribute [local irreducible] wotsDpList wotsValidNodeCount

private theorem range_add_split (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ihb =>
    rw [← Nat.add_assoc, List.range_succ, ihb, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc]

private theorem sum_range_mul16 (n : Nat) (g : Nat → Nat → Nat) :
    ((List.range (n * 16)).map fun b => g (b / 16) (b % 16)).sum =
      ((List.range n).map fun hi => ((List.range 16).map fun lo => g hi lo).sum).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : List.range ((n + 1) * 16) =
        List.range (n * 16) ++ (List.range 16).map (n * 16 + ·) := by
      rw [Nat.add_mul, Nat.one_mul]
      exact range_add_split (n * 16) 16
    rw [hsplit, List.map_append, List.sum_append, ih]
    conv => rhs; rw [@List.range_succ n, List.map_append, List.map_singleton, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    apply congrArg (_ + ·)
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro lo hlo
    have hlo16 : lo < 16 := List.mem_range.mp hlo
    have hdiv : (n * 16 + lo) / 16 = n := by
      rw [Nat.mul_comm n 16, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlo16, Nat.add_zero]
    have hmod : (n * 16 + lo) % 16 = lo := by
      rw [Nat.mul_comm n 16, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo16]
    dsimp only [Function.comp_def]
    rw [hdiv, hmod]

private def allByteLists : Nat → List Bytes
  | 0 => [[]]
  | k + 1 => (List.range 256).flatMap fun b => (allByteLists k).map (b.toUInt8 :: ·)

private theorem mem_allByteLists (k : Nat) (bs : Bytes) :
    bs ∈ allByteLists k ↔ bs.length = k := by
  induction k generalizing bs with
  | zero =>
    simp [allByteLists, List.length_eq_zero_iff]
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨b, _, hxs⟩ := List.mem_flatMap.mp h
      obtain ⟨xs, hxs', rfl⟩ := List.mem_map.mp hxs
      simp [(ih xs).mp hxs']
    · intro hlen
      cases bs with
      | nil => simp at hlen
      | cons hd tl =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        refine List.mem_flatMap.mpr ⟨hd.toNat, List.mem_range.mpr hd.toNat_lt,
          List.mem_map.mpr ⟨tl, (ih tl).mpr hlen, ?_⟩⟩
        simp

private def byteNibbleSum (bs : Bytes) : Nat :=
  (bs.flatMap fun b => [b.toNat / 16, b.toNat % 16]).sum

private theorem countP_flatMap_eq_sum {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    (xs.flatMap f).countP p = (xs.map fun x => (f x).countP p).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.countP_append, ih]

private theorem step_256_to_dp (F G : Nat → Nat) (s : Nat)
    (hstep : ∀ u ≤ s, G u = ((List.range 16).map fun d => if d ≤ u then F (u - d) else 0).sum) :
    ((List.range 256).map fun b =>
        if b / 16 + b % 16 ≤ s then F (s - (b / 16 + b % 16)) else 0).sum =
      ((List.range 16).map fun hi => if hi ≤ s then G (s - hi) else 0).sum := by
  have h16 : List.range 256 = List.range (16 * 16) := rfl
  rw [h16]
  change ((List.range (16 * 16)).map fun b =>
      (fun hi lo => if hi + lo ≤ s then F (s - (hi + lo)) else 0) (b / 16) (b % 16)).sum = _
  rw [sum_range_mul16 16 (fun hi lo => if hi + lo ≤ s then F (s - (hi + lo)) else 0)]
  congr 1
  apply List.map_congr_left
  intro hi _
  by_cases hhi : hi ≤ s
  · simp only [hhi, ↓reduceIte, hstep (s - hi) (Nat.sub_le s hi)]
    congr 1
    apply List.map_congr_left
    intro lo _
    by_cases hlo : lo ≤ s - hi
    · have hhl : hi + lo ≤ s := by omega
      have hsub : s - hi - lo = s - (hi + lo) := by omega
      simp [hlo, hhl, hsub]
    · have hhl : ¬ hi + lo ≤ s := by omega
      simp [hlo, hhl]
  · simp only [hhi, ↓reduceIte]
    have hzero : ∀ xs : List Nat,
        (∀ x ∈ xs, (if hi + x ≤ s then F (s - (hi + x)) else 0) = 0) →
        (xs.map fun lo => if hi + lo ≤ s then F (s - (hi + lo)) else 0).sum = 0 := by
      intro xs hx
      induction xs with
      | nil => simp
      | cons y ys ihy => simp [hx y (by simp), ihy (fun z hz => hx z (by simp [hz]))]
    exact hzero (List.range 16) (fun lo _ => by
      have : ¬ hi + lo ≤ s := by omega
      simp [this])

private theorem allByteLists_nibble_count (k s : Nat) (hs : s ≤ 240) :
    (allByteLists k).countP (fun bs => decide (byteNibbleSum bs = s)) =
      (wotsDpList (2 * k))[s]?.getD 0 := by
  induction k generalizing s with
  | zero =>
    cases s with
    | zero => simp [allByteLists, byteNibbleSum, wotsDpList]
    | succ s => simp [allByteLists, byteNibbleSum, wotsDpList]
  | succ k ih =>
    simp only [allByteLists, countP_flatMap_eq_sum]
    have hmap :
        ((List.range 256).map fun b =>
          ((allByteLists k).map (b.toUInt8 :: ·)).countP (fun bs => decide (byteNibbleSum bs = s))).sum =
        ((List.range 256).map fun b =>
          let hi := b / 16
          let lo := b % 16
          if hi + lo ≤ s then (wotsDpList (2 * k))[s - (hi + lo)]?.getD 0 else 0).sum := by
      congr 1
      apply List.map_congr_left
      intro b hb
      have hb256 : b < 256 := List.mem_range.mp hb
      have hbu : b.toUInt8.toNat = b := Nat.mod_eq_of_lt hb256
      rw [List.countP_map]
      have hpred : (fun bs => decide (byteNibbleSum (b.toUInt8 :: bs) = s)) =
          (fun bs => if b / 16 + b % 16 ≤ s then decide (byteNibbleSum bs = s - (b / 16 + b % 16)) else false) := by
        funext bs
        have hstep : byteNibbleSum (b.toUInt8 :: bs) = (b / 16 + b % 16) + byteNibbleSum bs := by
          simp only [byteNibbleSum, List.flatMap_cons, List.sum_append, List.sum_cons, List.sum_nil,
            hbu]
          omega
        by_cases hle : b / 16 + b % 16 ≤ s
        · simp [hle, hstep]
          omega
        · simp [hle, hstep]
          omega
      have hcongr : (allByteLists k).countP ((fun bs => decide (byteNibbleSum bs = s)) ∘ (b.toUInt8 :: ·)) =
          (allByteLists k).countP (fun bs =>
            if b / 16 + b % 16 ≤ s then decide (byteNibbleSum bs = s - (b / 16 + b % 16)) else false) := by
        apply List.countP_congr
        intro bs _
        change decide (byteNibbleSum (b.toUInt8 :: bs) = s) = true ↔ _
        exact iff_of_eq (congrArg (· = true) (congrFun hpred bs))
      rw [hcongr]
      by_cases hle : b / 16 + b % 16 ≤ s
      · simp only [hle, ↓reduceIte]
        exact ih (s - (b / 16 + b % 16)) (by omega)
      · simp [hle]
    rw [hmap]
    have h1 := step_256_to_dp
      (fun u => (wotsDpList (2 * k))[u]?.getD 0)
      (fun u => (wotsDpList (2 * k + 1))[u]?.getD 0)
      s (fun u hu => dpList_succ_getD (2 * k) u (Nat.le_trans hu hs))
    rw [h1, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ← dpList_succ_getD (2 * k + 1) s hs]

private def allNodes16 : List Node :=
  (allByteLists 16).pmap (fun bs h => ⟨bs, h⟩) (fun bs hbs => (mem_allByteLists 16 bs).mp hbs)

private theorem mem_allNodes16 (n : Node) : n ∈ allNodes16 := by
  rcases n with ⟨bs, hbs⟩
  exact List.mem_pmap.mpr ⟨bs, (mem_allByteLists 16 bs).mpr hbs, rfl⟩

/-- Exact count of `Node` values satisfying WOTS+C constant-sum validity (`sum = 240`). -/
theorem wotsValidNodeCount_exact :
    allNodes16.countP (fun n => (wotsDigits n).isSome) = wotsValidNodeCount := by
  have hlen : Params.targetSum = 240 := rfl
  have hpmap : ∀ (xs : List Bytes) (hxs : ∀ bs ∈ xs, bs.length = 16),
      (xs.pmap (fun bs h => (⟨bs, h⟩ : Node)) hxs).countP (fun n => (wotsDigits n).isSome) =
        xs.countP (fun bs => decide (byteNibbleSum bs = 240)) := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.pmap_cons, List.countP_cons, ih]
      congr 1
      have hx : ((wotsDigits ⟨x, hxs x (by simp)⟩).isSome) = decide (byteNibbleSum x = 240) := by
        unfold wotsDigits byteNibbleSum
        rw [hlen]
        by_cases heq : (x.flatMap fun b => [b.toNat / 16, b.toNat % 16]).sum = 240
        · simp [heq]
        · simp [heq]
      simp [hx]
  rw [wotsValidNodeCount_def_eq]
  exact (hpmap (allByteLists 16) _).trans (allByteLists_nibble_count 16 240 (by decide))

/-- Exact verified `FND-000020` density ratio: fewer than `1/64` (`2^-6`) of all
    `2^128` 16-byte nodes pass the WOTS+C constant-sum check (`targetSum = 240`),
    raising the ideal-oracle collision cost factor by `> 8×` (`2^64` → `~2^67`). -/
private def validWotsNodes16 : List Node :=
  allNodes16.filter (fun n => (wotsDigits n).isSome)

attribute [local irreducible] allByteLists allNodes16 validWotsNodes16 domain

/-- Ideal-oracle `FND-000020` digest-space density: strictly fewer than `1/64` of all
    `2^256` digests yield valid `wotsDigits` upon `truncate16`. -/
theorem domain_wotsValid_density :
    domain.countP (fun d => (wotsDigits (truncate16 d)).isSome) * 64 < 2^256 := by
  have hcov : ∀ d ∈ domain, (wotsDigits (truncate16 d)).isSome = true →
      truncate16 d ∈ validWotsNodes16 := by
    intro d _ hd
    unfold validWotsNodes16
    exact List.mem_filter.mpr ⟨mem_allNodes16 (truncate16 d), hd⟩
  have htc := Probability.target_count domain truncate16 validWotsNodes16 (2^128) prefix_fiber
  have hsub : domain.countP (fun d => (wotsDigits (truncate16 d)).isSome) ≤
      domain.countP (fun d => decide (truncate16 d ∈ validWotsNodes16)) := by
    apply List.countP_mono_left
    intro d hd hw
    exact decide_eq_true (hcov d hd hw)
  have hmem_eq : domain.countP (fun d => decide (truncate16 d ∈ validWotsNodes16)) =
      domain.countP (fun x => @decide (truncate16 x ∈ validWotsNodes16)
        (@List.instDecidableMemOfLawfulBEq Node instBEqOfDecidableEq _ (truncate16 x) validWotsNodes16)) := by
    apply List.countP_congr
    intro d _
    simp only [decide_eq_true_eq]
  rw [hmem_eq] at hsub
  have hlen : validWotsNodes16.length = wotsValidNodeCount := by
    unfold validWotsNodes16
    rw [← List.countP_eq_length_filter]
    exact wotsValidNodeCount_exact
  have hdom : domain.countP (fun d => (wotsDigits (truncate16 d)).isSome) ≤
      wotsValidNodeCount * 2^128 := by
    rw [← hlen]
    exact Nat.le_trans hsub htc
  have hmul : domain.countP (fun d => (wotsDigits (truncate16 d)).isSome) * 64 ≤
      (wotsValidNodeCount * 64) * 2^128 := by
    calc
      domain.countP (fun d => (wotsDigits (truncate16 d)).isSome) * 64
          ≤ (wotsValidNodeCount * 2^128) * 64 := Nat.mul_le_mul_right 64 hdom
      _ = (wotsValidNodeCount * 64) * 2^128 := by ac_rfl
  have h256 : (2^128 : Nat) * 2^128 = 2^256 := by decide
  have hstrict : (wotsValidNodeCount * 64) * 2^128 < 2^128 * 2^128 :=
    Nat.mul_lt_mul_of_pos_right wotsValidNodeCount_ratio (by decide)
  rw [← h256]
  exact Nat.lt_of_le_of_lt hmul hstrict

end Shrincs.Security.RogueMbs
