import Proofs.CostPrimitives

namespace Shrincs.Cost

variable [HashSemantics]
open Stateless
attribute [local irreducible] evalHash

def twSteps (msg : Node) := ((twDigits msg).map WotsC.remaining).sum

omit [HashSemantics] in
private theorem digit_sums (ds : List Nat) (bound : ∀ d ∈ ds, d < 16) :
    (ds.map WotsC.remaining).sum + ds.sum = 15*ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have := bound d (by simp)
    have := ih (fun j hj => bound j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, WotsC.remaining] at *
    omega

omit [HashSemantics] in
private theorem nibble_lt (x n d : Nat) (mem : d ∈ digits x 4 n) : d < 16 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  exact Nat.mod_lt _ (by decide)

set_option maxRecDepth 4096 in
omit [HashSemantics] in
theorem twSteps_bounds (msg : Node) : 45 ≤ twSteps msg ∧ twSteps msg ≤ 510 := by
  let ds := digits (fromBytes msg.val) 4 32
  let k := 480 - ds.sum
  have total := digit_sums ds (nibble_lt _ 32)
  have checks := digit_sums (digits k 4 3) (nibble_lt _ 3)
  have dl : ds.length = 32 := digits_length ..
  have ck : (digits k 4 3).sum = (k/256)%16 + (k/16)%16 + k%16 := by
    change (k >>> 8 % 16 + (k >>> 4 % 16 + (k >>> 0 % 16 + 0))) = _
    simp [Nat.shiftRight_eq_div_pow, Nat.add_assoc]
  rw [dl] at total
  rw [digits_length] at checks
  have finiteBound : ∀ t : Fin 481,
      (t.val/256)%16 + (t.val/16)%16 + t.val%16 ≤ t.val ∧
      t.val ≤ (t.val/256)%16 + (t.val/16)%16 + t.val%16 + 465 := by decide
  have arithmetic := finiteBound ⟨k, by dsimp [k]; omega⟩
  change _ ≤ k ∧ k ≤ _ at arithmetic
  rw [← ck] at arithmetic
  change ((ds ++ digits k 4 3).map WotsC.remaining).sum ≥ 45 ∧
    ((ds ++ digits k 4 3).map WotsC.remaining).sum ≤ 510
  simp only [List.map_append, List.sum_append]
  dsimp only [k] at *
  omega

omit [HashSemantics] in
theorem climb_run (branch : Nat → Nat → Node → Node → StateM Nat Node) (f : Merkle.Branch) (unit : Nat)
    (cost : ∀ h i l r n, branch h i l r n = (f h i l r,n+unit)) (h i v path n) :
    climb branch h i v path n = (Merkle.climb f h i v path,n+path.length*unit) := by
  induction path generalizing h i v n with
  | nil => simp [climb, Merkle.climb]; rfl
  | cons x xs ih =>
    simp only [climb, Merkle.climb, bind]
    split <;> simp only [StateT.bind, bind, cost, ih, List.length_cons, Nat.succ_mul] <;> congr 1 <;> omega

private theorem branch_cost (mode seed p role) (l r : Node) (n : Nat) :
    tweak mode seed p role (l.val ++ r.val) n =
      (th seed p role (l.val ++ r.val), n+(1+mode.extra)) := by
  rw [tweak_run]; simp only [List.length_append, l.property, r.property]; rfl

private theorem leaf_cost (mode seed p role) (v : Node) (n : Nat) :
    tweak mode seed p role v.val n = (th seed p role v.val, n+(1+mode.extra)) := by
  rw [tweak_run, v.property]; rfl

theorem xmss_run (mode seed s msg sig n) (size : sig.length = 44) :
    xmss mode seed s msg sig n = (xmssRecover seed s msg sig,
      n + twSteps msg * (1+mode.extra) + (10+mode.extra) + 9*(1+mode.extra)) := by
  let step := fun (c j : Nat) (v : Node) => tweak mode seed s.position
    (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32) v.val
  have ch : ∀ c j v n, step c j v n = (chainStep seed s c j v,n+(1+mode.extra)) :=
    fun _ _ _ _ => leaf_cost ..
  have len : (sig.take 35).length = (twDigits msg).length := by simp [size]
  have tips := endpoints_run step _ _ ch (twDigits msg) (sig.take 35) 0 n len
  have tl := endpoints_length (chainStep seed s) _ _ 0 len
  dsimp only [step] at tips
  have branch := climb_run _ (xmssBranch seed s.position) (1+mode.extra)
    (fun h i l r n => branch_cost mode seed s.position (.xmss h.toUInt32 i.toUInt32) l r n)
  simp only [xmss, bind, StateT.bind, tips, tweak_run, nodes_length, tl, twDigits_length,
    branch, List.length_drop, size]
  rfl

theorem forest_run (mode seed site is sig n) (size : sig.length = is.length*14) :
    forest mode seed site is sig n = (forsRoots seed site is sig,n+is.length*14*(1+mode.extra)) ∧
    (forsRoots seed site is sig).length = is.length := by
  induction is generalizing sig n with
  | nil => simp [forest, forsRoots]; rfl
  | cons i is ih =>
    cases sig with
    | nil => simp at size
    | cons secret rest =>
      have hr : rest.length = is.length*14+13 := by simp at size; omega
      have ha : (rest.take Params.forsHeight).length = 13 := by simp [hr, Params.forsHeight]
      have ht : (rest.drop Params.forsHeight).length = is.length*14 := by simp [hr, Params.forsHeight]
      have branch := climb_run _ (forsBranch seed site) (1+mode.extra)
        (fun h j l r n => branch_cost mode seed site.position
          (.forsTree site.keypair.toUInt32 h.toUInt32 j.toUInt32) l r n)
      have tailRun := fun n => (ih _ n ht).1
      simp only [forest, bind, StateT.bind, leaf_cost, branch, ha, tailRun, pure, StateT.pure, forsRoots,
        List.length_cons, (ih _ 0 ht).2, Nat.succ_mul]
      constructor
      · apply Prod.ext
        · rfl
        · simp only; omega
      · trivial

/-- Sum over the five actual layer messages, including the recovered intermediate roots. -/
def layerSteps (seed msg : Node) (sig : List Node) : List Site → Nat
  | [] => 0
  | s :: ss => twSteps msg + layerSteps seed (xmssRecover seed s msg (sig.take 44)) (sig.drop 44) ss

attribute [local irreducible] xmssRecover

theorem layers_run (mode seed msg sig sites n) (size : sig.length = sites.length*44) :
    layers mode seed msg sig sites n = (recoverLayers seed msg sig sites,
      n + layerSteps seed msg sig sites*(1+mode.extra) + sites.length*((10+mode.extra)+9*(1+mode.extra))) ∧
    45*sites.length ≤ layerSteps seed msg sig sites ∧ layerSteps seed msg sig sites ≤ 510*sites.length := by
  induction sites generalizing msg sig n with
  | nil => simp [layers, recoverLayers, layerSteps]; rfl
  | cons s ss ih =>
    have take : (sig.take 44).length = 44 := by simp [size, Nat.succ_mul]
    have drop : (sig.drop 44).length = ss.length*44 := by simp [size, Nat.succ_mul]
    have tailRun := fun msg n => (ih msg _ n drop).1
    have bounds := (ih (xmssRecover seed s msg (sig.take 44)) _ 0 drop).2
    have := twSteps_bounds msg
    simp only [layers, bind, StateT.bind, xmss_run _ _ _ _ _ _ take, tailRun, recoverLayers, layerSteps,
      List.length_cons, Nat.succ_mul ss.length, Nat.add_mul, Nat.mul_succ 510, Nat.mul_succ 45]
    exact ⟨congrArg (Prod.mk _) (by omega), by omega, by omega⟩

def slWork (mode : SeedMode) (framed steps : Nat) :=
  slMsg framed + 140*(1+mode.extra) + (3+mode.extra) + steps*(1+mode.extra) +
    5*((10+mode.extra)+9*(1+mode.extra))

attribute [local irreducible] layers recoverLayers layerSteps

def signatureSteps (pk : StatefulPublicKey) (s : Stateless.Signature) (framed : Bytes) :=
  let sel := select pk s.r framed
  let msg := forsRecover pk.seed sel.bottom sel.indices s.fors.val
  layerSteps pk.seed msg s.ht.val sel.sites

theorem stateless_run (mode pk s framed n) :
    let steps := signatureSteps pk s framed
    225 ≤ steps ∧ steps ≤ 2550 ∧
      stateless mode pk s framed n = (Stateless.verify pk framed s, n+slWork mode framed.length steps) := by
  let pre := s.r.val ++ pk.seed.val
  let inner := evalHash (pre ++ pk.slRoot.val ++ framed)
  let digest := evalHash (pre ++ inner.val ++ [0,0,0,0])
  let sel := selectDigest digest
  let roots := forsRoots pk.seed sel.bottom sel.indices s.fors.val
  let fpk := forsRecover pk.seed sel.bottom sel.indices s.fors.val
  have li : sel.indices.length = 10 := by simp [sel, selectDigest]
  have ls : sel.sites.length = 5 := by simp [Selection.sites, Params.layers]
  have fr := fun n => forest_run mode pk.seed sel.bottom sel.indices s.fors.val n (by rw [li,s.fors.property])
  have lay := fun n => layers_run mode pk.seed fpk s.ht.val sel.sites n (by rw [ls,s.ht.property])
  refine ⟨?_, ?_, ?_⟩
  · exact (ls ▸ (lay 0).2.1 : 45*5 ≤ _)
  · exact (ls ▸ (lay 0).2.2 : _ ≤ 510*5)
  · have a : (pre ++ pk.slRoot.val ++ framed).length = 48+framed.length := by simp [pre, s.r.property, pk.seed.property, pk.slRoot.property]; omega
    have b : (pre ++ inner.val ++ [0,0,0,0]).length = 68 := by simp [pre, s.r.property, pk.seed.property, inner.property]
    have lroots : roots.length = 10 := (fr 0).2.trans li
    change stateless mode pk s framed n = ((recoverLayers pk.seed fpk s.ht.val sel.sites).val == pk.slRoot.val, _)
    unfold stateless
    simp only [bind, StateT.bind, metered, Nat.sub_zero]
    change (let (rs, c) := forest mode pk.seed sel.bottom sel.indices s.fors.val
               (n + blocks (pre ++ pk.slRoot.val ++ framed).length + blocks (pre ++ inner.val ++ [0,0,0,0]).length)
            let (msg, c) := tweak mode pk.seed sel.bottom.position (.forsRoots sel.bottom.keypair.toUInt32)
               (rs.flatMap Subtype.val) c
            let (root, c) := layers mode pk.seed msg s.ht.val sel.sites c
            (root.val == pk.slRoot.val,c)) = _
    rw [a, b, (fr _).1, li]
    simp only [tweak_run]
    change (let (root, count) := layers mode pk.seed fpk s.ht.val sel.sites
               (n + blocks (48+framed.length) + blocks 68 + 10*14*(1+mode.extra) +
       (blocks (22+(roots.flatMap Subtype.val).length)+mode.extra))
            (root.val == pk.slRoot.val, count)) = _
    rw [(lay _).1, nodes_length, lroots, ls]
    simp only [slWork, slMsg, Nat.add_assoc]
    rfl

end Shrincs.Cost
