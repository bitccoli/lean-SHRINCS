import Proofs.PriorHitStatelessPublish

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Stateless

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

private theorem read_ask [HashSemantics] (r : Phase) (a : Bytes) :
    (Query.ask r a Query.done).read evalHash = evalHash a := Shared.read_query r a

private theorem read_tree_succ [HashSemantics] (leaf : Nat → Query Node)
    (parent : Nat → Nat → Node → Node → Query Node) (h i : Nat) :
    (Oracle.tree leaf parent (h + 1) i).read evalHash =
      (parent (h + 1) i ((Oracle.tree leaf parent h (2 * i)).read evalHash)
        ((Oracle.tree leaf parent h (2 * i + 1)).read evalHash)).read evalHash := by
  simp [Oracle.tree, Shared.read_bind]

private theorem merkle_climb_append (branch : Merkle.Branch) :
    ∀ (h i : Nat) (v : Node) (xs ys : List Node),
      Merkle.climb branch h i v (xs ++ ys) =
        Merkle.climb branch (h + xs.length) (i / 2 ^ xs.length) (Merkle.climb branch h i v xs) ys
  | h, i, v, [], ys => by simp [Merkle.climb]
  | h, i, v, x :: xs, ys => by
      simp only [List.cons_append, Merkle.climb, List.length_cons]
      rw [merkle_climb_append branch (h + 1) (i / 2) _ xs ys]
      have hadd : h + 1 + xs.length = h + (xs.length + 1) := by omega
      have hpow : (i / 2) / 2 ^ xs.length = i / 2 ^ (xs.length + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hadd, hpow]

/-! ### 1. Stateless FORS Merkle / forest / inspection helpers -/

private theorem fors_tree_eq_value [HashSemantics] (seed sk : Node) (s : Stateless.Site) :
    ∀ (h i : Nat),
      (Oracle.tree (forsLeafQ .signing seed sk s)
        (Oracle.forsParent (query .signing) seed s) h i).read evalHash =
      Merkle.value (fun j => forsLeafHash seed s j (forsSecret seed sk s j))
        (forsBranch seed s) h i
  | 0, i => by
      simp only [Oracle.tree, Merkle.value, forsLeafQ, Oracle.forsHash, Oracle.tweak,
        Shared.read_bind, Shared.read_map, Shared.read_query]
      rfl
  | h + 1, i => by
      simp only [Oracle.tree, Merkle.value, Shared.read_bind]
      rw [fors_tree_eq_value seed sk s h (2 * i), fors_tree_eq_value seed sk s h (2 * i + 1)]
      rfl

private theorem fors_path_getElem [HashSemantics] (seed sk : Node) (s : Stateless.Site) :
    ∀ (h n level i : Nat) (hh : h < n),
      (Merkle.path (fun j => forsLeafHash seed s j (forsSecret seed sk s j))
        (forsBranch seed s) level i n)[h]'(by
          have hlen : ∀ (n' l' i' : Nat),
              (Merkle.path (fun j => forsLeafHash seed s j (forsSecret seed sk s j))
                (forsBranch seed s) l' i' n').length = n' := by
            intro n'; induction n' with
            | zero => simp [Merkle.path]
            | succ _ ih => intro _ _; simp [Merkle.path, ih]
          rw [hlen]; exact hh) =
      (Oracle.tree (forsLeafQ .signing seed sk s)
        (Oracle.forsParent (query .signing) seed s) (level + h)
        (if (i / 2 ^ h) % 2 = 0 then i / 2 ^ h + 1 else i / 2 ^ h - 1)).read evalHash
  | _, 0, _, _, hh => by simp at hh
  | 0, _ + 1, level, i, _ => by
      simp only [Merkle.path, List.getElem_cons_zero, Nat.pow_zero, Nat.div_one, Nat.add_zero]
      rw [fors_tree_eq_value]
  | h' + 1, m + 1, level, i, hh => by
      simp only [Merkle.path, List.getElem_cons_succ]
      have h1 := fors_path_getElem seed sk s h' m (level + 1) (i / 2) (by omega)
      have hadd : level + (h' + 1) = (level + 1) + h' := by omega
      have hpow : i / 2 ^ (h' + 1) = (i / 2) / 2 ^ h' := by
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      simpa only [hadd, hpow] using h1

private theorem inputs_forsHash [HashSemantics] (role : Phase) (seed : Node) (s : Stateless.Site)
    (h i : Nat) (pl : Bytes) :
    inputs evalHash (Oracle.forsHash (query role) seed s h i pl) =
      [paddedSeed seed ++ statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32) ++ pl] := rfl

private theorem inputs_forsParent [HashSemantics] (role : Phase) (seed : Node) (s : Stateless.Site)
    (h i : Nat) (l0 r0 : Node) :
    inputs evalHash (Oracle.forsParent (query role) seed s h i l0 r0) =
      [paddedSeed seed ++ statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32) ++ (l0.val ++ r0.val)] := rfl

private theorem fors_climb_step_mem [HashSemantics] (seed : Node) (s : Stateless.Site) :
    ∀ (auth : List Node) (h i : Nat) (v : Node) (d : Nat) (hd : d < auth.length),
      let curVal := Merkle.climb (forsBranch seed s) h i v (auth.take d)
      let j := i / 2 ^ (d + 1)
      (if (i / 2 ^ d) % 2 = 0 then
        paddedSeed seed ++ statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 (h + d + 1).toUInt32 j.toUInt32) ++ (curVal.val ++ (auth[d]'hd).val)
      else
        paddedSeed seed ++ statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 (h + d + 1).toUInt32 j.toUInt32) ++ ((auth[d]'hd).val ++ curVal.val)) ∈
      inputs evalHash (Oracle.climb (Oracle.forsParent (query .verification) seed s) h i v auth)
  | [], _, _, _, d, hd => by simp at hd
  | sib :: rest, h, i, v, 0, _ => by
      dsimp only
      simp only [List.take_zero, Merkle.climb, Nat.pow_zero, Nat.div_one, Nat.add_zero, List.getElem_cons_zero]
      simp only [Oracle.climb]
      by_cases hev : i % 2 = 0
      · simp only [hev, ↓reduceIte, inputs_bind]
        exact List.mem_append_left _ (by rw [inputs_forsParent, List.mem_singleton])
      · simp only [hev, ↓reduceIte, inputs_bind]
        exact List.mem_append_left _ (by rw [inputs_forsParent, List.mem_singleton])
  | sib :: rest, h, i, v, d' + 1, hd => by
      dsimp only
      have hpow1 : i / 2 ^ (d' + 1) = (i / 2) / 2 ^ d' := by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      have hpow2 : i / 2 ^ (d' + 1 + 1) = (i / 2) / 2 ^ (d' + 1) := by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      have hadd : h + (d' + 1) + 1 = (h + 1) + d' + 1 := by omega
      simp only [Oracle.climb]
      by_cases hev : i % 2 = 0
      · simp only [hev, ↓reduceIte, inputs_bind]
        apply List.mem_append_right
        have hcl : Merkle.climb (forsBranch seed s) h i v ((sib :: rest).take (d' + 1)) =
            Merkle.climb (forsBranch seed s) (h + 1) (i / 2)
              ((Oracle.forsParent (query .verification) seed s (h + 1) (i / 2) v sib).read evalHash) (rest.take d') := by
          simp only [List.take_succ_cons, Merkle.climb, hev, ↓reduceIte]; rfl
        have hih := fors_climb_step_mem seed s rest (h + 1) (i / 2)
          ((Oracle.forsParent (query .verification) seed s (h + 1) (i / 2) v sib).read evalHash) d' (Nat.lt_of_succ_lt_succ hd)
        simpa only [hcl, hpow1, hpow2, hadd, List.getElem_cons_succ] using hih
      · simp only [hev, ↓reduceIte, inputs_bind]
        apply List.mem_append_right
        have hcl : Merkle.climb (forsBranch seed s) h i v ((sib :: rest).take (d' + 1)) =
            Merkle.climb (forsBranch seed s) (h + 1) (i / 2)
              ((Oracle.forsParent (query .verification) seed s (h + 1) (i / 2) sib v).read evalHash) (rest.take d') := by
          simp only [List.take_succ_cons, Merkle.climb, hev, ↓reduceIte]; rfl
        have hih := fors_climb_step_mem seed s rest (h + 1) (i / 2)
          ((Oracle.forsParent (query .verification) seed s (h + 1) (i / 2) sib v).read evalHash) d' (Nat.lt_of_succ_lt_succ hd)
        simpa only [hcl, hpow1, hpow2, hadd, List.getElem_cons_succ] using hih

private theorem fors_climb_inputs_char [HashSemantics] (seed : Node) (s : Stateless.Site) :
    ∀ (auth : List Node) (h i : Nat) (v : Node) (a : Bytes),
      a ∈ inputs evalHash (Oracle.climb (Oracle.forsParent (query .verification) seed s) h i v auth) →
      ∃ d, ∃ hd : d < auth.length,
        let curVal := Merkle.climb (forsBranch seed s) h i v (auth.take d)
        let j := i / 2 ^ (d + 1)
        a = if (i / 2 ^ d) % 2 = 0 then
          paddedSeed seed ++ statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 (h + d + 1).toUInt32 j.toUInt32) ++ (curVal.val ++ (auth[d]'hd).val)
        else
          paddedSeed seed ++ statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 (h + d + 1).toUInt32 j.toUInt32) ++ ((auth[d]'hd).val ++ curVal.val)
  | [], _, _, _, _, ha => by simp [Oracle.climb, inputs, Query.audit, pure] at ha
  | sib :: rest, h, i, v, a, ha => by
      simp only [Oracle.climb] at ha
      by_cases hev : i % 2 = 0
      · simp only [hev, ↓reduceIte, inputs_bind] at ha
        rcases List.mem_append.mp ha with hhead | htail
        · refine ⟨0, Nat.succ_pos _, ?_⟩
          simp only [List.take_zero, Merkle.climb, Nat.pow_zero, Nat.div_one, Nat.add_zero, hev, ↓reduceIte,
            List.getElem_cons_zero]
          rw [inputs_forsParent, List.mem_singleton] at hhead
          exact hhead
        · obtain ⟨d, hd, hrec⟩ := fors_climb_inputs_char seed s rest (h + 1) (i / 2)
            ((Oracle.forsParent (query .verification) seed s (h + 1) (i / 2) v sib).read evalHash) a htail
          refine ⟨d + 1, Nat.succ_lt_succ hd, ?_⟩
          have hpow1 : i / 2 ^ (d + 1) = (i / 2) / 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          have hpow2 : i / 2 ^ (d + 1 + 1) = (i / 2) / 2 ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          have hadd : h + (d + 1) + 1 = (h + 1) + d + 1 := by omega
          have hcl : Merkle.climb (forsBranch seed s) h i v ((sib :: rest).take (d + 1)) =
              Merkle.climb (forsBranch seed s) (h + 1) (i / 2)
                ((Oracle.forsParent (query .verification) seed s (h + 1) (i / 2) v sib).read evalHash) (rest.take d) := by
            simp only [List.take_succ_cons, Merkle.climb, hev, ↓reduceIte]; rfl
          simpa only [hcl, hpow1, hpow2, hadd, List.getElem_cons_succ] using hrec
      · simp only [hev, ↓reduceIte, inputs_bind] at ha
        rcases List.mem_append.mp ha with hhead | htail
        · refine ⟨0, Nat.succ_pos _, ?_⟩
          simp only [List.take_zero, Merkle.climb, Nat.pow_zero, Nat.div_one, Nat.add_zero, hev, ↓reduceIte,
            List.getElem_cons_zero]
          rw [inputs_forsParent, List.mem_singleton] at hhead
          exact hhead
        · obtain ⟨d, hd, hrec⟩ := fors_climb_inputs_char seed s rest (h + 1) (i / 2)
            ((Oracle.forsParent (query .verification) seed s (h + 1) (i / 2) sib v).read evalHash) a htail
          refine ⟨d + 1, Nat.succ_lt_succ hd, ?_⟩
          have hpow1 : i / 2 ^ (d + 1) = (i / 2) / 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          have hpow2 : i / 2 ^ (d + 1 + 1) = (i / 2) / 2 ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          have hadd : h + (d + 1) + 1 = (h + 1) + d + 1 := by omega
          have hcl : Merkle.climb (forsBranch seed s) h i v ((sib :: rest).take (d + 1)) =
              Merkle.climb (forsBranch seed s) (h + 1) (i / 2)
                ((Oracle.forsParent (query .verification) seed s (h + 1) (i / 2) sib v).read evalHash) (rest.take d) := by
            simp only [List.take_succ_cons, Merkle.climb, hev, ↓reduceIte]; rfl
          simpa only [hcl, hpow1, hpow2, hadd, List.getElem_cons_succ] using hrec

private theorem fors_forest_mem_of_opening [HashSemantics] (seed sk : Node) (bot : Stateless.Site) :
    ∀ (indices : List Nat) (sig : List Node) (idx : Nat),
      sig = indices.flatMap (Stateless.forsOpen seed sk bot) →
      idx ∈ indices →
      let op := Stateless.forsOpen seed sk bot idx
      let secret := forsSecret seed sk bot idx
      let leaf := forsLeafHash seed bot idx secret
      let auth := op.drop 1
      inputs evalHash (Oracle.forsHash (query .verification) seed bot 0 idx secret.val) ⊆
        inputs evalHash (Oracle.forest (query .verification) seed bot indices sig) ∧
      inputs evalHash (Oracle.climb (Oracle.forsParent (query .verification) seed bot) 0 idx leaf auth) ⊆
        inputs evalHash (Oracle.forest (query .verification) seed bot indices sig)
  | [], _, _, _, hidx => by cases hidx
  | i :: rest, sig, idx, hsig, hidx => by
      have hlenOpen : ∀ j, (Stateless.forsOpen seed sk bot j).length = 1 + Params.forsHeight := by
        intro j
        have hplen : ∀ (n l i' : Nat),
            (Merkle.path (fun m => forsLeafHash seed bot m (forsSecret seed sk bot m))
              (forsBranch seed bot) l i' n).length = n := by
          intro n; induction n with
          | zero => simp [Merkle.path]
          | succ _ ih => intro _ _; simp [Merkle.path, ih]
        simp [Stateless.forsOpen, hplen, Nat.add_comm]
      have htakeOpen : ∀ j,
          List.take Params.forsHeight ((Stateless.forsOpen seed sk bot j).drop 1) =
            (Stateless.forsOpen seed sk bot j).drop 1 := by
        intro j; apply List.take_of_length_le; simp [hlenOpen]
      have hdropCons : (i :: rest).flatMap (Stateless.forsOpen seed sk bot) =
          Stateless.forsOpen seed sk bot i ++ rest.flatMap (Stateless.forsOpen seed sk bot) := rfl
      rw [hsig, hdropCons]
      have hconsOpen : Stateless.forsOpen seed sk bot i =
          forsSecret seed sk bot i :: (Stateless.forsOpen seed sk bot i).drop 1 := rfl
      rw [hconsOpen, List.cons_append]
      rw [Oracle.forest.eq_def]
      have hlenDrop : ((Stateless.forsOpen seed sk bot i).drop 1).length = Params.forsHeight := by
        simp [hlenOpen]
      have htake : (((Stateless.forsOpen seed sk bot i).drop 1) ++
            rest.flatMap (Stateless.forsOpen seed sk bot)).take Params.forsHeight =
          (Stateless.forsOpen seed sk bot i).drop 1 := by
        exact List.take_left' hlenDrop
      have hdrop : (((Stateless.forsOpen seed sk bot i).drop 1) ++
            rest.flatMap (Stateless.forsOpen seed sk bot)).drop Params.forsHeight =
          rest.flatMap (Stateless.forsOpen seed sk bot) := by
        exact List.drop_left' hlenDrop
      simp only [htake, hdrop, inputs_bind]
      rcases List.mem_cons.mp hidx with rfl | hmemRest
      · constructor
        · intro a ha; exact List.mem_append_left _ ha
        · intro a ha; exact List.mem_append_right _ (List.mem_append_left _ ha)
      · obtain ⟨hih1, hih2⟩ := fors_forest_mem_of_opening seed sk bot rest
          (rest.flatMap (Stateless.forsOpen seed sk bot)) idx rfl hmemRest
        constructor
        · intro a ha
          exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (hih1 ha)))
        · intro a ha
          exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (hih2 ha)))

private theorem fors_forest_inputs_char [HashSemantics] (seed sk : Node) (bot : Stateless.Site) :
    ∀ (indices : List Nat) (sig : List Node) (a : Bytes),
      sig = indices.flatMap (Stateless.forsOpen seed sk bot) →
      a ∈ inputs evalHash (Oracle.forest (query .verification) seed bot indices sig) →
      ∃ idx ∈ indices,
        let secret := forsSecret seed sk bot idx
        let leaf := forsLeafHash seed bot idx secret
        let auth := (Stateless.forsOpen seed sk bot idx).drop 1
        a = paddedSeed seed ++ statelessAddressBytes bot.position (.forsTree bot.keypair.toUInt32 0 idx.toUInt32) ++ secret.val ∨
        a ∈ inputs evalHash (Oracle.climb (Oracle.forsParent (query .verification) seed bot) 0 idx leaf auth)
  | [], _, _, _, ha => by simp [Oracle.forest, inputs, Query.audit, pure] at ha
  | i :: rest, sig, a, hsig, ha => by
      have hlenOpen : ∀ j, (Stateless.forsOpen seed sk bot j).length = 1 + Params.forsHeight := by
        intro j
        have hplen : ∀ (n l i' : Nat),
            (Merkle.path (fun m => forsLeafHash seed bot m (forsSecret seed sk bot m))
              (forsBranch seed bot) l i' n).length = n := by
          intro n; induction n with
          | zero => simp [Merkle.path]
          | succ _ ih => intro _ _; simp [Merkle.path, ih]
        simp [Stateless.forsOpen, hplen, Nat.add_comm]
      have hdropCons : (i :: rest).flatMap (Stateless.forsOpen seed sk bot) =
          Stateless.forsOpen seed sk bot i ++ rest.flatMap (Stateless.forsOpen seed sk bot) := rfl
      rw [hsig, hdropCons] at ha
      have hconsOpen : Stateless.forsOpen seed sk bot i =
          forsSecret seed sk bot i :: (Stateless.forsOpen seed sk bot i).drop 1 := rfl
      rw [hconsOpen, List.cons_append, Oracle.forest.eq_def] at ha
      have hlenDrop : ((Stateless.forsOpen seed sk bot i).drop 1).length = Params.forsHeight := by
        simp [hlenOpen]
      have htake : (((Stateless.forsOpen seed sk bot i).drop 1) ++
            rest.flatMap (Stateless.forsOpen seed sk bot)).take Params.forsHeight =
          (Stateless.forsOpen seed sk bot i).drop 1 := List.take_left' hlenDrop
      have hdrop : (((Stateless.forsOpen seed sk bot i).drop 1) ++
            rest.flatMap (Stateless.forsOpen seed sk bot)).drop Params.forsHeight =
          rest.flatMap (Stateless.forsOpen seed sk bot) := List.drop_left' hlenDrop
      simp only [htake, hdrop, inputs_bind] at ha
      rcases List.mem_append.mp ha with hleaf | htail
      · refine ⟨i, List.mem_cons_self, Or.inl ?_⟩
        rw [inputs_forsHash, List.mem_singleton] at hleaf; exact hleaf
      · rcases List.mem_append.mp htail with hclimb | hrest
        · exact ⟨i, List.mem_cons_self, Or.inr hclimb⟩
        · rcases List.mem_append.mp hrest with hrec | hpure
          · obtain ⟨idx, hmem, hdisj⟩ := fors_forest_inputs_char seed sk bot rest _ a rfl hrec
            exact ⟨idx, List.mem_cons_of_mem _ hmem, hdisj⟩
          · simp [inputs, Query.audit, pure] at hpure

private theorem inspect_contains_fors_forest [HashSemantics]
    (pk : StatefulPublicKey) (z : Triple) (s : Stateless.Signature) (framed : Bytes)
    (parsed : decodeSignature z.signature = some (.stateless s))
    (frame : boundMessage z.context pk.sfRoot z.message = .ok framed) :
    let sel := Stateless.select pk s.r framed
    inputs evalHash (Oracle.forest (query .verification) pk.seed sel.bottom sel.indices s.fors.val) ⊆
      inputs evalHash (inspect pk z) := by
  dsimp only
  intro a ha
  have hsub := inspect_contains_stateless_tree pk z s framed parsed frame
  dsimp only at hsub
  apply hsub
  have hsel : (Stateless.selectDigest (evalHash
      (s.r.val ++ pk.seed.val ++
        (evalHash (ForestCoverage.inner pk s.r framed)).val ++ [0, 0, 0, 0]))) =
      Stateless.select pk s.r framed := rfl
  rw [hsel, slTree_query_eq_all]
  simp only [inputs_bind]
  apply List.mem_append_left
  unfold Oracle.recoverForest
  simp only [inputs_bind]
  exact List.mem_append_left _ ha

attribute [local irreducible] keyFromTape Shrincs.generateKey Oracle.tree Oracle.fxValue Oracle.slLeaf Oracle.slParent Oracle.forsParent forsLeafQ Oracle.forsHash Oracle.xmss Oracle.recoverForest Oracle.signLayers Oracle.forsOpen Oracle.slSign Oracle.sfSign Oracle.selection Oracle.hmac Oracle.tweak Oracle.chains Oracle.path Oracle.climb Oracle.forest WotsC.walk WotsC.endpoints Stateless.select Stateless.sign in
private theorem sl_fors_node_not_unreleased
    {l : Layout} (hdepth : l.depth = 8) {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    (hgood : goodPriorTape e ds)
    {firstRow : Entry} {pubA : Bytes}
    (hprivPub : ∃ row ∈ tr, ordinary row.phase = false ∧ row.input = pubA)
    (hedge : HonestEdge pk.seed firstRow.input (truncate16 firstRow.output) pubA)
    (z : Triple) (framed : Bytes) (rand : Option Node)
    (hframe : letI : HashSemantics := world last
      boundMessage z.context pk.sfRoot z.message = .ok framed)
    (hwire : letI : HashSemantics := world last
      z.signature = (Stateless.sign (keyFromTape l e) framed rand).bytes)
    (hnotInsp : letI : HashSemantics := world last
      pubA ∉ inputs evalHash (inspect pk z))
    (idx : Nat) (hidx : letI : HashSemantics := world last
      idx ∈ (Stateless.select pk (Stateless.sign (keyFromTape l e) framed rand).r framed).indices)
    {h j : Nat} (hh : h < Params.forsHeight)
    (hj : j = idx / 2 ^ h ∨ j = (if (idx / 2 ^ h) % 2 = 0 then idx / 2 ^ h + 1 else idx / 2 ^ h - 1))
    (hform : letI : HashSemantics := world last
      (h = 0 ∧ ∃ sk0 : Node, firstRow.input = paddedSeed pk.seed ++
        statelessAddressBytes (Stateless.select pk (Stateless.sign (keyFromTape l e) framed rand).r framed).bottom.position
          (.forsTree (Stateless.select pk (Stateless.sign (keyFromTape l e) framed rand).r framed).bottom.keypair.toUInt32 0 j.toUInt32) ++ sk0.val) ∨
      (0 < h ∧ ∃ l0 r0 : Node, firstRow.input = paddedSeed pk.seed ++
        statelessAddressBytes (Stateless.select pk (Stateless.sign (keyFromTape l e) framed rand).r framed).bottom.position
          (.forsTree (Stateless.select pk (Stateless.sign (keyFromTape l e) framed rand).r framed).bottom.keypair.toUInt32 h.toUInt32 j.toUInt32) ++ (l0.val ++ r0.val)))
    (hout : letI : HashSemantics := world last
      truncate16 firstRow.output =
        (Oracle.tree (forsLeafQ .signing pk.seed (keyFromTape l e).skSeed
            (Stateless.select pk (Stateless.sign (keyFromTape l e) framed rand).r framed).bottom)
          (Oracle.forsParent (query .signing) pk.seed
            (Stateless.select pk (Stateless.sign (keyFromTape l e) framed rand).r framed).bottom) h j).read evalHash) :
    False := by
  have hpk0 := sampled_game_public_key run
  letI : HashSemantics := world last
  let k := keyFromTape l e
  have hskSeedEq : k.skSeed = (@keyFromTape concreteHashSemantics l e).skSeed := by
    dsimp only [k]; unfold keyFromTape Shrincs.generateKey; rfl
  have hpk : pk = k.publicKey := hpk0
  have hseedEq : k.publicKey.seed = seedNode (splitSeed e).2.2 := by
    have := joined_public_seed (splitSeed e) l
    rw [join_split_seed] at this; exact this
  have hgoodK : goodSeedConst k.publicKey.seed := hseedEq ▸ hgood.1
  have ⟨pubRow, hpubRowMem, hpubRowPriv, hpubRowIn⟩ := hprivPub
  have hspecPub : PrivateRowSpec k (Query.audit evalHash (keyProgram l e)).snd evalHash pubA :=
    hpubRowIn ▸ game_row_spec hdepth run (hpk ▸ hgoodK) pubRow hpubRowMem hpubRowPriv
  let s := Stateless.sign k framed rand
  let sel := Stateless.select pk s.r framed
  let bot := sel.bottom
  have hbotKp : bot.keypair < 512 := by
    simp [bot, sel, Stateless.select, Selection.bottom, Stateless.selectDigest]
    exact Nat.mod_lt _ (by decide)
  have hbot32 : bot.keypair < 2 ^ 32 := Nat.lt_trans hbotKp (by decide)
  have hidxSmall : idx < 81920 := by
    unfold Stateless.select at hidx
    exact selectDigest_fors_index_small _ idx hidx
  have hjLt32 : j < 2 ^ 32 := by
    have hqLt : idx / 2 ^ h < 81920 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hidxSmall
    rcases hj with rfl | rfl
    · exact Nat.lt_trans hqLt (by decide)
    · split <;> omega
  have hparsed : decodeSignature z.signature = some (.stateless s) := by
    rw [hwire]; exact decode_encode (.stateless s) trivial
  have hedgeK : HonestEdge k.publicKey.seed firstRow.input (truncate16 firstRow.output) pubA := by
    simpa only [← hpk] using hedge
  have hparOf : ∃ (kp height i : Nat) (r' : Node), 0 < height ∧
      StatelessRole.forsTree bot.keypair.toUInt32 h.toUInt32 j.toUInt32 =
        .forsTree kp.toUInt32 (height - 1).toUInt32 (2 * i).toUInt32 ∧
      pubA = paddedSeed k.publicKey.seed ++
        statelessAddressBytes bot.position (.forsTree kp.toUInt32 height.toUInt32 i.toUInt32) ++
        ((truncate16 firstRow.output).val ++ r'.val) := by
    rcases hform with ⟨rfl, sk0, hEq⟩ | ⟨_, l0, r0, hEq⟩
    · rw [hpk] at hEq; rw [hEq] at hedgeK
      rcases honestEdge_of_slAddr hgoodK hedgeK with
        ⟨_, _, hr, _⟩ | ⟨_, _, _, _, hr, _⟩ | ⟨_, _, _, hr, _⟩ |
        ⟨_, _, hr, _⟩ | ⟨_, _, _, _, hr, _⟩ | ⟨_, _, hr, _⟩ |
        ⟨kp, height, i, r', hpos, hr, hchild⟩ | ⟨_, _, _, hr, _⟩
      · cases hr
      · cases hr
      · cases hr
      · cases hr
      · cases hr
      · cases hr
      · rw [← hpk] at hr hchild
        rw [congrArg StatefulPublicKey.seed hpk] at hchild
        dsimp only [bot, sel, s, k] at *
        exact ⟨kp, height, i, r', hpos, hr, hchild⟩
      · cases hr
    · rw [hpk] at hEq; rw [hEq] at hedgeK
      rcases honestEdge_of_slAddr hgoodK hedgeK with
        ⟨_, _, hr, _⟩ | ⟨_, _, _, _, hr, _⟩ | ⟨_, _, _, hr, _⟩ |
        ⟨_, _, hr, _⟩ | ⟨_, _, _, _, hr, _⟩ | ⟨_, _, hr, _⟩ |
        ⟨kp, height, i, r', hpos, hr, hchild⟩ | ⟨kp', idx', roots, hr, _⟩
      · cases hr
      · cases hr
      · cases hr
      · cases hr
      · cases hr
      · cases hr
      · rw [← hpk] at hr hchild
        rw [congrArg StatefulPublicKey.seed hpk] at hchild
        dsimp only [bot, sel, s, k] at *
        exact ⟨kp, height, i, r', hpos, hr, hchild⟩
      · exfalso
        have h13 := congrArg UInt32.toNat (StatelessRole.forsTree.inj hr).2.1
        simp only [UInt32.toNat_ofNat', Params.forsHeight] at h13
        have hh13 : h < 13 := hh
        rw [Nat.mod_eq_of_lt (by omega : h < 2 ^ 32), Nat.mod_eq_of_lt (by decide : 13 < 2 ^ 32)] at h13
        omega
  obtain ⟨kp, height, i, r', hpos, hrole, hchild⟩ := hparOf
  have hstep := hspecPub.fors_parent_step hbot32 (Nat.le_of_lt hh) hjLt32 hj hpos hrole hchild
  obtain ⟨_, hjEq, hjParity, hchildCanon, hr'Eq⟩ := hstep
  have hpkSeed : k.publicKey.seed = pk.seed := congrArg StatefulPublicKey.seed hpk.symm
  rw [hpkSeed] at hchildCanon hr'Eq
  let secret := forsSecret pk.seed k.skSeed bot idx
  let leaf := forsLeafHash pk.seed bot idx secret
  let auth := (Stateless.forsOpen pk.seed k.skSeed bot idx).drop 1
  have hopenLen : (Stateless.forsOpen pk.seed k.skSeed bot idx).length = 1 + Params.forsHeight := by
    have hplen : ∀ (n l i' : Nat),
        (Merkle.path (fun m => forsLeafHash pk.seed bot m (forsSecret pk.seed k.skSeed bot m))
          (forsBranch pk.seed bot) l i' n).length = n := by
      intro n; induction n with | zero => simp [Merkle.path] | succ _ ih => intro _ _; simp [Merkle.path, ih]
    simp [Stateless.forsOpen, hplen, Nat.add_comm]
  have hauthLen : auth.length = Params.forsHeight := by simp [auth, hopenLen]
  have hcurVal : Merkle.climb (forsBranch pk.seed bot) 0 idx leaf (auth.take h) =
      (Oracle.tree (forsLeafQ .signing pk.seed k.skSeed bot)
        (Oracle.forsParent (query .signing) pk.seed bot) h (idx / 2 ^ h)).read evalHash := by
    have hleafEq : leaf = Merkle.value (fun j => forsLeafHash pk.seed bot j (forsSecret pk.seed k.skSeed bot j))
        (forsBranch pk.seed bot) 0 idx := rfl
    have htakeAuth : auth.take h = Merkle.path (fun j => forsLeafHash pk.seed bot j (forsSecret pk.seed k.skSeed bot j))
        (forsBranch pk.seed bot) 0 idx h := by
      dsimp only [auth, Stateless.forsOpen]
      simp only [List.drop_succ_cons, List.drop_zero]
      have : ∀ d n l i, d ≤ n →
          (Merkle.path (fun m => forsLeafHash pk.seed bot m (forsSecret pk.seed k.skSeed bot m))
            (forsBranch pk.seed bot) l i n).take d =
          Merkle.path (fun m => forsLeafHash pk.seed bot m (forsSecret pk.seed k.skSeed bot m))
            (forsBranch pk.seed bot) l i d := by
        intro d; induction d with
        | zero => intro _ _ _ _; simp [Merkle.path]
        | succ d' ih =>
            intro n l i hd; cases n with
            | zero => omega
            | succ n' => simp only [Merkle.path, List.take_succ_cons]; exact congrArg (_ :: ·) (ih n' (l + 1) (i / 2) (by omega))
      exact this h Params.forsHeight 0 idx (Nat.le_of_lt hh)
    rw [fors_tree_eq_value, hleafEq, htakeAuth, Merkle.climb_path]
    simp only [Nat.zero_add]
  have hauthH : auth[h]'(by rw [hauthLen]; exact hh) =
      (Oracle.tree (forsLeafQ .signing pk.seed k.skSeed bot)
        (Oracle.forsParent (query .signing) pk.seed bot) h
        (if (idx / 2 ^ h) % 2 = 0 then idx / 2 ^ h + 1 else idx / 2 ^ h - 1)).read evalHash := by
    have hcons : Stateless.forsOpen pk.seed k.skSeed bot idx =
        forsSecret pk.seed k.skSeed bot idx ::
          Merkle.path (fun j => forsLeafHash pk.seed bot j (forsSecret pk.seed k.skSeed bot j))
            (forsBranch pk.seed bot) 0 idx Params.forsHeight := rfl
    have hauthEq : auth = Merkle.path (fun j => forsLeafHash pk.seed bot j (forsSecret pk.seed k.skSeed bot j))
        (forsBranch pk.seed bot) 0 idx Params.forsHeight := by
      dsimp only [auth]; rw [hcons]; rfl
    have := fors_path_getElem pk.seed k.skSeed bot h Params.forsHeight 0 idx hh
    simpa only [Nat.zero_add, ← hauthEq] using this
  have hclimbMem := fors_climb_step_mem pk.seed bot auth 0 idx leaf h (by rw [hauthLen]; exact hh)
  simp only [Nat.zero_add] at hclimbMem
  have hpow : idx / 2 ^ (h + 1) = (idx / 2 ^ h) / 2 := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  have hmemForest : pubA ∈ inputs evalHash (Oracle.forest (query .verification) pk.seed bot sel.indices s.fors.val) := by
    have hsub := (fors_forest_mem_of_opening pk.seed k.skSeed bot sel.indices s.fors.val idx
      (by dsimp only [bot, sel, s]; rw [hpk]; unfold Stateless.sign; rfl)
      (by simpa only [sel, s, k] using hidx)).2
    apply hsub
    by_cases hev : (idx / 2 ^ h) % 2 = 0
    · simp only [hev, ↓reduceIte] at hclimbMem hauthH
      have hjQ : j = idx / 2 ^ h := hjParity.mpr hev
      have hsibEq : idx / 2 ^ h + 1 = 2 * ((idx / 2 ^ h) / 2) + 1 := by
        generalize idx / 2 ^ h = q at hev ⊢; omega
      rw [hcurVal, ← hjQ, ← hout, hauthH, hsibEq, ← hr'Eq, hpow] at hclimbMem
      rw [← hchildCanon] at hclimbMem
      exact hclimbMem
    · simp only [hev, ↓reduceIte] at hclimbMem hauthH
      have hne : j ≠ idx / 2 ^ h := fun h0 => hev (hjParity.mp h0)
      have hjSib : j = idx / 2 ^ h - 1 := by
        rcases hj with h0 | h0
        · exact absurd h0 hne
        · simpa only [hev, Bool.false_eq_true, ↓reduceIte] using h0
      have hqEq : idx / 2 ^ h = 2 * ((idx / 2 ^ h) / 2) + 1 := by
        generalize idx / 2 ^ h = q at hev ⊢; omega
      rw [hcurVal, hqEq, ← hr'Eq, hauthH, ← hjSib, ← hout, hpow] at hclimbMem
      rw [← hchildCanon] at hclimbMem
      exact hclimbMem
  exact hnotInsp (inspect_contains_fors_forest pk z s framed hparsed hframe hmemForest)

attribute [local irreducible] keyFromTape Shrincs.generateKey Oracle.tree Oracle.fxValue Oracle.slLeaf Oracle.slParent Oracle.forsParent forsLeafQ Oracle.forsHash Oracle.xmss Oracle.recoverForest Oracle.signLayers Oracle.forsOpen Oracle.slSign Oracle.sfSign Oracle.selection Oracle.hmac Oracle.tweak Oracle.chains Oracle.path Oracle.climb Oracle.forest WotsC.walk WotsC.endpoints Stateless.select Stateless.sign in
theorem sl_sigNodes_and_inspect_not_published
    {l : Layout} (hdepth : l.depth = 8) {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    (hgood : goodPriorTape e ds)
    {firstRow : Entry} (hfirstMem : firstRow ∈ tr)
    (hfirstNc : ¬ IsControlOrRootInput pk.seed firstRow.input)
    {pubA : Bytes}
    (hprivPub : ∃ row ∈ tr, ordinary row.phase = false ∧ row.input = pubA)
    (hedge : HonestEdge pk.seed firstRow.input (truncate16 firstRow.output) pubA)
    {z : Triple} {framed : Bytes} {rand : Option Node}
    (hframe : letI : HashSemantics := world last
      boundMessage z.context (keyFromTape l e).publicKey.sfRoot z.message = .ok framed)
    (hwire : letI : HashSemantics := world last
      z.signature = (Stateless.sign (keyFromTape l e) framed rand).bytes)
    (hsegSub : letI : HashSemantics := world last
      ∀ a ∈ inputs evalHash (Oracle.slSign (query .signing) (keyFromTape l e) framed rand),
        ∃ row ∈ tr, row.input = a)
    (hnotInsp : letI : HashSemantics := world last; pubA ∉ inputs evalHash (inspect pk z)) :
    letI : HashSemantics := world last
    truncate16 firstRow.output ∉ sigNodes z.signature ∧
    firstRow.input ∉ inputs evalHash (inspect pk z) := by
  have hpk0 := sampled_game_public_key run
  letI : HashSemantics := world last
  let k := keyFromTape l e
  have hskSeedEq : k.skSeed = (@keyFromTape concreteHashSemantics l e).skSeed := by
    dsimp only [k]; unfold keyFromTape Shrincs.generateKey; rfl
  have hpk : pk = k.publicKey := hpk0
  have hseedEq : k.publicKey.seed = seedNode (splitSeed e).2.2 := by
    have := joined_public_seed (splitSeed e) l
    rw [join_split_seed] at this; exact this
  have hgoodK : goodSeedConst k.publicKey.seed := hseedEq ▸ hgood.1
  have hfirstDs : firstRow.output ∈ ds := sample_outputs_mem_ds run firstRow hfirstMem
  have hfirstOut : evalHash firstRow.input = firstRow.output := by
    change (last.answers.lookup firstRow.input).getD _ = firstRow.output
    rw [(sample_lookup run).1 firstRow hfirstMem]; rfl
  have ⟨pubRow, hpubRowMem, hpubRowPriv, hpubRowIn⟩ := hprivPub
  have hspecPub : PrivateRowSpec k (Query.audit evalHash (keyProgram l e)).snd evalHash pubA :=
    hpubRowIn ▸ game_row_spec hdepth run (hpk ▸ hgoodK) pubRow hpubRowMem hpubRowPriv
  have hrootPub : RootOrSelSpec k evalHash pubA :=
    hpubRowIn ▸ game_rootOrSel_spec hdepth run (hpk ▸ hgoodK) pubRow hpubRowMem hpubRowPriv
  have hgrindSpec : GrindHmacSpec k evalHash pubA :=
    hpubRowIn ▸ game_grind_hmac255_spec run (hpk ▸ hgoodK) pubRow hpubRowMem hpubRowPriv
  have hframePk : boundMessage z.context pk.sfRoot z.message = .ok framed := by
    rw [hpk]; exact hframe
  let s := Stateless.sign k framed rand
  let sel := Stateless.select pk s.r framed
  have hparsed : decodeSignature z.signature = some (.stateless s) := by
    rw [hwire]; exact decode_encode (.stateless s) trivial
  have hsigNodes : sigNodes z.signature = s.r :: s.fors.val ++ s.ht.val := by
    simp [sigNodes, hparsed]
  -- Shared contradiction from knowing `pubA = r₀ ++ seed ++ tail` where `r₀ = s.r` comes from `HMAC_0`:
  have hsR_eq_hmac : s.r = (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 0)
      ((rand.getD k.publicKey.seed).val ++ framed)).read evalHash := by
    dsimp only [s]
    unfold Stateless.sign Stateless.randomizer Oracle.hmac
    simp only [Shared.read_bind, Shared.read_map, Shared.read_query, List.append_assoc]
  have hsR_mem_hmac : ∃ row ∈ tr, row.input =
        ((k.skPrf.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++ ((rand.getD k.publicKey.seed).val ++ framed) ∧
      ∃ row2 ∈ tr, row2.input =
        ((k.skPrf.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++
          (evalHash (((k.skPrf.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++ ((rand.getD k.publicKey.seed).val ++ framed))).val := by
    have hin : ((k.skPrf.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++ ((rand.getD k.publicKey.seed).val ++ framed) ∈
        inputs evalHash (Oracle.slSign (query .signing) k framed rand) := by
      unfold Oracle.slSign; simp only [inputs_bind]; apply List.mem_append_left
      unfold Oracle.hmac; simp only [inputs_bind]; apply List.mem_append_left
      simp [inputs, Query.audit, query]
    have hout : ((k.skPrf.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++
        (evalHash (((k.skPrf.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++ ((rand.getD k.publicKey.seed).val ++ framed))).val ∈
        inputs evalHash (Oracle.slSign (query .signing) k framed rand) := by
      unfold Oracle.slSign; simp only [inputs_bind]; apply List.mem_append_left
      unfold Oracle.hmac; rw [inputs_bind]; apply List.mem_append_right
      rw [inputs_map]; simp only [inputs, Query.audit, query, List.map_cons, List.map_nil, List.mem_singleton, read_ask]
    obtain ⟨r1, hr1, hr1Eq⟩ := hsegSub _ hin
    obtain ⟨r2, hr2, hr2Eq⟩ := hsegSub _ hout
    exact ⟨r1, hr1, hr1Eq, r2, hr2, hr2Eq⟩
  have hcontra_hmac255_vs_sR : ∀ (msg2 : Bytes),
      (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 255) msg2).read evalHash = s.r →
      False := by
    intro msg2 h255
    let inner0 := evalHash (((k.skPrf.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++
      ((rand.getD k.publicKey.seed).val ++ framed))
    let inner255 := evalHash (((k.skPrf.val ++ List.replicate 48 255).map (· ^^^ 0x36)) ++ msg2)
    have hsR_trunc : truncate16 (evalHash (((k.skPrf.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++ inner0.val)) = s.r := by
      rw [hsR_eq_hmac]; unfold Oracle.hmac
      simp only [Shared.read_bind, Shared.read_map, Shared.read_query]; rfl
    have h255_trunc : truncate16 (evalHash (((k.skPrf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner255.val)) = s.r := by
      rw [← h255]; unfold Oracle.hmac
      simp only [Shared.read_bind, Shared.read_map, Shared.read_query]; rfl
    obtain ⟨_, _, _, r2, hr2, hr2Eq⟩ := hsR_mem_hmac
    have hrowOut : truncate16 (evalHash (((k.skPrf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ inner255.val)) =
        truncate16 r2.output := by
      rw [h255_trunc, ← hsR_trunc]
      have hagree : evalHash r2.input = r2.output := by
        change (last.answers.lookup r2.input).getD _ = r2.output
        rw [(sample_lookup run).1 r2 hr2]; rfl
      rw [← hagree, hr2Eq]
    have heqIn := trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hr2
      (sample_outputs_mem_ds run r2 hr2) hrowOut
    rw [hr2Eq] at heqIn
    have h16 := congrArg (fun xs => xs[16]?) heqIn
    rw [hmac_outer_byte16 k.skPrf 255 inner255, hmac_outer_byte16 k.skPrf 0 inner0] at h16
    revert h16; decide
  constructor
  · -- Part 1: `truncate16 firstRow.output ∉ sigNodes z.signature`
    rw [hsigNodes]
    intro hmem
    rcases List.mem_cons.mp hmem with hsr | hrest
    · -- `truncate16 firstRow.output = s.r`
      have hrowOut : truncate16 ((world last).digest (((k.skPrf.val ++ List.replicate 48 0).map (· ^^^ 0x5c)) ++
          (evalHash (((k.skPrf.val ++ List.replicate 48 0).map (· ^^^ 0x36)) ++ ((rand.getD k.publicKey.seed).val ++ framed))).val)) =
          truncate16 firstRow.output := by
        rw [hsr, hsR_eq_hmac]; unfold Oracle.hmac
        simp only [Shared.read_bind, Shared.read_map, Shared.read_query]; rfl
      have hfirstIn := trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs hrowOut
      rw [← hfirstIn] at hedge
      rcases honestEdge_of_hmac0 hedge with ⟨slRoot', framed', hchild⟩ | ⟨inner', hchild⟩
      · have hchild' : pubA = s.r.val ++ k.publicKey.seed.val ++ (slRoot'.val ++ framed') := by
          rw [← hsr, ← hpk]; simpa only [List.append_assoc] using hchild
        by_cases hnc : IsControlOrRootInput k.publicKey.seed pubA
        · rcases hnc with ⟨_, _, _, eq⟩ | ⟨r0, inner0, hr0, hi32, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ | ⟨_, _, eq⟩
          · unfold grindInput at eq
            exact ne_paddedSeed_of_rSeed hgoodK.1 (by simpa only [List.append_assoc] using (hchild'.symm.trans eq))
          · have hcat := hchild'.symm.trans (by simpa only [List.append_assoc] using eq : pubA = r0 ++ k.publicKey.seed.val ++ (inner0 ++ [0, 0, 0, 0]))
            have hrEq : s.r = ⟨r0, hr0⟩ := Subtype.ext (by
              have ht := congrArg (List.take 16) hcat
              simpa only [List.append_assoc, List.take_left' s.r.property, List.take_left' hr0] using ht)
            have hroot := hrootPub.1 s.r ⟨inner0, hi32⟩ (by rw [hrEq]; exact eq)
            obtain ⟨rand2, framed2, _, hhmac0, hdisj⟩ := hroot
            obtain ⟨r1, hr1, hr1Eq, r2, hr2, hr2Eq⟩ := hsR_mem_hmac
            have hmsgEq := hmac_eq_imp_msg_eq hgood.2.1 hgood.2.2 run k.skPrf 0
              ((rand.getD k.publicKey.seed).val ++ framed)
              ((rand2.getD k.publicKey.seed).val ++ framed2)
              ⟨r1, hr1, hr1Eq⟩ ⟨r2, hr2, hr2Eq⟩ (hhmac0.trans hsR_eq_hmac)
            have hfrEq : framed2 = framed := by
              have hd := congrArg (List.drop 16) hmsgEq
              simp only [List.drop_left' (rand2.getD k.publicKey.seed).property,
                List.drop_left' (rand.getD k.publicKey.seed).property] at hd
              exact hd
            rcases hdisj with haEq | hinnerEq
            · have hpubEq : pubA = ForestCoverage.inner pk s.r framed := by
                rw [haEq, hfrEq, ← hpk]; rfl
              exact hnotInsp (by
                unfold inspect
                simp only [hparsed, hframePk, inputs_bind]
                apply List.mem_append_left
                rw [hpubEq]; simp [inputs, Query.audit, query])
            · have hr0Eq : r0 = s.r.val := (congrArg Subtype.val hrEq).symm
              have hinner0Eq : inner0 = (evalHash (s.r.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++ framed2)).val :=
                congrArg Subtype.val hinnerEq
              have hpubEq : pubA = s.r.val ++ pk.seed.val ++ (evalHash (ForestCoverage.inner pk s.r framed)).val ++ [0, 0, 0, 0] := by
                rw [eq, hr0Eq, hinner0Eq, hfrEq, ← hpk]
                unfold ForestCoverage.inner; simp only [List.append_assoc]
              exact hnotInsp (by
                unfold inspect
                simp only [hparsed, hframePk, inputs_bind]
                apply List.mem_append_right; apply List.mem_append_left
                rw [hpubEq]; simp [inputs, Query.audit, query, read_ask, ForestCoverage.inner, List.append_assoc])
          all_goals exact ne_paddedSeed_of_rSeed hgoodK.1 (by simpa only [List.append_assoc] using (hchild'.symm.trans eq))
        · rcases (hspecPub hnc).2.2.1 s.r (slRoot'.val ++ framed') hchild' with
            ⟨p, bound, outer, _, _, hhmac255, houter⟩ |
            ⟨_, p, bound, outer, _, _, _, hhmac255, houter⟩ |
            ⟨rand2, framed2, outer, _, htail, hhmac0, houter⟩
          · exact hcontra_hmac255_vs_sR _ (houter ▸ hhmac255)
          · exact hcontra_hmac255_vs_sR _ (houter ▸ hhmac255)
          · obtain ⟨r1, hr1, hr1Eq, r2, hr2, hr2Eq⟩ := hsR_mem_hmac
            have hmsgEq := hmac_eq_imp_msg_eq hgood.2.1 hgood.2.2 run k.skPrf 0
              ((rand.getD k.publicKey.seed).val ++ framed)
              ((rand2.getD k.publicKey.seed).val ++ framed2)
              ⟨r1, hr1, hr1Eq⟩ ⟨r2, hr2, hr2Eq⟩ ((hhmac0.trans houter).trans hsR_eq_hmac)
            have hfrEq : framed2 = framed := by
              have hd := congrArg (List.drop 16) hmsgEq
              simp only [List.drop_left' (rand2.getD k.publicKey.seed).property,
                List.drop_left' (rand.getD k.publicKey.seed).property] at hd
              exact hd
            have hpubEq : pubA = ForestCoverage.inner pk s.r framed := by
              rw [hchild', htail, hfrEq, ← hpk]
              unfold ForestCoverage.inner; simp only [List.append_assoc]
            exact hnotInsp (by
              unfold inspect
              simp only [hparsed, hframePk, inputs_bind]
              apply List.mem_append_left
              rw [hpubEq]; simp [inputs, Query.audit, query])
      · have hroot := hrootPub.1 s.r inner' (by rw [← hsr, ← hpk]; simpa only [List.append_assoc] using hchild)
        obtain ⟨rand2, framed2, _, hhmac0, hdisj⟩ := hroot
        obtain ⟨r1, hr1, hr1Eq, r2, hr2, hr2Eq⟩ := hsR_mem_hmac
        have hmsgEq := hmac_eq_imp_msg_eq hgood.2.1 hgood.2.2 run k.skPrf 0
          ((rand.getD k.publicKey.seed).val ++ framed)
          ((rand2.getD k.publicKey.seed).val ++ framed2)
          ⟨r1, hr1, hr1Eq⟩ ⟨r2, hr2, hr2Eq⟩ (hhmac0.trans hsR_eq_hmac)
        have hfrEq : framed2 = framed := by
          have hd := congrArg (List.drop 16) hmsgEq
          simp only [List.drop_left' (rand2.getD k.publicKey.seed).property,
            List.drop_left' (rand.getD k.publicKey.seed).property] at hd
          exact hd
        rcases hdisj with haEq | hinnerEq
        · have hpubEq : pubA = ForestCoverage.inner pk s.r framed := by
            rw [haEq, hfrEq, ← hpk]; rfl
          exact hnotInsp (by
            unfold inspect
            simp only [hparsed, hframePk, inputs_bind]
            apply List.mem_append_left
            rw [hpubEq]; simp [inputs, Query.audit, query])
        · have hpubEq : pubA = s.r.val ++ pk.seed.val ++ (evalHash (ForestCoverage.inner pk s.r framed)).val ++ [0, 0, 0, 0] := by
            rw [hchild, hsr, congrArg Subtype.val hinnerEq, hfrEq, ← hpk]
            unfold ForestCoverage.inner; simp only [List.append_assoc]
          exact hnotInsp (by
            unfold inspect
            simp only [hparsed, hframePk, inputs_bind]
            apply List.mem_append_right; apply List.mem_append_left
            rw [hpubEq]; simp [inputs, Query.audit, query, read_ask, ForestCoverage.inner, List.append_assoc])
    · rcases List.mem_append.mp hrest with hfors | hht
      · -- `truncate16 firstRow.output ∈ s.fors.val`
        have hsFors : s.fors.val = sel.indices.flatMap (Stateless.forsOpen pk.seed k.skSeed sel.bottom) := by
          dsimp only [s, sel]; rw [hpk]; unfold Stateless.sign; rfl
        rw [hsFors] at hfors
        obtain ⟨idx, hidx, hvOpen⟩ := List.mem_flatMap.mp hfors
        change truncate16 firstRow.output ∈ Stateless.forsOpen pk.seed k.skSeed sel.bottom idx at hvOpen
        have hconsOpen : Stateless.forsOpen pk.seed k.skSeed sel.bottom idx =
            forsSecret pk.seed k.skSeed sel.bottom idx ::
              Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                (forsBranch pk.seed sel.bottom) 0 idx Params.forsHeight := rfl
        rw [hconsOpen] at hvOpen
        rcases List.mem_cons.mp hvOpen with hsec | hpath
        · have hsecEq : truncate16 ((world last).digest (paddedSeed pk.seed ++
              statelessAddressBytes sel.bottom.position (.forsPrf sel.bottom.keypair.toUInt32 idx.toUInt32) ++
              k.skSeed.val)) = truncate16 firstRow.output := by
            rw [hsec]; unfold forsSecret th
            simp only [List.append_assoc]; rfl
          have hfirstIn := trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs hsecEq
          have hedgeK : HonestEdge k.publicKey.seed firstRow.input (truncate16 firstRow.output) pubA := by
            simpa only [← hpk] using hedge
          rw [hpk] at hfirstIn
          rw [← hfirstIn] at hedgeK
          rcases honestEdge_of_slAddr hgoodK hedgeK with
            ⟨_, _, hr, _⟩ | ⟨_, _, _, _, hr, _⟩ | ⟨_, _, _, hr, _⟩ |
            ⟨_, _, hr, _⟩ | ⟨_, _, _, _, hr, _⟩ |
            ⟨kp', idx', hr, hchild⟩ | ⟨_, _, _, _, _, hr, _⟩ | ⟨_, _, _, hr, _⟩
          · cases hr
          · cases hr
          · cases hr
          · cases hr
          · cases hr
          · have hmemLeaf : pubA ∈ inputs evalHash (Oracle.forsHash (query .verification) pk.seed sel.bottom 0 idx
                (forsSecret pk.seed k.skSeed sel.bottom idx).val) := by
              have hidxEq := (StatelessRole.forsPrf.inj hr).2
              have hkpEq := (StatelessRole.forsPrf.inj hr).1
              have hsecNode : forsSecret pk.seed k.skSeed sel.bottom idx = truncate16 firstRow.output := hsec.symm
              rw [inputs_forsHash, List.mem_singleton, hchild, ← hpk, ← hkpEq, ← hidxEq, hsecNode]
              rfl
            have hsub := (fors_forest_mem_of_opening pk.seed k.skSeed sel.bottom sel.indices s.fors.val idx
              hsFors hidx).1
            exact hnotInsp (inspect_contains_fors_forest pk z s framed hparsed hframePk (hsub hmemLeaf))
          · cases hr
          · cases hr
        · have hplen : (Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
              (forsBranch pk.seed sel.bottom) 0 idx Params.forsHeight).length = Params.forsHeight := by
            have : ∀ n l i', (Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                (forsBranch pk.seed sel.bottom) l i' n).length = n := by
              intro n; induction n with | zero => simp [Merkle.path] | succ _ ih => intro _ _; simp [Merkle.path, ih]
            exact this ..
          obtain ⟨h, hhLen, hvH⟩ := List.mem_iff_getElem.mp hpath
          have hh : h < Params.forsHeight := by rw [← hplen]; exact hhLen
          have hget := fors_path_getElem pk.seed k.skSeed sel.bottom h Params.forsHeight 0 idx hh
          simp only [Nat.zero_add] at hget
          rw [hvH] at hget
          let sib := if (idx / 2 ^ h) % 2 = 0 then idx / 2 ^ h + 1 else idx / 2 ^ h - 1
          have htreeOut : truncate16 firstRow.output =
              (Oracle.tree (forsLeafQ .signing pk.seed k.skSeed sel.bottom)
                (Oracle.forsParent (query .signing) pk.seed sel.bottom) h sib).read evalHash := by
            dsimp only [sib]; exact hget
          have hform : (h = 0 ∧ ∃ sk0 : Node, firstRow.input = paddedSeed pk.seed ++
                statelessAddressBytes sel.bottom.position (.forsTree sel.bottom.keypair.toUInt32 0 sib.toUInt32) ++ sk0.val) ∨
              (0 < h ∧ ∃ l0 r0 : Node, firstRow.input = paddedSeed pk.seed ++
                statelessAddressBytes sel.bottom.position (.forsTree sel.bottom.keypair.toUInt32 h.toUInt32 sib.toUInt32) ++ (l0.val ++ r0.val)) := by
            cases h with
            | zero =>
                refine Or.inl ⟨rfl, (Oracle.tweak (query .signing) pk.seed sel.bottom.position
                    (.forsPrf sel.bottom.keypair.toUInt32 sib.toUInt32) k.skSeed.val).read evalHash, ?_⟩
                have hleafOut : truncate16 ((world last).digest (paddedSeed pk.seed ++
                    statelessAddressBytes sel.bottom.position (.forsTree sel.bottom.keypair.toUInt32 0 sib.toUInt32) ++
                    ((Oracle.tweak (query .signing) pk.seed sel.bottom.position
                      (.forsPrf sel.bottom.keypair.toUInt32 sib.toUInt32) k.skSeed.val).read evalHash).val)) =
                    truncate16 firstRow.output := by
                  rw [htreeOut]
                  unfold Oracle.tree forsLeafQ Oracle.forsHash Oracle.tweak
                  simp only [Shared.read_bind, Shared.read_map, Shared.read_query, List.append_assoc]; rfl
                exact (trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs hleafOut).symm
            | succ h' =>
                let l0 := (Oracle.tree (forsLeafQ .signing pk.seed k.skSeed sel.bottom)
                  (Oracle.forsParent (query .signing) pk.seed sel.bottom) h' (2 * sib)).read evalHash
                let r0 := (Oracle.tree (forsLeafQ .signing pk.seed k.skSeed sel.bottom)
                  (Oracle.forsParent (query .signing) pk.seed sel.bottom) h' (2 * sib + 1)).read evalHash
                refine Or.inr ⟨Nat.succ_pos _, l0, r0, ?_⟩
                have hparOut : truncate16 ((world last).digest (paddedSeed pk.seed ++
                    statelessAddressBytes sel.bottom.position (.forsTree sel.bottom.keypair.toUInt32 (h' + 1).toUInt32 sib.toUInt32) ++
                    (l0.val ++ r0.val))) = truncate16 firstRow.output := by
                  rw [htreeOut, read_tree_succ]
                  change _ = (Oracle.forsParent (query .signing) pk.seed sel.bottom (h' + 1) sib l0 r0).read evalHash
                  unfold Oracle.forsParent Oracle.forsHash Oracle.tweak
                  simp only [Shared.read_map, Shared.read_query, List.append_assoc]
                  rfl
                exact (trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs hparOut).symm
          exact sl_fors_node_not_unreleased hdepth run hgood hprivPub hedge z framed rand hframePk hwire hnotInsp
            idx (by simpa only [sel, s, k] using hidx) hh (Or.inr rfl)
            (by simpa only [sel, s, k] using hform) (by simpa only [sel, s, k] using htreeOut)
      · -- `truncate16 firstRow.output ∈ s.ht.val`
        have hsites : ∀ st ∈ sel.sites, st.keypair < 512 := fun st hst => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hst; exact layerSite_keypair_lt _ _ i
        have hsHt : s.ht.val = Stateless.signLayers pk.seed k.skSeed
            (forsRecover pk.seed sel.bottom sel.indices s.fors.val) sel.sites := by
          dsimp only [s, sel]; rw [hpk]; unfold Stateless.sign; rfl
        rw [hsHt] at hht
        obtain ⟨layer, hlayer, hvXmss⟩ := mem_signLayers_char pk.seed k.skSeed sel.sites
          (forsRecover pk.seed sel.bottom sel.indices s.fors.val) (truncate16 firstRow.output) hsites hht
        let site := sel.sites[layer]'hlayer
        let layerMsg := honestLayerMsg pk.seed k.skSeed sel.sites
          (forsRecover pk.seed sel.bottom sel.indices s.fors.val) layer
        have hsiteKp : site.keypair < 512 := hsites site (List.getElem_mem hlayer)
        have hinspectXmss := (inspect_contains_layer_xmss_exact k z framed rand hframe hwire layer
          (by simpa [sel, Selection.sites, Params.layers] using hlayer)).2
        have hnotXmss : pubA ∉ inputs evalHash (Oracle.xmss (query .verification) pk.seed site layerMsg
            (xmssSign pk.seed k.skSeed site layerMsg)) := fun hm => by
          apply hnotInsp
          rw [hpk]; apply hinspectXmss
          simpa only [hpk, site, layerMsg, sel, s] using hm
        have hxEq : xmssSign pk.seed k.skSeed site layerMsg =
            twValues pk.seed k.skSeed site 0 (twDigits layerMsg) ++
              Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position) 0 site.keypair Params.xmssHeight := rfl
        dsimp only [site, layerMsg] at hvXmss
        rw [hxEq] at hvXmss
        rcases List.mem_append.mp hvXmss with htw | hxp
        · obtain ⟨ch, hch, hvCh⟩ := List.mem_iff_getElem.mp htw
          have hch35 : ch < 35 := by simpa [twValues_length, twDigits_length] using hch
          have hdigLe : ∀ d ∈ twDigits layerMsg, d ≤ 15 := fun d hd => by
            unfold twDigits at hd
            rcases List.mem_append.mp hd with h1 | h2 <;>
              (simp only [Stateless.digits, List.mem_map] at *; rcases ‹_› with ⟨_, _, rfl⟩; omega)
          let d := (twDigits layerMsg)[ch]'(by rw [twDigits_length]; exact hch35)
          have hdLe15 : d ≤ 15 := hdigLe d (List.getElem_mem _)
          have htwVal := sl_twValues_getElem pk.seed k.skSeed site (twDigits layerMsg) 0 ch (by rw [twDigits_length]; exact hch35)
          simp only [Nat.zero_add, Shared.read_bind] at htwVal
          rw [hvCh] at htwVal
          have houtWots : truncate16 firstRow.output =
              (Oracle.slSecret (query .signing) pk.seed k.skSeed site ch >>= fun v =>
                WotsC.walk (Oracle.slStep (query .signing) pk.seed site ch) 0 v d).read evalHash := by
            dsimp only [d]; rw [Shared.read_bind]; exact htwVal
          have hform : (d = 0 ∧ firstRow.input = paddedSeed pk.seed ++
                statelessAddressBytes site.position (.wotsPrf site.keypair.toUInt32 ch.toUInt32) ++ k.skSeed.val) ∨
              (0 < d ∧ ∃ prev : Node, firstRow.input = paddedSeed pk.seed ++
                statelessAddressBytes site.position (.chain site.keypair.toUInt32 ch.toUInt32 (d - 1).toUInt32) ++ prev.val) := by
            cases hd0 : d with
            | zero =>
                refine Or.inl ⟨rfl, ?_⟩
                have hsecOut : truncate16 ((world last).digest (paddedSeed pk.seed ++
                    statelessAddressBytes site.position (.wotsPrf site.keypair.toUInt32 ch.toUInt32) ++ k.skSeed.val)) =
                    truncate16 firstRow.output := by
                  rw [houtWots, hd0]
                  unfold Oracle.slSecret Oracle.tweak WotsC.walk
                  simp only [Shared.read_bind, Shared.read_map, Shared.read_query, List.append_assoc]; rfl
                exact (trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs hsecOut).symm
            | succ d' =>
                let prev := (Oracle.slSecret (query .signing) pk.seed k.skSeed site ch >>= fun v =>
                  WotsC.walk (Oracle.slStep (query .signing) pk.seed site ch) 0 v d').read evalHash
                refine Or.inr ⟨Nat.succ_pos _, prev, ?_⟩
                have hstepOut : truncate16 ((world last).digest (paddedSeed pk.seed ++
                    statelessAddressBytes site.position (.chain site.keypair.toUInt32 ch.toUInt32 ((d' + 1) - 1).toUInt32) ++ prev.val)) =
                    truncate16 firstRow.output := by
                  rw [houtWots, hd0]
                  have hs1 : (Oracle.slSecret (query .signing) pk.seed k.skSeed site ch >>= fun v =>
                      WotsC.walk (Oracle.slStep (query .signing) pk.seed site ch) 0 v (d' + 1)).read evalHash =
                      truncate16 ((world last).digest (paddedSeed pk.seed ++
                        statelessAddressBytes site.position (.chain site.keypair.toUInt32 ch.toUInt32 d'.toUInt32) ++ prev.val)) := by
                    have hc := sl_walk_compose_read .signing .signing pk.seed site ch d' 1 0
                      ((Oracle.slSecret (query .signing) pk.seed k.skSeed site ch).read evalHash)
                    have hprevEq : prev = (WotsC.walk (Oracle.slStep (query .signing) pk.seed site ch) 0
                        ((Oracle.slSecret (query .signing) pk.seed k.skSeed site ch).read evalHash) d').read evalHash := by
                      dsimp only [prev]; rw [Shared.read_bind]
                    simp only [Nat.zero_add, Shared.read_bind] at hc ⊢
                    rw [← hprevEq] at hc
                    rw [← hc]
                    have hwk1 : (WotsC.walk (Oracle.slStep (query .signing) pk.seed site ch) d' prev 1).read evalHash =
                        truncate16 (evalHash (paddedSeed pk.seed ++
                          statelessAddressBytes site.position (.chain site.keypair.toUInt32 ch.toUInt32 d'.toUInt32) ++ prev.val)) := by
                      unfold WotsC.walk; dsimp only; unfold WotsC.walk Oracle.slStep Oracle.tweak
                      simp only [Shared.read_bind, Shared.read_map, Shared.read_query, Shared.read_pure, List.append_assoc]
                    rw [hwk1]; rfl
                  simpa only [Nat.add_sub_cancel] using hs1.symm
                exact (trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs hstepOut).symm
          exact hnotXmss (sl_wots_chain_not_unreleased hdepth run hgood hprivPub hedge hsiteKp hch35 (Nat.le_refl d) hdLe15
            (by rw [← hskSeedEq]; exact hform) houtWots)
        · have hplen : (Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position)
              0 site.keypair Params.xmssHeight).length = Params.xmssHeight := by
            have : ∀ n l i', (Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position) l i' n).length = n := by
              intro n; induction n with | zero => simp [Merkle.path] | succ _ ih => intro _ _; simp [Merkle.path, ih]
            exact this ..
          obtain ⟨h, hhLen, hvH⟩ := List.mem_iff_getElem.mp hxp
          have hh : h < Params.xmssHeight := by rw [← hplen]; exact hhLen
          have hget := sl_path_getElem pk.seed k.skSeed site.position h Params.xmssHeight 0 site.keypair hh
          simp only [Nat.zero_add] at hget
          rw [hvH] at hget
          let sib := if (site.keypair / 2 ^ h) % 2 = 0 then site.keypair / 2 ^ h + 1 else site.keypair / 2 ^ h - 1
          have htreeOut : truncate16 firstRow.output =
              (Oracle.tree (Oracle.slLeaf (query .signing) pk.seed k.skSeed site.position)
                (Oracle.slParent (query .signing) pk.seed site.position) h sib).read evalHash := by
            dsimp only [sib]; exact hget
          have hform : (h = 0 ∧ ∃ tips : List Node, firstRow.input = paddedSeed pk.seed ++
                statelessAddressBytes site.position (.wotsPk sib.toUInt32) ++ tips.flatMap Subtype.val) ∨
              (0 < h ∧ ∃ l0 r0 : Node, firstRow.input = paddedSeed pk.seed ++
                statelessAddressBytes site.position (.xmss h.toUInt32 sib.toUInt32) ++ (l0.val ++ r0.val)) := by
            cases h with
            | zero =>
                let tips := ((List.range 35).mapM fun c =>
                  return ← WotsC.walk (Oracle.slStep (query .signing) pk.seed ⟨site.position, sib⟩ c) 0
                    (← Oracle.slSecret (query .signing) pk.seed k.skSeed ⟨site.position, sib⟩ c) 15).read evalHash
                refine Or.inl ⟨rfl, tips, ?_⟩
                have hleafOut : truncate16 ((world last).digest (paddedSeed pk.seed ++
                    statelessAddressBytes site.position (.wotsPk sib.toUInt32) ++ tips.flatMap Subtype.val)) =
                    truncate16 firstRow.output := by
                  rw [htreeOut]
                  unfold Oracle.tree Oracle.slLeaf Oracle.tweak
                  simp only [Shared.read_bind, Shared.read_map, Shared.read_query, tips, List.append_assoc]; rfl
                exact (trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs hleafOut).symm
            | succ h' =>
                let l0 := (Oracle.tree (Oracle.slLeaf (query .signing) pk.seed k.skSeed site.position)
                  (Oracle.slParent (query .signing) pk.seed site.position) h' (2 * sib)).read evalHash
                let r0 := (Oracle.tree (Oracle.slLeaf (query .signing) pk.seed k.skSeed site.position)
                  (Oracle.slParent (query .signing) pk.seed site.position) h' (2 * sib + 1)).read evalHash
                refine Or.inr ⟨Nat.succ_pos _, l0, r0, ?_⟩
                have hparOut : truncate16 ((world last).digest (paddedSeed pk.seed ++
                    statelessAddressBytes site.position (.xmss (h' + 1).toUInt32 sib.toUInt32) ++ (l0.val ++ r0.val))) =
                    truncate16 firstRow.output := by
                  rw [htreeOut, read_tree_succ]
                  change _ = (Oracle.slParent (query .signing) pk.seed site.position (h' + 1) sib l0 r0).read evalHash
                  unfold Oracle.slParent Oracle.tweak
                  simp only [Shared.read_map, Shared.read_query, List.append_assoc]; rfl
                exact (trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs hparOut).symm
          have hxor1 : ∀ m : Nat, m ^^^ 1 = if m % 2 = 0 then m + 1 else m - 1 := by
            intro m
            apply Nat.eq_of_testBit_eq
            intro i
            rw [Nat.testBit_xor]
            cases i with
            | zero =>
                simp only [Nat.testBit_zero]
                by_cases hm : m % 2 = 0
                · simp [hm, Nat.add_mod]
                · have hm1 : m % 2 = 1 := by omega
                  have hsub : (m - 1) % 2 = 0 := by omega
                  simp [hm1, hsub]
            | succ k' =>
                have h1 : Nat.testBit 1 (k' + 1) = false := by
                  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide))]
                  decide
                rw [h1, Bool.xor_false]
                by_cases hm : m % 2 = 0
                · simp only [hm, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
                  rw [show (m + 1) / 2 ^ (k' + 1) = m / 2 ^ (k' + 1) by
                    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
                    rw [show (m + 1) / 2 = m / 2 by omega]]
                · simp only [hm, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
                  rw [show (m - 1) / 2 ^ (k' + 1) = m / 2 ^ (k' + 1) by
                    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
                    rw [show (m - 1) / 2 = m / 2 by omega]]
          have hformXor : (h = 0 ∧ ∃ tips : List Node, firstRow.input = paddedSeed pk.seed ++
                statelessAddressBytes site.position (.wotsPk (site.keypair / 2 ^ h ^^^ 1).toUInt32) ++ tips.flatMap Subtype.val) ∨
              (0 < h ∧ ∃ l0 r0 : Node, firstRow.input = paddedSeed pk.seed ++
                statelessAddressBytes site.position (.xmss h.toUInt32 (site.keypair / 2 ^ h ^^^ 1).toUInt32) ++ (l0.val ++ r0.val)) := by
            simpa only [hxor1] using hform
          exact hnotXmss (sl_xmss_node_not_unreleased hdepth run hgood hprivPub hedge hsiteKp hh (Or.inr rfl)
            hformXor (by simpa only [hxor1] using htreeOut))
  · -- Part 2: `firstRow.input ∉ inputs evalHash (inspect pk z)`
    intro hmemInsp
    unfold inspect at hmemInsp
    simp only [hparsed, hframePk, inputs_bind] at hmemInsp
    rcases List.mem_append.mp hmemInsp with hinner | htail1
    · -- `firstRow.input = ForestCoverage.inner pk s.r framed`
      simp only [inputs, Query.audit, query, List.map_cons, List.map_nil, List.mem_singleton] at hinner
      have hedge' : HonestEdge pk.seed (s.r.val ++ pk.seed.val ++ (pk.slRoot.val ++ framed)) (truncate16 firstRow.output) pubA := by
        have hEq : firstRow.input = s.r.val ++ pk.seed.val ++ (pk.slRoot.val ++ framed) := by
          simpa only [ForestCoverage.inner, List.append_assoc] using hinner
        exact hEq ▸ hedge
      obtain ⟨pos, msg, j, _, ⟨inner, htail⟩, hnode, hpubGrind⟩ :=
        honestEdge_of_rSeed (hpk ▸ hgoodK) hedge'
      have hpubGrindK : pubA = grindInput k.publicKey.seed pos msg j := by rw [← hpk]; exact hpubGrind
      obtain ⟨r', inner', f', hmsgEq, hr'Hmac⟩ := hgrindSpec pos msg j hpubGrindK
      have hmsgOut : truncate16 ((world last).digest (r'.val ++ k.publicKey.seed.val ++ inner'.val ++ pos.bytes)) =
          truncate16 firstRow.output := by
        rw [hnode, hmsgEq]; rfl
      have hr'In := trunc_world_eq_imp_input_eq hgood.2.1 hgood.2.2 run hfirstMem hfirstDs hmsgOut
      have hcat : r'.val ++ k.publicKey.seed.val ++ (inner'.val ++ pos.bytes) =
          s.r.val ++ pk.seed.val ++ (pk.slRoot.val ++ framed) := by
        simpa only [List.append_assoc] using hr'In.trans (by simpa only [ForestCoverage.inner, List.append_assoc] using hinner)
      have hr'Eq : r' = s.r := Subtype.ext (by
        simp only [List.append_assoc] at hcat
        have ht := congrArg (List.take 16) hcat
        simpa only [List.take_left' r'.property, List.take_left' s.r.property] using ht)
      exact hcontra_hmac255_vs_sR (k.publicKey.seed.val ++ pos.bytes ++ f')
        (by simpa only [hr'Eq, List.append_assoc] using hr'Hmac.symm)
    · rcases List.mem_append.mp htail1 with hselOuter | htail2
      · simp only [inputs, Query.audit, query, List.map_cons, List.map_nil, List.mem_singleton] at hselOuter
        change firstRow.input = s.r.val ++ pk.seed.val ++
          ((query .verification (ForestCoverage.inner pk s.r framed)).read evalHash).val ++ [0, 0, 0, 0] at hselOuter
        rw [Shared.read_query] at hselOuter
        exact hfirstNc (Or.inr (Or.inl ⟨s.r.val, _, s.r.property, (evalHash (ForestCoverage.inner pk s.r framed)).property,
          by unfold ForestCoverage.inner at hselOuter ⊢; simpa only [List.append_assoc] using hselOuter⟩))
      · rcases List.mem_append.mp htail2 with htree | hdone
        · simp only [Shared.read_query] at htree
          have hselEq : Stateless.selectDigest (evalHash (s.r.val ++ pk.seed.val ++
              (evalHash (ForestCoverage.inner pk s.r framed)).val ++ [0, 0, 0, 0])) = sel := by
            dsimp only [sel]; unfold Stateless.select; rfl
          rw [hselEq, slTree_query_eq_all, inputs_bind] at htree
          rcases List.mem_append.mp htree with hrec | hlayers
          · unfold Oracle.recoverForest at hrec
            simp only [inputs_bind] at hrec
            rcases List.mem_append.mp hrec with hforest | hroots
            · have hsFors : s.fors.val = sel.indices.flatMap (Stateless.forsOpen pk.seed k.skSeed sel.bottom) := by
                dsimp only [s, sel]; rw [hpk]; unfold Stateless.sign; rfl
              obtain ⟨idx, hidx, hmemIdx⟩ := fors_forest_inputs_char pk.seed k.skSeed sel.bottom sel.indices s.fors.val
                firstRow.input hsFors hforest
              rcases hmemIdx with hleafIn | hclimbIn
              · have hout0 : truncate16 firstRow.output =
                    (Oracle.tree (forsLeafQ .signing pk.seed k.skSeed sel.bottom)
                      (Oracle.forsParent (query .signing) pk.seed sel.bottom) 0 idx).read evalHash := by
                  rw [← hfirstOut, hleafIn]
                  unfold Oracle.tree forsLeafQ Oracle.forsHash Oracle.tweak forsSecret th
                  simp only [Shared.read_bind, Shared.read_map, Shared.read_query, List.append_assoc]; rfl
                exact sl_fors_node_not_unreleased hdepth run hgood hprivPub hedge z framed rand hframePk hwire hnotInsp
                  idx (by simpa only [sel, s, k] using hidx) (h := 0) (j := idx) (by decide) (Or.inl (by simp))
                  (Or.inl ⟨rfl, forsSecret pk.seed k.skSeed sel.bottom idx, by simpa only [sel, s, k] using hleafIn⟩)
                  (by simpa only [sel, s, k] using hout0)
              · obtain ⟨d, hd, hEqD⟩ := fors_climb_inputs_char pk.seed sel.bottom _ 0 idx _ firstRow.input hclimbIn
                have hplen : (Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                    (forsBranch pk.seed sel.bottom) 0 idx Params.forsHeight).length = Params.forsHeight := by
                  have : ∀ n l i', (Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                      (forsBranch pk.seed sel.bottom) l i' n).length = n := by
                    intro n; induction n with | zero => simp [Merkle.path] | succ _ ih => intro _ _; simp [Merkle.path, ih]
                  exact this ..
                have hd13 : d < Params.forsHeight := by
                  simpa only [Stateless.forsOpen, List.drop_succ_cons, List.drop_zero, hplen] using hd
                have hparEqEx : ∃ l0 r0 : Node, firstRow.input = paddedSeed pk.seed ++ statelessAddressBytes sel.bottom.position
                    (.forsTree sel.bottom.keypair.toUInt32 (d + 1).toUInt32 (idx / 2 ^ (d + 1)).toUInt32) ++ (l0.val ++ r0.val) := by
                  by_cases hev : (idx / 2 ^ d) % 2 = 0 <;>
                    (simp only [hev, ↓reduceIte, Nat.zero_add] at hEqD; exact ⟨_, _, hEqD⟩)
                obtain ⟨lpar, rpar, hparEq⟩ := hparEqEx
                by_cases htop : d + 1 < Params.forsHeight
                · have houtPar : truncate16 firstRow.output =
                      (Oracle.tree (forsLeafQ .signing pk.seed k.skSeed sel.bottom)
                        (Oracle.forsParent (query .signing) pk.seed sel.bottom) (d + 1) (idx / 2 ^ (d + 1))).read evalHash := by
                    rw [← hfirstOut]
                    have htakePath : ∀ (d0 n l i : Nat), d0 ≤ n →
                        (Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                          (forsBranch pk.seed sel.bottom) l i n).take d0 =
                        Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                          (forsBranch pk.seed sel.bottom) l i d0 := by
                      intro d0; induction d0 with
                      | zero => intro _ _ _ _; simp [Merkle.path]
                      | succ d0' ih =>
                          intro n l i h0; cases n with
                          | zero => omega
                          | succ n' => simp only [Merkle.path, List.take_succ_cons]; exact congrArg (_ :: ·) (ih n' (l + 1) (i / 2) (by omega))
                    have hcons : Stateless.forsOpen pk.seed k.skSeed sel.bottom idx =
                        forsSecret pk.seed k.skSeed sel.bottom idx ::
                          Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                            (forsBranch pk.seed sel.bottom) 0 idx Params.forsHeight := rfl
                    have hdPath : d < (Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                        (forsBranch pk.seed sel.bottom) 0 idx Params.forsHeight).length := by rw [hplen]; exact hd13
                    have htakeS : (Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                          (forsBranch pk.seed sel.bottom) 0 idx Params.forsHeight).take (d + 1) =
                        (Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                          (forsBranch pk.seed sel.bottom) 0 idx Params.forsHeight).take d ++
                          [(Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                            (forsBranch pk.seed sel.bottom) 0 idx Params.forsHeight)[d]'hdPath] :=
                      List.take_succ_eq_append_getElem hdPath
                    have hclimbS := Merkle.climb_path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                      (forsBranch pk.seed sel.bottom) 0 idx (d + 1)
                    have hlenPre : ((Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                        (forsBranch pk.seed sel.bottom) 0 idx Params.forsHeight).take d).length = d := by
                      rw [List.length_take_of_le (by rw [hplen]; omega)]
                    rw [← htakePath (d + 1) Params.forsHeight 0 idx (by omega), htakeS, merkle_climb_append, hlenPre] at hclimbS
                    have hvalEq : (Oracle.tree (forsLeafQ .signing pk.seed k.skSeed sel.bottom)
                        (Oracle.forsParent (query .signing) pk.seed sel.bottom) (d + 1) (idx / 2 ^ (d + 1))).read evalHash =
                        Merkle.climb (forsBranch pk.seed sel.bottom) (0 + d) (idx / 2 ^ d)
                          (Merkle.climb (forsBranch pk.seed sel.bottom) 0 idx
                            (forsLeafHash pk.seed sel.bottom idx (forsSecret pk.seed k.skSeed sel.bottom idx))
                            ((Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                              (forsBranch pk.seed sel.bottom) 0 idx Params.forsHeight).take d))
                          [(Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                            (forsBranch pk.seed sel.bottom) 0 idx Params.forsHeight)[d]'hdPath] := by
                      have hleaf0 : forsLeafHash pk.seed sel.bottom idx (forsSecret pk.seed k.skSeed sel.bottom idx) =
                          Merkle.value (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                            (forsBranch pk.seed sel.bottom) 0 idx := rfl
                      rw [fors_tree_eq_value, hleaf0]
                      simpa only [Nat.zero_add] using hclimbS.symm
                    have hpow : (idx / 2 ^ d) / 2 = idx / 2 ^ (d + 1) := by
                      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
                    rw [hvalEq]
                    simp only [Merkle.climb, Nat.zero_add, forsBranch, th, hpow]
                    have hopenEq : List.drop 1 (Stateless.forsOpen pk.seed k.skSeed sel.bottom idx) =
                        Merkle.path (fun j => forsLeafHash pk.seed sel.bottom j (forsSecret pk.seed k.skSeed sel.bottom j))
                          (forsBranch pk.seed sel.bottom) 0 idx Params.forsHeight := rfl
                    simp only [hopenEq, Nat.zero_add] at hEqD
                    by_cases hev : (idx / 2 ^ d) % 2 = 0 <;>
                      (simp only [hev, ↓reduceIte] at hEqD ⊢; rw [hEqD])
                  exact sl_fors_node_not_unreleased hdepth run hgood hprivPub hedge z framed rand hframePk hwire hnotInsp
                    idx (by simpa only [sel, s, k] using hidx) htop (Or.inl rfl)
                    (Or.inr ⟨Nat.succ_pos _, lpar, rpar, by simpa only [sel, s, k] using hparEq⟩)
                    (by simpa only [sel, s, k] using houtPar)
                · have hd13Eq : d + 1 = Params.forsHeight := by simp only [Params.forsHeight] at hd13 htop ⊢; omega
                  have hedgeK : HonestEdge k.publicKey.seed firstRow.input (truncate16 firstRow.output) pubA := by
                    simpa only [← hpk] using hedge
                  rw [hparEq, hpk] at hedgeK
                  rcases honestEdge_of_slAddr hgoodK hedgeK with
                    ⟨_, _, hr, _⟩ | ⟨_, _, _, _, hr, _⟩ | ⟨_, _, _, hr, _⟩ |
                    ⟨_, _, hr, _⟩ | ⟨_, _, _, _, hr, _⟩ | ⟨_, _, hr, _⟩ |
                    ⟨kp', height, i', r', hpos, hr, hchild⟩ | ⟨kp', _, roots, hr, hchild⟩
                  · cases hr
                  · cases hr
                  · cases hr
                  · cases hr
                  · cases hr
                  · cases hr
                  · have hbotKp : sel.bottom.keypair < 2 ^ 32 := by
                      dsimp only [sel]; unfold Stateless.select Selection.bottom Stateless.selectDigest
                      exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
                    have hidxS : idx < 81920 := by
                      dsimp only [sel] at hidx; unfold Stateless.select at hidx
                      exact selectDigest_fors_index_small _ idx hidx
                    have hqLt : idx / 2 ^ (d + 1) < 2 ^ 32 :=
                      Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hidxS) (by decide)
                    have htop13 := (hspecPub.fors_parent_step hbotKp (Nat.le_of_eq hd13Eq) hqLt (Or.inl rfl) hpos hr hchild).1
                    omega
                  · have hbotKp : sel.bottom.keypair < 2 ^ 32 := by
                      simp [sel, Stateless.select, Selection.bottom, Stateless.selectDigest]
                      exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
                    have hkpEq : kp' = sel.bottom.keypair.toUInt32 := (StatelessRole.forsTree.inj hr).1.symm
                    have hpubEq : pubA = paddedSeed pk.seed ++ statelessAddressBytes sel.bottom.position
                        (.forsRoots sel.bottom.keypair.toUInt32) ++ roots.flatMap Subtype.val := by
                      rw [← hpk, hkpEq] at hchild; exact hchild
                    exact issued_stateless_forsRoots_not_unreleased run hgood hpubRowMem hpubRowPriv sel.bottom hbotKp
                      (roots.flatMap Subtype.val) (hpubRowIn.trans hpubEq) z framed rand hframePk hwire rfl
                      (by simpa only [hpubRowIn] using hnotInsp)
            · unfold Oracle.tweak at hroots
              rw [inputs_map] at hroots
              simp only [inputs, Query.audit, query, List.map_cons, List.map_nil, List.mem_singleton] at hroots
              exact hfirstNc (Or.inr (Or.inr (Or.inl ⟨sel.bottom.position, sel.bottom.keypair.toUInt32, _, hroots⟩)))
          · have hsites : ∀ st ∈ sel.sites, st.keypair < 512 := fun st hst => by
              obtain ⟨i, _, rfl⟩ := List.mem_map.mp hst; exact layerSite_keypair_lt _ _ i
            have hsHt : s.ht.val = Stateless.signLayers pk.seed k.skSeed
                (forsRecover pk.seed sel.bottom sel.indices s.fors.val) sel.sites := by
              dsimp only [s, sel]; rw [hpk]; unfold Stateless.sign; rfl
            have hrecRead : (Oracle.recoverForest (query .verification) pk.seed sel s.fors.val).read evalHash =
                forsRecover pk.seed sel.bottom sel.indices s.fors.val := by
              unfold Oracle.recoverForest forsRecover Oracle.tweak
              simp only [Shared.read_bind, Shared.read_map, Shared.read_query, read_fors_forest_verification]; rfl
            rw [hsHt, hrecRead] at hlayers
            obtain ⟨layer, hlayer, hmemXmss⟩ := honest_layers_inputs_char pk.seed k.skSeed sel.sites
              (forsRecover pk.seed sel.bottom sel.indices s.fors.val) firstRow.input hsites hlayers
            let site := sel.sites[layer]'hlayer
            let layerMsg := honestLayerMsg pk.seed k.skSeed sel.sites
              (forsRecover pk.seed sel.bottom sel.indices s.fors.val) layer
            have hsiteKp : site.keypair < 512 := hsites site (List.getElem_mem hlayer)
            have hinspectXmss := (inspect_contains_layer_xmss_exact k z framed rand hframe hwire layer
              (by simpa [sel, Selection.sites, Params.layers] using hlayer)).2
            have hnotXmss : pubA ∉ inputs evalHash (Oracle.xmss (query .verification) pk.seed site layerMsg
                (xmssSign pk.seed k.skSeed site layerMsg)) := fun hm => by
              apply hnotInsp; rw [hpk]; apply hinspectXmss; simpa only [hpk, site, layerMsg, sel, s] using hm
            unfold Oracle.xmss xmssSign at hmemXmss
            dsimp only [site, layerMsg] at hmemXmss
            have htwLen : (twValues pk.seed k.skSeed site 0 (twDigits layerMsg)).length = 35 := by
              rw [twValues_length, twDigits_length]
            rw [← htwLen, List.take_left, List.drop_left] at hmemXmss
            simp only [inputs_bind] at hmemXmss
            rcases List.mem_append.mp hmemXmss with hweps | hxmssTail
            · obtain ⟨ch, hch, k', hk', hEqIn⟩ := sl_endpoints_inputs_char .verification pk.seed site
                (twDigits layerMsg) (twValues pk.seed k.skSeed site 0 (twDigits layerMsg)) 0 firstRow.input
                (twValues_length ..).symm hweps
              have hch35 : ch < 35 := by simpa only [twDigits_length] using hch
              have hdigLe : ∀ d ∈ twDigits layerMsg, d ≤ 15 := fun d hd => by
                unfold twDigits at hd
                rcases List.mem_append.mp hd with h1 | h2 <;>
                  (simp only [Stateless.digits, List.mem_map] at *; rcases ‹_› with ⟨_, _, rfl⟩; omega)
              have hdLe : (twDigits layerMsg)[ch]'hch ≤ 15 := hdigLe _ (List.getElem_mem _)
              have hkRem : (twDigits layerMsg)[ch]'hch + k' + 1 ≤ 15 := by
                have hrem : (twDigits layerMsg)[ch]'hch + WotsC.remaining ((twDigits layerMsg)[ch]'hch) = 15 := by
                  unfold WotsC.remaining; omega
                omega
              have houtWalk : truncate16 firstRow.output =
                  (Oracle.slSecret (query .signing) pk.seed k.skSeed site ch >>= fun v =>
                    WotsC.walk (Oracle.slStep (query .signing) pk.seed site ch) 0 v ((twDigits layerMsg)[ch]'hch + k' + 1)).read evalHash := by
                rw [← hfirstOut, hEqIn]
                simp only [Nat.zero_add] at hEqIn
                have hcomp1 := sl_walk_compose_read .verification .verification pk.seed site ch k' 1
                  ((twDigits layerMsg)[ch]'hch) ((twValues pk.seed k.skSeed site 0 (twDigits layerMsg))[ch]'(by rw [twValues_length]; exact hch))
                have hwk1 : ∀ j0 v0, (WotsC.walk (Oracle.slStep (query .verification) pk.seed site ch) j0 v0 1).read evalHash =
                    truncate16 (evalHash (paddedSeed pk.seed ++
                      statelessAddressBytes site.position (.chain site.keypair.toUInt32 ch.toUInt32 j0.toUInt32) ++ v0.val)) := by
                  intro j0 v0; unfold WotsC.walk; dsimp only; unfold WotsC.walk Oracle.slStep Oracle.tweak
                  simp only [Shared.read_bind, Shared.read_map, Shared.read_query, Shared.read_pure, List.append_assoc]
                have hstep1 : truncate16 (evalHash (paddedSeed pk.seed ++
                    statelessAddressBytes site.position (.chain site.keypair.toUInt32 (0 + ch).toUInt32 ((twDigits layerMsg)[ch]'hch + k').toUInt32) ++
                    ((WotsC.walk (Oracle.slStep (query .verification) pk.seed site (0 + ch)) ((twDigits layerMsg)[ch]'hch)
                      ((twValues pk.seed k.skSeed site 0 (twDigits layerMsg))[ch]'(by rw [twValues_length]; exact hch)) k').read evalHash).val)) =
                    (WotsC.walk (Oracle.slStep (query .verification) pk.seed site ch) ((twDigits layerMsg)[ch]'hch)
                      ((twValues pk.seed k.skSeed site 0 (twDigits layerMsg))[ch]'(by rw [twValues_length]; exact hch)) (k' + 1)).read evalHash := by
                  rw [← hcomp1, Nat.zero_add, hwk1]
                rw [hstep1, sl_twValues_getElem pk.seed k.skSeed site (twDigits layerMsg) 0 ch hch]
                simp only [Nat.zero_add, Shared.read_bind]
                have hcomp2 := sl_walk_compose_read .signing .verification pk.seed site ch
                  ((twDigits layerMsg)[ch]'hch) (k' + 1) 0 ((Oracle.slSecret (query .signing) pk.seed k.skSeed site ch).read evalHash)
                simpa only [Nat.zero_add, Nat.add_assoc] using hcomp2
              exact hnotXmss (sl_wots_chain_not_unreleased hdepth run hgood hprivPub hedge hsiteKp hch35 (by omega) hkRem
                (Or.inr ⟨by omega, _, by simpa only [Nat.zero_add, Nat.add_sub_cancel] using hEqIn⟩) houtWalk)
            · rcases List.mem_append.mp hxmssTail with hwotsPk | hclimbIn
              · unfold Oracle.tweak at hwotsPk
                rw [inputs_map] at hwotsPk
                simp only [inputs, Query.audit, query, List.map_cons, List.map_nil, List.mem_singleton] at hwotsPk
                dsimp only [site, layerMsg] at hwotsPk
                have hout0 : truncate16 firstRow.output =
                    (Oracle.tree (Oracle.slLeaf (query .signing) pk.seed k.skSeed site.position)
                      (Oracle.slParent (query .signing) pk.seed site.position) 0 site.keypair).read evalHash := by
                  rw [← hfirstOut, hwotsPk]
                  have hleafEq : (Oracle.tweak (query .verification) pk.seed site.position (.wotsPk site.keypair.toUInt32)
                      (((WotsC.endpoints (Oracle.slStep (query .verification) pk.seed site) 0 (twDigits layerMsg)
                        (twValues pk.seed k.skSeed site 0 (twDigits layerMsg))).read evalHash).flatMap Subtype.val)).read evalHash =
                      (Oracle.tree (Oracle.slLeaf (query .signing) pk.seed k.skSeed site.position)
                        (Oracle.slParent (query .signing) pk.seed site.position) 0 site.keypair).read evalHash := by
                    rw [sl_xmss_endpoints_read_eq, sl_xmss_tree_eq_value]
                    simp only [Oracle.tweak, Shared.read_map, Shared.read_query, xmssLeaf, Merkle.value, twPublic, compressTips]
                    have hmap : ((List.range 35).map (fun ch =>
                        (Oracle.slSecret (query .signing) pk.seed k.skSeed site ch >>= fun v =>
                          WotsC.walk (Oracle.slStep (query .signing) pk.seed site ch) 0 v 15).read evalHash)) =
                        ((List.range 35).map (fun ch =>
                          Id.run (WotsC.walk (chainStep pk.seed site ch) 0 (chainSecret pk.seed k.skSeed site ch) 15))) := by
                      apply List.map_congr_left
                      intro ch _; simp only [Shared.read_bind]
                      have hw : ∀ steps st v0, (WotsC.walk (Oracle.slStep (query .signing) pk.seed site ch) st v0 steps).read evalHash =
                          Id.run (WotsC.walk (chainStep pk.seed site ch) st v0 steps) := by
                        intro steps; induction steps with
                        | zero => intro st v0; simp only [WotsC.walk, Shared.read_pure]; rfl
                        | succ m ihm =>
                            intro st v0; simp only [WotsC.walk, Shared.read_bind, Id.run]
                            have hs : (Oracle.slStep (query .signing) pk.seed site ch st v0).read evalHash =
                                (chainStep pk.seed site ch st v0).run := by
                              unfold Oracle.slStep Oracle.tweak chainStep; rfl
                            rw [hs]; exact ihm (st + 1) _
                      have hsec : (Oracle.slSecret (query .signing) pk.seed k.skSeed site ch).read evalHash =
                          chainSecret pk.seed k.skSeed site ch := by
                        unfold Oracle.slSecret Oracle.tweak chainSecret; rfl
                      rw [hsec]; exact hw 15 0 _
                    rw [hmap]; rfl
                  rw [← hleafEq]
                  unfold Oracle.tweak
                  simp only [Shared.read_map, Shared.read_query, List.append_assoc]; rfl
                exact hnotXmss (sl_xmss_node_not_unreleased hdepth run hgood hprivPub hedge hsiteKp (by decide) (Or.inl (by simp))
                  (Or.inl ⟨rfl, _, by simpa only [Nat.pow_zero, Nat.div_one] using hwotsPk⟩) hout0)
              · obtain ⟨d, hd, hEqD⟩ := sl_climb_inputs_char pk.seed site.position _ 0 site.keypair _ firstRow.input hclimbIn
                dsimp only [site, layerMsg] at hEqD
                have hplen : (Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position)
                    0 site.keypair Params.xmssHeight).length = Params.xmssHeight := by
                  have : ∀ n l i', (Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position) l i' n).length = n := by
                    intro n; induction n with | zero => simp [Merkle.path] | succ _ ih => intro _ _; simp [Merkle.path, ih]
                  exact this ..
                have hd9 : d < Params.xmssHeight := by simpa only [site, hplen] using hd
                by_cases htop : d + 1 < Params.xmssHeight
                · have hparEqEx : ∃ l0 r0 : Node, firstRow.input = paddedSeed pk.seed ++ statelessAddressBytes site.position
                      (.xmss (d + 1).toUInt32 (site.keypair / 2 ^ (d + 1)).toUInt32) ++ (l0.val ++ r0.val) := by
                    dsimp only [site]
                    by_cases hev : (sel.sites[layer].keypair / 2 ^ d) % 2 = 0 <;>
                      (simp only [hev, ↓reduceIte, Nat.zero_add] at hEqD; exact ⟨_, _, hEqD⟩)
                  obtain ⟨lpar, rpar, hparEq⟩ := hparEqEx
                  have houtPar : truncate16 firstRow.output =
                      (Oracle.tree (Oracle.slLeaf (query .signing) pk.seed k.skSeed site.position)
                        (Oracle.slParent (query .signing) pk.seed site.position) (d + 1) (site.keypair / 2 ^ (d + 1))).read evalHash := by
                    rw [← hfirstOut]
                    have htakePath : ∀ (d0 n l i : Nat), d0 ≤ n →
                        (Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position) l i n).take d0 =
                        Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position) l i d0 := by
                      intro d0; induction d0 with
                      | zero => intro _ _ _ _; simp [Merkle.path]
                      | succ d0' ih =>
                          intro n l i h0; cases n with
                          | zero => omega
                          | succ n' => simp only [Merkle.path, List.take_succ_cons]; exact congrArg (_ :: ·) (ih n' (l + 1) (i / 2) (by omega))
                    have hdPath : d < (Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position)
                        0 site.keypair Params.xmssHeight).length := by rw [hplen]; exact hd9
                    have htakeS : (Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position)
                          0 site.keypair Params.xmssHeight).take (d + 1) =
                        (Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position)
                          0 site.keypair Params.xmssHeight).take d ++
                          [(Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position)
                            0 site.keypair Params.xmssHeight)[d]'hdPath] :=
                      List.take_succ_eq_append_getElem hdPath
                    have hclimbS := Merkle.climb_path (xmssLeaf pk.seed k.skSeed site.position)
                      (xmssBranch pk.seed site.position) 0 site.keypair (d + 1)
                    have hlenPre : ((Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position)
                        0 site.keypair Params.xmssHeight).take d).length = d := by
                      rw [List.length_take_of_le (by rw [hplen]; omega)]
                    rw [← htakePath (d + 1) Params.xmssHeight 0 site.keypair (by omega), htakeS, merkle_climb_append, hlenPre] at hclimbS
                    have hleaf0 : xmssLeaf pk.seed k.skSeed site.position site.keypair =
                        Merkle.value (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position) 0 site.keypair := rfl
                    have hvalEq : (Oracle.tree (Oracle.slLeaf (query .signing) pk.seed k.skSeed site.position)
                        (Oracle.slParent (query .signing) pk.seed site.position) (d + 1) (site.keypair / 2 ^ (d + 1))).read evalHash =
                        Merkle.climb (xmssBranch pk.seed site.position) (0 + d) (site.keypair / 2 ^ d)
                          (Merkle.climb (xmssBranch pk.seed site.position) 0 site.keypair (xmssLeaf pk.seed k.skSeed site.position site.keypair)
                            ((Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position)
                              0 site.keypair Params.xmssHeight).take d))
                          [(Merkle.path (xmssLeaf pk.seed k.skSeed site.position) (xmssBranch pk.seed site.position)
                            0 site.keypair Params.xmssHeight)[d]'hdPath] := by
                      rw [sl_xmss_tree_eq_value, hleaf0]; simpa only [Nat.zero_add] using hclimbS.symm
                    have hleafEq : (Oracle.tweak (query .verification) pk.seed site.position (.wotsPk site.keypair.toUInt32)
                        (((WotsC.endpoints (Oracle.slStep (query .verification) pk.seed site) 0 (twDigits layerMsg)
                          (twValues pk.seed k.skSeed site 0 (twDigits layerMsg))).read evalHash).flatMap Subtype.val)).read evalHash =
                        xmssLeaf pk.seed k.skSeed site.position site.keypair := by
                      rw [sl_xmss_endpoints_read_eq]
                      simp only [Oracle.tweak, Shared.read_map, Shared.read_query, xmssLeaf, twPublic, compressTips]
                      have hmap : ((List.range 35).map (fun ch =>
                          (Oracle.slSecret (query .signing) pk.seed k.skSeed site ch >>= fun v =>
                            WotsC.walk (Oracle.slStep (query .signing) pk.seed site ch) 0 v 15).read evalHash)) =
                          ((List.range 35).map (fun ch =>
                            Id.run (WotsC.walk (chainStep pk.seed site ch) 0 (chainSecret pk.seed k.skSeed site ch) 15))) := by
                        apply List.map_congr_left
                        intro ch _; simp only [Shared.read_bind]
                        have hw : ∀ steps st v0, (WotsC.walk (Oracle.slStep (query .signing) pk.seed site ch) st v0 steps).read evalHash =
                            Id.run (WotsC.walk (chainStep pk.seed site ch) st v0 steps) := by
                          intro steps; induction steps with
                          | zero => intro st v0; simp only [WotsC.walk, Shared.read_pure]; rfl
                          | succ m ihm =>
                              intro st v0; simp only [WotsC.walk, Shared.read_bind, Id.run]
                              have hs : (Oracle.slStep (query .signing) pk.seed site ch st v0).read evalHash =
                                  (chainStep pk.seed site ch st v0).run := by
                                unfold Oracle.slStep Oracle.tweak chainStep; rfl
                              rw [hs]; exact ihm (st + 1) _
                        have hsec : (Oracle.slSecret (query .signing) pk.seed k.skSeed site ch).read evalHash =
                            chainSecret pk.seed k.skSeed site ch := by
                          unfold Oracle.slSecret Oracle.tweak chainSecret; rfl
                        rw [hsec]; exact hw 15 0 _
                      erw [hmap]; rfl
                    have hpow : (site.keypair / 2 ^ d) / 2 = site.keypair / 2 ^ (d + 1) := by
                      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
                    rw [hvalEq]
                    simp only [Merkle.climb, Nat.zero_add, xmssBranch, th, hpow]
                    dsimp only [site, layerMsg] at hleafEq ⊢
                    simp only [Nat.zero_add, hleafEq] at hEqD
                    by_cases hev : (sel.sites[layer].keypair / 2 ^ d) % 2 = 0 <;>
                      (simp only [hev, ↓reduceIte] at hEqD ⊢; rw [hEqD])
                  exact hnotXmss (sl_xmss_node_not_unreleased hdepth run hgood hprivPub hedge hsiteKp htop (Or.inl rfl)
                    (Or.inr ⟨Nat.succ_pos _, lpar, rpar, hparEq⟩) houtPar)
                · have hd9Eq : d + 1 = Params.xmssHeight := by simp only [Params.xmssHeight] at hd9 htop ⊢; omega
                  by_cases hev : (sel.sites[layer].keypair / 2 ^ d) % 2 = 0 <;>
                    (simp only [hev, ↓reduceIte, Nat.zero_add, hd9Eq] at hEqD;
                     exact hfirstNc (Or.inr (Or.inr (Or.inr (Or.inl ⟨sel.sites[layer].position, _, _, _, hEqD⟩)))))
        · simp [inputs, Query.audit, pure] at hdone

attribute [local irreducible] keyFromTape Oracle.sfSign Oracle.slSign in
theorem prior_hit_not_released_earlier
    {l : Layout} (hdepth : l.depth = 8) {b : Budget} {A : Adversary n}
    {e : Fin (2 ^ 384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some ((pk, some (t, x, true)), tr, last))
    (hgood : goodPriorTape e ds)
    {stopPast : Trace} {role : Phase} {pubA : Bytes}
    (stopDisj :
      letI : HashSemantics := world last
      jointStopped (released pk (bitcoinSchedule l b A e r)) (game l b A e r) ⟨[], ds⟩ [] =
        .hiddenHit stopPast role pubA ∨
      jointStopped (released pk (bitcoinSchedule l b A e r)) (game l b A e r) ⟨[], ds⟩ [] =
        .prequeryReuse stopPast role pubA)
    {pubBefore : Trace} {pubEntry : Entry} {pubAfter : Trace}
    (hpubSplit : tr = pubBefore ++ [pubEntry] ++ pubAfter)
    (hpubOrd : ordinary pubEntry.phase = true)
    (hpubInput : pubEntry.input = pubA)
    (hpubFresh : ∀ row ∈ pubBefore, ordinary row.phase = true → row.input ≠ pubA)
    {firstRow : Entry} (hfirstMem : firstRow ∈ tr)
    (hfirstNc : ¬ IsControlOrRootInput pk.seed firstRow.input)
    (hedge : HonestEdge pk.seed firstRow.input (truncate16 firstRow.output) pubA)
    (ev : Nat × Reply)
    (hevMem : letI : HashSemantics := world last; ev ∈ bitcoinSchedule l b A e r)
    (hevClk : ev.1 ≤ pubBefore.length) (z : Triple) (hsigned : signed ev = some z) :
    letI : HashSemantics := world last
    truncate16 firstRow.output ∉ sigNodes z.signature ∧
    firstRow.input ∉ inputs evalHash (inspect pk z) := by
  letI : HashSemantics := world last
  have hprivPub := private_mem_of_stopDisj run stopDisj
  have hnotInsp := joint_stop_not_released_earlier_inspect hdepth run stopDisj hpubSplit hpubOrd hpubInput hpubFresh ev hevMem hevClk z hsigned
  have hnotGrind := joint_stop_not_released_earlier_grind run stopDisj hpubSplit hpubOrd hpubInput hpubFresh ev hevMem hevClk z hsigned
  obtain ⟨_, segment, suffix, _, hsegSigned, _, _, htrEq⟩ :=
    sampled_scheduled_signed_segment_clock run hevMem hsigned
  obtain ⟨counter, rand, hsignOk, hseg2⟩ := hsegSigned
  let k := keyFromTape l e
  have hsignUnfold : Shrincs.sign z.message z.context k.bytes counter rand = .ok z.signature := hsignOk
  unfold Shrincs.sign at hsignUnfold
  have hctxLe : ¬ z.context.length > 255 := by
    intro hgt; simp [hgt, throw, bind, Except.bind] at hsignUnfold
  simp only [hctxLe, ↓reduceIte] at hsignUnfold
  have hparseK : StatefulSecretKey.parse k.bytes = .ok k := parse_secretKey k
  simp only [hparseK, bind, Except.bind] at hsignUnfold
  cases hsel : counter.bind (fun q => k.layout.select q.toNat) with
  | some loc =>
      have hq : ∃ q, counter = some q ∧ k.layout.select q.toNat = some loc := by
        cases counter with
        | none => simp at hsel
        | some q => exact ⟨q, rfl, hsel⟩
      obtain ⟨q, rfl, hselQ⟩ := hq
      have hfilt : (some q).filter (fun q => (k.layout.select q.toNat).isSome) = some q := by
        simp [hselQ]
      rw [hfilt] at hsignUnfold
      have hbm : ∃ framed, boundMessage z.context k.publicKey.slRoot z.message = .ok framed := by
        have h1 := hsignUnfold
        unfold signStateful at h1
        cases hbm' : boundMessage z.context k.publicKey.slRoot z.message with
        | error e => simp [hbm', bind, Except.bind] at h1
        | ok framed => exact ⟨framed, rfl⟩
      obtain ⟨framed, hframe⟩ := hbm
      have hsegSub : ∀ a ∈ inputs evalHash (Oracle.sfSign (query .signing) k loc framed),
          ∃ row ∈ tr, row.input = a := by
        intro a ha
        have hmemSeg2 : a ∈ segment.2.map Entry.input := by
          rw [hseg2]
          change a ∈ inputs evalHash (Oracle.sign (query .signing) z.message z.context k (some q) rand)
          unfold Oracle.sign
          simp only [hctxLe, ↓reduceIte, hsel, hframe]
          exact ha
        obtain ⟨row, hrowSeg2, rfl⟩ := List.mem_map.mp hmemSeg2
        exact ⟨row, by rw [htrEq]; exact List.mem_append_left _ (List.mem_append_right _ hrowSeg2), rfl⟩
      exact sf_sigNodes_and_inspect_not_published hdepth run hgood hfirstMem hfirstNc hprivPub hedge
        hselQ hframe hsignUnfold hsegSub hnotInsp hnotGrind
  | none =>
      have hfilt : counter.filter (fun q => (k.layout.select q.toNat).isSome) = none := by
        cases counter with
        | none => rfl
        | some q =>
            simp only [Option.bind] at hsel
            simp [hsel]
      rw [hfilt] at hsignUnfold
      cases hbm : boundMessage z.context k.publicKey.sfRoot z.message with
      | error e => simp [hbm] at hsignUnfold
      | ok framed =>
          simp only [hbm, pure, Except.pure, Except.ok.injEq] at hsignUnfold
          have hwire : z.signature = (Stateless.sign k framed rand).bytes := hsignUnfold.symm
          have hsegSub : ∀ a ∈ inputs evalHash (Oracle.slSign (query .signing) k framed rand),
              ∃ row ∈ tr, row.input = a := by
            intro a ha
            have hmemSeg2 : a ∈ segment.2.map Entry.input := by
              rw [hseg2]
              change a ∈ inputs evalHash (Oracle.sign (query .signing) z.message z.context k counter rand)
              unfold Oracle.sign
              simp only [hctxLe, ↓reduceIte, hsel, hbm, inputs_bind]
              exact List.mem_append_left _ ha
            obtain ⟨row, hrowSeg2, rfl⟩ := List.mem_map.mp hmemSeg2
            exact ⟨row, by rw [htrEq]; exact List.mem_append_left _ (List.mem_append_right _ hrowSeg2), rfl⟩
          exact sl_sigNodes_and_inspect_not_published hdepth run hgood hfirstMem hfirstNc hprivPub hedge
            hbm hwire hsegSub hnotInsp

end Shrincs.Security.ROM.FirstHidden
