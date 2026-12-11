import Proofs.SampledReduction

namespace Shrincs.Security.Work
open Shared Replay Oracle

private def Prefixed (seed : Node) (p : Query α) : Prop :=
  ∀ H a, a ∈ inputs H p → a.take 16 = seed.val

private theorem prefixed_hash (seed : Node) (r : Phase) (rest : Bytes) :
    Prefixed seed (query r (paddedSeed seed ++ rest)) := by
  intro H a member
  change a ∈ [paddedSeed seed ++ rest] at member
  have eq := List.mem_singleton.mp member
  rw [eq]
  simp only [paddedSeed,List.append_assoc,List.take_left' seed.property]

private theorem prefixed_pure (v : α) : Prefixed seed (pure v : Query α) := by
  intro H a h
  cases h

private theorem prefixed_bind {p : Query α} {f : α → Query β}
    (first : Prefixed seed p) (rest : ∀ v, Prefixed seed (f v)) :
    Prefixed seed (p >>= f) := by
  intro H a h
  rw [inputs_bind] at h
  exact (List.mem_append.mp h).elim (first H a) (rest _ H a)

private theorem prefixed_map {p : Query α} (pre : Prefixed seed p) (f : α → β) :
    Prefixed seed (f <$> p) := by
  intro H a h
  rw [inputs_map] at h
  exact pre H a h

private theorem prefixed_mapM (items : List α) (f : α → Query β)
    (pref : ∀ x, Prefixed seed (f x)) : Prefixed seed (items.mapM f) := by
  induction items with
  | nil => exact prefixed_pure _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact prefixed_bind (pref x) (fun _ => prefixed_bind ih (fun _ => prefixed_pure _))

private theorem prefixed_walk (step : Nat → Node → Query Node)
    (pref : ∀ j x, Prefixed seed (step j x)) (j : Nat) (v : Node) (n : Nat) :
    Prefixed seed (WotsC.walk step j v n) := by
  induction n generalizing j v with
  | zero => exact prefixed_pure _
  | succ n ih => exact prefixed_bind (pref j v) (fun _ => ih _ _)

private theorem prefixed_parent (seed : Node) (r p l v) :
    Prefixed seed (parentHash (query r) seed p l v) := by
  change Prefixed seed (truncate16 <$> query r
    (paddedSeed seed ++ addressBytes p .tree ++ (l.val ++ v.val)))
  rw [List.append_assoc]
  exact prefixed_map (prefixed_hash _ _ _) _

private theorem prefixed_sfLeaf (r : Phase) (k : StatefulSecretKey) (p : Location) :
    Prefixed k.publicKey.seed (sfLeaf (query r) k p) := by
  unfold sfLeaf
  apply prefixed_bind
  · apply prefixed_mapM
    intro c
    apply prefixed_bind
    · unfold sfSecret
      rw [List.append_assoc]
      exact prefixed_map (prefixed_hash _ _ _) _
    · intro v
      apply prefixed_walk
      intro j x
      change Prefixed k.publicKey.seed (truncate16 <$> query r
        (paddedSeed k.publicKey.seed ++ addressBytes p.position (.chain c.toUInt32 j.toUInt32) ++ x.val))
      rw [List.append_assoc]
      exact prefixed_map (prefixed_hash _ _ _) _
  · intro vs
    rw [List.append_assoc]
    exact prefixed_map (prefixed_hash _ _ _) _

private theorem prefixed_fx (r : Phase) (k : StatefulSecretKey) (p : Location) (n : Nat) :
    Prefixed k.publicKey.seed (fxValue (query r) k p n) := by
  induction n generalizing p with
  | zero => exact prefixed_sfLeaf _ _ _
  | succ n ih =>
    unfold fxValue
    split
    · exact prefixed_sfLeaf _ _ _
    · exact prefixed_bind (ih _) (fun _ => prefixed_bind (ih _) (fun _ => prefixed_parent _ _ _ _ _))

private theorem prefixed_slHash (r : Phase) (seed : Node) (p : Position) (role : StatelessRole) (body : Bytes) :
    Prefixed seed (tweak (query r) seed p role body) := by
  unfold tweak
  rw [List.append_assoc]
  exact prefixed_map (prefixed_hash _ _ _) _

private theorem prefixed_slLeaf (r : Phase) (seed sk : Node) (p : Position) (i : Nat) :
    Prefixed seed (slLeaf (query r) seed sk p i) := by
  unfold slLeaf
  apply prefixed_bind
  · apply prefixed_mapM
    intro c
    apply prefixed_bind (prefixed_slHash _ _ _ _ _)
    intro v
    exact prefixed_walk _ (fun _ _ => prefixed_slHash _ _ _ _ _) 0 v 15
  · intro _
    exact prefixed_slHash _ _ _ _ _

private theorem prefixed_tree (leaf : Nat → Query Node) (branch : Nat → Nat → Node → Node → Query Node)
    (a : ∀ i, Prefixed seed (leaf i)) (b : ∀ h i x y, Prefixed seed (branch h i x y)) (h i : Nat) :
    Prefixed seed (Oracle.tree leaf branch h i) := by
  induction h generalizing i with
  | zero => exact a i
  | succ h ih => exact prefixed_bind (ih _) (fun _ => prefixed_bind (ih _) (fun _ => b _ _ _ _))

/-- The two key-generation paths use the padded public seed on every actual
    hash input. Different public seeds therefore give disjoint input domains. -/
theorem keygen_seed_domain (seed sk prf : Node) (l : Layout) (H : Bytes → Digest) {a : Bytes}
    (mem : a ∈ inputs H (Oracle.generateKey (query .keygen) sk prf seed l)) : a.take 16 = seed.val := by
  have p : Prefixed seed (Oracle.generateKey (query .keygen) sk prf seed l) := by
    unfold Oracle.generateKey
    apply prefixed_bind (prefixed_tree _ _ (fun i => prefixed_slLeaf _ _ _ _ _) (fun h i x y => prefixed_slHash _ _ _ _ _) _ _)
    intro root
    exact prefixed_bind (prefixed_fx _ _ _ _) (fun _ => prefixed_pure _)
  exact p H a mem

theorem keygen_sample_seed_domain {seed sk prf : Node} {l : Layout} {ds k tr last}
    (ran : (Oracle.generateKey (query .keygen) sk prf seed l).sample ⟨[],ds⟩ = some (k,tr,last))
    {a : Bytes} (mem : a ∈ tr.map Entry.input) : a.take 16 = seed.val := by
  apply keygen_seed_domain seed sk prf l (ROM.world last).digest
  simpa only [inputs,ROM.sampled_audit ran] using mem

end Shrincs.Security.Work
