import Proofs.PublicReplay
import Proofs.WotsC

namespace Shrincs.Security.Work
open Shared Replay Oracle
set_option maxRecDepth 4096

private def SameInputs (H : Bytes → Digest) (p q : Query α) :=
  p.read H = q.read H ∧ inputs H p = inputs H q

private theorem same_bind {H : Bytes → Digest} {p q : Query α} {f g : α → Query β}
    (front : SameInputs H p q) (tail : ∀ x, SameInputs H (f x) (g x)) :
    SameInputs H (p >>= f) (q >>= g) := by
  obtain ⟨read,inps⟩ := front
  refine ⟨?_,?_⟩
  · simp only [read_bind,read,(tail _).1]
  · simp only [inputs_bind,inps,read,(tail _).2]

private theorem same_mapM {H : Bytes → Digest} {f g : α → Query β} (xs : List α)
    (same : ∀ x, SameInputs H (f x) (g x)) :
    SameInputs H (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [List.mapM_cons]
    exact same_bind (same x) (fun _ => same_bind ih (fun _ => ⟨rfl,rfl⟩))

private theorem same_walk {H : Bytes → Digest} {f g : Nat → Node → Query Node} (j : Nat) (v : Node) (n : Nat)
    (same : ∀ i x, SameInputs H (f i x) (g i x)) :
    SameInputs H (WotsC.walk f j v n) (WotsC.walk g j v n) := by
  induction n generalizing j v with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact same_bind (same j v) (fun _ => ih _ _)

private theorem same_leaf (H : Bytes → Digest) (r q : Phase) (k : StatefulSecretKey) (p : Location) :
    SameInputs H (sfLeaf (query r) k p) (sfLeaf (query q) k p) := by
  unfold sfLeaf
  apply same_bind
  · apply same_mapM
    intro _
    exact same_bind ⟨rfl,rfl⟩ (fun _ => same_walk _ _ _ (fun _ _ => ⟨rfl,rfl⟩))
  · exact fun _ => ⟨rfl,rfl⟩

private theorem same_tree (H : Bytes → Digest) (r q : Phase) (k : StatefulSecretKey) (p : Location) (n : Nat) :
    SameInputs H (fxValue (query r) k p n) (fxValue (query q) k p n) := by
  induction n generalizing p with
  | zero => exact same_leaf H r q k p
  | succ n ih =>
    simp only [fxValue]
    split
    · exact same_leaf H r q k p
    · exact same_bind (ih _) (fun _ => same_bind (ih _) (fun _ => ⟨rfl,rfl⟩))

/-- Authentication-path construction only replays raw inputs from the tree
    already built at key generation. The entries' phases may differ. -/
theorem opening_reuses_tree (H : Bytes → Digest) (r q : Phase) (k : StatefulSecretKey)
    (target p : Location) (n : Nat) :
    inputs H (fxOpening (query r) k target p n) ⊆ inputs H (fxValue (query q) k p n) := by
  induction n generalizing p with
  | zero =>
    simp only [fxOpening]
    split <;> exact (by simp [inputs,Query.audit,pure])
  | succ n ih =>
    simp only [fxOpening,fxValue]
    split
    · split <;> exact (by simp [inputs,Query.audit,pure])
    · let bit := target.index.testBit (target.depth-(p.depth+1))
      let path := fxOpening (query r) k target (Fxmss.child p bit.toNat) n
      have old := ih (Fxmss.child p bit.toNat)
      have eqVal (z : Location) : inputs H (fxValue (query r) k z n) =
          inputs H (fxValue (query q) k z n) := (same_tree H r q k z n).2
      simp only [inputs_bind]
      change inputs H path ++ _ ⊆ _
      have pureInputs {α : Type} (v : α) : inputs H (pure v : Query α) = [] := rfl
      cases bits : bit
      all_goals
        cases ok : path.read H
        · simp only [inputs,Query.audit,pure,List.map_nil,List.append_nil]
          intro a h
          have sub := old h
          simp only [bits,Bool.toNat,inputs] at sub
          simp only [List.mem_append]
          first | exact Or.inl sub | exact Or.inr (Or.inl sub)
        · simp only [inputs_bind,pureInputs,List.append_nil,eqVal]
          intro a h
          rcases List.mem_append.mp h with a | a
          · have sub := old a
            simp only [bits,Bool.toNat] at sub
            simp only [List.mem_append]
            first | exact Or.inl sub | exact Or.inr (Or.inl sub)
          · simp only [show target.index.testBit (target.depth-(p.depth+1)) = bit from rfl,
              bits,Bool.not_false,Bool.not_true,Bool.toNat] at a
            simp only [List.mem_append]
            first | exact Or.inl a | exact Or.inr (Or.inl a)

private theorem walk_prefix (H : Bytes → Digest) (step : Nat → Node → Query Node)
    (v : Node) (d : Nat) (small : d ≤ 15) :
    inputs H (WotsC.walk step 0 v d) ⊆ inputs H (WotsC.walk step 0 v 15) := by
  have split := WotsC.walk_add step 0 d (15-d) v
  rw [Nat.add_sub_of_le small] at split
  rw [split,inputs_bind]
  exact List.subset_append_left ..

private theorem chains_prefix (H : Bytes → Digest)
    (secret : Nat → Query Node) (step : Nat → Nat → Node → Query Node)
    (c : Nat) (ds : List Nat) (small : ∀ d ∈ ds, d ≤ 15) :
    inputs H (Oracle.chains secret step c ds) ⊆
      inputs H ((List.range' c ds.length).mapM (fun i =>
        secret i >>= fun v => WotsC.walk (step i) 0 v 15)) := by
  induction ds generalizing c with
  | nil =>
    intro a h
    change a ∈ [] at h
    cases h
  | cons d ds ih =>
    simp only [Oracle.chains,List.length_cons,List.range'_succ,List.mapM_cons,inputs_bind]
    have next := ih (c+1) (fun d hd => small _ (List.mem_cons_of_mem _ hd))
    have pureInputs {α : Type} (x : α) : inputs H (pure x : Query α) = [] := rfl
    simp only [pureInputs,List.append_nil]
    intro a hm
    have sub := walk_prefix H (step c) ((secret c).read H) d (small d List.mem_cons_self)
    simp only [List.mem_append] at hm ⊢
    rcases hm with hs | hw | tail
    · exact Or.inl (Or.inl hs)
    · exact Or.inl (Or.inr (sub hw))
    · exact Or.inr (next tail)

/-- Recomputing a stateful signature's shortened chains repeats inputs from
    the full public-key chains. No assumption about digest values is needed. -/
theorem signing_chains_reuse_leaf (H : Bytes → Digest) (r q : Phase) (k : StatefulSecretKey)
    (loc : Location) (ds : List Nat) (width : ds.length = 32) (bounds : ∀ d ∈ ds, d ≤ 15) :
    inputs H (Oracle.chains (sfSecret (query r) k loc.position)
      (sfStep (query r) k.publicKey.seed loc.position) 0 ds) ⊆ inputs H (sfLeaf (query q) k loc) := by
  rw [← (same_leaf H r q k loc).2]
  have h := chains_prefix H (sfSecret (query r) k loc.position)
    (sfStep (query r) k.publicKey.seed loc.position) 0 ds bounds
  rw [width,← List.range_eq_range'] at h
  simp only [sfLeaf,inputs_bind,inputs_map]
  exact List.Subset.trans h (List.subset_append_left ..)

/-- The first stateful UXMSS reservation is the right child of the root.
    Its signing-chain calls are all replays of earlier key-generation inputs. -/
theorem ux_first_chains_reuse_tree (H : Bytes → Digest) (r q : Phase) (k : StatefulSecretKey)
    (shape : k.layout.shape = .ux) (ds : List Nat) (width : ds.length = 32) (bounds : ∀ d ∈ ds, d ≤ 15) :
    let loc := Fxmss.child Fxmss.root 1
    inputs H (Oracle.chains (sfSecret (query r) k loc.position)
      (sfStep (query r) k.publicKey.seed loc.position) 0 ds) ⊆ inputs H (fxValue (query q) k Fxmss.root 8) := by
  intro loc
  have reuse := signing_chains_reuse_leaf H r q k loc ds width bounds
  intro a mem
  have leaf := reuse mem
  rw [fxValue]
  simp only [Fxmss.root,Nat.zero_ne_one,and_false,ite_false,inputs_bind]
  have right : fxValue (query q) k (Fxmss.child Fxmss.root 1) 7 = sfLeaf (query q) k loc := by
    rw [fxValue]
    simp [shape,Fxmss.child,Fxmss.root,loc]
  exact List.mem_append_right _ (List.mem_append_left _ (right ▸ leaf))


end Shrincs.Security.Work
