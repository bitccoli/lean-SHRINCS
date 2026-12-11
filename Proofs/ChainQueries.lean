import Proofs.OpeningSources

namespace Shrincs.Security

variable [HashSemantics]
open WotsC

def stepInput (seed : Node) (k : WotsKey) (c j : Nat) (v : Node) : Bytes :=
  match k with
  | .sf p => Binding.chainInput seed p c j v
  | .sl p i => paddedSeed seed ++ statelessAddressBytes p (.chain i c.toUInt32 j.toUInt32) ++ v.val

theorem step_hash (seed k c j v) : (k.step seed c j v : Node) = Binding.Hash16 (stepInput seed k c j v) := by
  cases k with
  | sf => rfl
  | sl p i => simp [WotsKey.step,Stateless.chainStep,Stateless.th,stepInput]

def walkInputs (seed : Node) (k : WotsKey) (c j : Nat) (v : Node) : Nat → List Bytes
  | 0 => []
  | n+1 => stepInput seed k c j v :: walkInputs seed k c (j+1) (k.step seed c j v) n

def chainInputs (seed : Node) (k : WotsKey) (c : Nat) : List Nat → List Node → List Bytes
  | d::ds,v::vs => walkInputs seed k c d v (remaining d) ++ chainInputs seed k (c+1) ds vs
  | _,_ => []

def PrefixCollision (bs : List Bytes) := ∃ a ∈ bs, ∃ b ∈ bs, Binding.Collision a b
/-- One step immediately before a previously disclosed value. Both its address
    and its hash input are fixed by the verifier's chain computations. -/
def Before (seed k start ds vs) (input : Bytes) (target : Node) :=
  ∃ (i j : Nat) (x : Node), (ds : List Nat)[i]? = some (j+1) ∧
    (vs : List Node)[i]? = some target ∧ input = stepInput seed k (start+i) j x

def PreimageHit (seed k start ds vs) (bs : List Bytes) :=
  ∃ input ∈ bs, Before seed k start ds vs input (Binding.Hash16 input)

private theorem walk_append (seed k c j v n m) : walkInputs seed k c j v (n+m) =
    walkInputs seed k c j v n ++ walkInputs seed k c (j+n) (walk (k.step seed c) j v n) m := by
  induction n generalizing j v with
  | zero => simp [walkInputs,walk,pure]
  | succ n ih => simp only [Nat.succ_add,walkInputs,walk,List.cons_append,bind,Nat.add_succ]; rw [ih]; simp [Nat.add_assoc,Nat.add_comm 1]

private theorem merge {seed k c j x y n bs} (ne : x ≠ y)
    (eq : walk (k.step seed c) j x n = walk (k.step seed c) j y n)
    (hx : walkInputs seed k c j x n ⊆ bs) (hy : walkInputs seed k c j y n ⊆ bs) : PrefixCollision bs := by
  induction n generalizing j x y with
  | zero => contradiction
  | succ n ih =>
    by_cases joined : k.step seed c j x = k.step seed c j y
    · refine ⟨_,hx List.mem_cons_self,_,hy List.mem_cons_self,?_,by simpa only [step_hash] using joined⟩
      intro e
      cases k <;> exact ne (Subtype.ext (List.append_cancel_left e))
    · exact ih joined eq (fun ⦃_⦄ h => hx (List.mem_cons_of_mem _ h)) (fun ⦃_⦄ h => hy (List.mem_cons_of_mem _ h))

private theorem lower {seed k c a b v w bs} (lt : b < a) (bound : a ≤ 15)
    (eq : walk (k.step seed c) a v (remaining a) = walk (k.step seed c) b w (remaining b))
    (hv : walkInputs seed k c a v (remaining a) ⊆ bs) (hw : walkInputs seed k c b w (remaining b) ⊆ bs) :
    PrefixCollision bs ∨ ∃ j x, a = j+1 ∧ stepInput seed k c j x ∈ walkInputs seed k c b w (remaining b) ∧ Binding.Hash16 (stepInput seed k c j x) = v := by
  let n := a-b-1
  let mid := walk (k.step seed c) b w n
  let j := b+n
  have align : j+1 = a := by dsimp [j,n]; omega
  have size : remaining b = n+(remaining a+1) := by dsimp [n,remaining]; omega
  rw [size,walk_add] at eq
  rw [size,walk_append] at hw
  have tail : walkInputs seed k c j mid (remaining a+1) ⊆ bs :=
    fun ⦃_⦄ h => hw (List.mem_append_right _ h)
  change _ = walk (k.step seed c) (j+1) (k.step seed c j mid) (remaining a) at eq
  by_cases same : k.step seed c j mid = v
  · refine Or.inr ⟨j,mid,align.symm,?_,(step_hash ..).symm.trans same⟩
    rw [size,walk_append]; exact List.mem_append_right _ List.mem_cons_self
  · have rem : walkInputs seed k c (j+1) (k.step seed c j mid) (remaining a) ⊆ bs :=
      fun ⦃_⦄ h => tail (List.mem_cons_of_mem _ h)
    rw [align] at eq rem
    exact Or.inl (merge (Ne.symm same) eq hv rem)

private theorem ordered_or_bad {seed k bs} (c ds es vs ws)
    (lv : vs.length = ds.length) (lw : ws.length = es.length) (sizes : ds.length = es.length)
    (hv : chainInputs seed k c ds vs ⊆ bs) (hw : chainInputs seed k c es ws ⊆ bs)
    (bounds : ∀ d ∈ ds, d ≤ 15)
    (ends : endpoints (k.step seed) c ds vs = endpoints (k.step seed) c es ws)
    (nc : ¬PrefixCollision bs) (np : ¬PreimageHit seed k c ds vs (chainInputs seed k c es ws)) :
    (∀ z ∈ ds.zip es, z.1 ≤ z.2) ∧ (ds = es → vs = ws) := by
  induction ds generalizing c es vs ws with
  | nil => cases vs <;> cases es <;> cases ws <;> simp_all
  | cons a ds ih =>
    cases es with
    | nil => simp at sizes
    | cons b es =>
      cases vs with
      | nil => simp at lv
      | cons v vs =>
        cases ws with
        | nil => simp at lw
        | cons w ws =>
          obtain ⟨he,ht⟩ := List.cons.inj ends
          have left := List.Subset.trans (List.subset_append_left ..) hv
          have right := List.Subset.trans (List.subset_append_left ..) hw
          have tail := ih (c+1) es vs ws (by simpa using lv) (by simpa using lw) (by simpa using sizes)
            (List.Subset.trans (List.subset_append_right ..) hv) (List.Subset.trans (List.subset_append_right ..) hw)
            (fun _ h => bounds _ (List.mem_cons_of_mem _ h)) ht (by
              intro ⟨input,hi,i,j,xx,dd,vv,inp⟩
              exact np ⟨input,List.mem_append_right _ hi,i+1,j,xx,dd,vv,by simpa [Nat.add_assoc,Nat.add_comm 1] using inp⟩)
          have le : a ≤ b := by
            apply Nat.le_of_not_gt
            intro lt
            rcases lower lt (bounds _ List.mem_cons_self) he left right with col | ⟨j,xx,ha,hu,eq⟩
            · exact nc col
            · exact np ⟨_,List.mem_append_left _ hu,0,j,xx,by simp [ha],by simp [eq],by simp⟩
          constructor
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact le
            · exact tail.1 _ hz
          · intro equal
            obtain ⟨rfl,rfl⟩ := List.cons.inj equal
            have vEq : v = w := Classical.byContradiction fun ne => nc (merge ne he left right)
            rw [vEq,tail.2 rfl]

private def width : WotsKey → Nat | .sf _ => 32 | .sl .. => 35

theorem observed_endpoints {seed k u v xs ys bs}
    (a : ValidChains k u xs) (b : ValidChains k v ys)
    (hx : chainInputs seed k 0 (k.digits u) xs ⊆ bs) (hy : chainInputs seed k 0 (k.digits v) ys ⊆ bs)
    (diff : (u,xs) ≠ (v,ys))
    (eq : endpoints (k.step seed) 0 (k.digits u) xs = endpoints (k.step seed) 0 (k.digits v) ys) :
    PrefixCollision bs ∨ PreimageHit seed k 0 (k.digits u) xs (chainInputs seed k 0 (k.digits v) ys) := by
  classical
  by_cases nc : PrefixCollision bs
  · exact Or.inl nc
  by_cases np : PreimageHit seed k 0 (k.digits u) xs (chainInputs seed k 0 (k.digits v) ys)
  · exact Or.inr np
  exfalso
  apply diff
  have bounds (k : WotsKey) (word values) (ok : ValidChains k word values) :
      (k.digits word).length = width k ∧ ∀ d ∈ k.digits word, d ≤ 15 := by
    cases k with
    | sf p =>
      obtain ⟨ds,hd⟩ := Option.isSome_iff_exists.mp ok.2
      simp only [WotsKey.digits,hd,Option.getD_some]
      exact ⟨(digit_facts hd).1,(digit_facts hd).2.2⟩
    | sl p i =>
      refine ⟨Stateless.twDigits_length _,?_⟩
      intro d hd
      rcases List.mem_append.mp hd with h | h <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;>
        exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have ord := ordered_or_bad 0 _ _ xs ys a.1 b.1 ((bounds _ _ _ a).1.trans (bounds _ _ _ b).1.symm)
    hx hy (bounds _ _ _ a).2 eq nc np
  have same : u = v := by
    cases k with
    | sl p i => exact tw_antichain ord.1
    | sf p =>
      obtain ⟨ds,hd⟩ := Option.isSome_iff_exists.mp a.2
      obtain ⟨es,he⟩ := Option.isSome_iff_exists.mp b.2
      have le := ord.1
      simp only [WotsKey.digits,hd,he,Option.getD_some] at le
      exact Binding.decoded_word_unique hd ((encoding_antichain hd he le) ▸ he)
  exact Prod.ext same (ord.2 (congrArg k.digits same))

end Shrincs.Security
