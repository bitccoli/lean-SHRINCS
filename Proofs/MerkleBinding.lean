import Scheme.Hybrid

namespace Shrincs.Binding

variable [HashSemantics]

abbrev Hash16 (bs : Bytes) := truncate16 (evalHash bs)

/-- Both witnesses carry the actual, complete inputs to the truncated hash. -/
def Collision (a b : Bytes) := a ≠ b ∧ Hash16 a = Hash16 b

private def fold {P : Type} (advance : P → P) (left : P → Bool) (hash : P → Node → Node → Node)
    (p : P) (leaf : Node) : List Node → Node
  | [] => leaf
  | x :: xs =>
    let q := advance p
    fold advance left hash q (if left p then hash q leaf x else hash q x leaf) xs

omit [HashSemantics] in
private theorem fork {P : Type} (next : P → P) (left : P → Bool) (H : P → Node → Node → Node)
    (p a b xs ys) (diff : a ≠ b) (depth : xs.length = ys.length)
    (same : fold next left H p a xs = fold next left H p b ys) :
    ∃ q l r l' r', (l,r) ≠ (l',r') ∧ H q l r = H q l' r' := by
  induction xs generalizing p a b ys with
  | nil => cases ys <;> simp_all [fold]
  | cons x xs ih =>
    cases ys with
    | nil => simp at depth
    | cons y ys =>
      simp only [fold] at same
      cases side : left p <;> simp only [side, Bool.false_eq_true, ↓reduceIte] at same
      · by_cases join : H (next p) x a = H (next p) y b
        · exact ⟨_,_,_,_,_, fun h => diff (congrArg Prod.snd h), join⟩
        · exact ih _ _ _ _ join (by simpa using depth) same
      · by_cases join : H (next p) a x = H (next p) b y
        · exact ⟨_,_,_,_,_, fun h => diff (congrArg Prod.fst h), join⟩
        · exact ih _ _ _ _ join (by simpa using depth) same

omit [HashSemantics] in
private theorem distinct_pair (pre : Bytes) (a b x y : Node) (d : (a,b) ≠ (x,y)) :
    pre ++ (a.val ++ b.val) ≠ pre ++ (x.val ++ y.val) := by
  intro h
  have hh := List.append_cancel_left h
  obtain ⟨ha,hb⟩ := List.append_inj hh (a.property.trans x.property.symm)
  exact d (Prod.ext (Subtype.ext ha) (Subtype.ext hb))

private def up (p : Position) : Position := ⟨p.height+1,p.index >>> 1⟩
private def even (p : Position) := p.index &&& 1 == 0

private theorem sf_fold (seed p v xs) : rootFromPath evalHash seed p v xs =
    fold up even (parentHash evalHash seed) p v xs := by
  induction xs generalizing p v with
  | nil => rfl
  | cons x xs ih =>
    simp only [rootFromPath, fold, bind, up, even]
    by_cases parity : (p.index &&& 1 == 0) = true <;> simp only [parity, ↓reduceIte] <;> exact ih _ _

/-- A fork in two FXMSS openings at one wire position yields a same-address collision. -/
theorem fxmss_binding (seed p a b xs ys) (diff : a ≠ b) (depth : xs.length = ys.length)
    (same : rootFromPath evalHash seed p a xs = rootFromPath evalHash seed p b ys) :
    ∃ (q : Position) (l r l' r' : Node), let pre := paddedSeed seed ++ addressBytes q .tree
      Collision (pre ++ (l.val ++ r.val)) (pre ++ (l'.val ++ r'.val)) := by
  rw [sf_fold, sf_fold] at same
  obtain ⟨q,l,r,l',r',d,e⟩ := fork _ _ _ _ _ _ _ _ diff depth same
  exact ⟨q,l,r,l',r',distinct_pair _ _ _ _ _ d,e⟩

private def ascend (p : Nat × Nat) := (p.1+1,p.2/2)
omit [HashSemantics] in
private theorem sl_fold (H : Merkle.Branch) (h i v xs) : Merkle.climb H h i v xs =
    fold ascend (fun p => p.2%2 == 0) (fun p => H p.1 p.2) (h,i) v xs := by
  induction xs generalizing h i v with
  | nil => rfl
  | cons x xs ih =>
    simp only [Merkle.climb, fold, ascend, beq_iff_eq]
    exact ih _ _ _

/-- Applies to both XMSS and FORS with their respective address constructors. -/
theorem balanced_binding (seed pos) (role : Nat → Nat → StatelessRole) (h i a b xs ys)
    (diff : a ≠ b) (depth : xs.length = ys.length)
    (same : let H := fun j k (l r : Node) => Stateless.th seed pos (role j k) (l.val ++ r.val)
            Merkle.climb H h i a xs = Merkle.climb H h i b ys) :
    ∃ (j k : Nat) (l r l' r' : Node), let pre := paddedSeed seed ++ statelessAddressBytes pos (role j k)
      Collision (pre ++ (l.val ++ r.val)) (pre ++ (l'.val ++ r'.val)) := by
  dsimp only at same
  rw [sl_fold, sl_fold] at same
  obtain ⟨q,l,r,l',r',d,e⟩ := fork _ _ _ _ _ _ _ _ diff depth same
  exact ⟨q.1,q.2,l,r,l',r',distinct_pair _ _ _ _ _ d,e⟩

end Shrincs.Binding
