import Proofs.MerkleBinding
import Proofs.WotsC
import Proofs.SignatureCodec

namespace Shrincs.Binding

variable [HashSemantics]
open WotsC
attribute [local irreducible] evalHash

private def nibbles (bs : Bytes) := bs.flatMap fun b => [b.toNat/16,b.toNat%16]
omit [HashSemantics] in
private theorem nibbles_inj {xs ys : Bytes} (h : nibbles xs = nibbles ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [nibbles]
  | cons x xs ih =>
    cases ys with
    | nil => simp [nibbles] at h
    | cons y ys =>
      change x.toNat/16 :: x.toNat%16 :: nibbles xs = y.toNat/16 :: y.toNat%16 :: nibbles ys at h
      obtain ⟨hh,hl,ht⟩ := List.cons.inj h |>.imp_right List.cons.inj
      rw [UInt8.toNat_inj.mp (show x.toNat = y.toNat by omega), ih ht]

omit [HashSemantics] in
private theorem decoded {word : Node} {ds} (h : wotsDigits word = some ds) : nibbles word.val = ds := by
  unfold wotsDigits at h
  dsimp only at h
  split at h <;> cases h
  rfl

omit [HashSemantics] in
theorem decoded_word_unique {u v ds} (a : wotsDigits u = some ds) (b : wotsDigits v = some ds) : u = v :=
  Subtype.ext (nibbles_inj ((decoded a).trans (decoded b).symm))

theorem grind_binding (seed p) (m m' : Digest) (c c' : UInt16) (ds)
    (a : digitsAt seed p m c = some ds) (b : digitsAt seed p m' c' = some ds)
    (distinct : (m,c) ≠ (m',c')) :
    Collision (grindInput seed p m c) (grindInput seed p m' c') := by
  refine ⟨?_, Subtype.ext (nibbles_inj ((decoded a).trans (decoded b).symm))⟩
  intro eq
  unfold grindInput at eq
  obtain ⟨prefixEq, ctrEq⟩ := List.append_inj' eq (by rfl)
  have dm := List.append_cancel_left (List.append_cancel_right prefixEq)
  simp [← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow] at ctrEq
  have := c.toNat_lt
  have := c'.toNat_lt
  have cc : c.toNat = c'.toNat := by omega
  exact distinct (Prod.ext (Subtype.ext dm) (UInt16.toNat_inj.mp cc))

def chainInput (seed : Node) (p : Position) (c j : Nat) (x : Node) :=
  paddedSeed seed ++ addressBytes p (.chain c.toUInt32 j.toUInt32) ++ x.val

def chain (seed : Node) (p : Position) (c j : Nat) := chainHash evalHash seed p c.toUInt32 j.toUInt32

def ChainCollision (seed : Node) (p : Position) :=
  ∃ c j x y, Collision (chainInput seed p c j x) (chainInput seed p c j y)

/-- A preimage of the actual, earlier opening's chain value one step before its digit. -/
def Preimage (seed : Node) (p : Position) (start : Nat) (ds : List Nat) (vs : List Node) :=
  ∃ i j v x, ds[i]? = some (j+1) ∧ vs[i]? = some v ∧ chain seed p (start+i) j x = v

abbrev Step := Nat → Nat → Node → Id Node
def StepCollision (step : Step) := ∃ c j x y, x ≠ y ∧ step c j x = step c j y
def StepPreimage (step : Step) (start : Nat) (ds : List Nat) (vs : List Node) :=
  ∃ i j v x, ds[i]? = some (j+1) ∧ vs[i]? = some v ∧ step (start+i) j x = v

private theorem sf_collision {seed p} (h : StepCollision (chain seed p)) : ChainCollision seed p := by
  obtain ⟨c,j,x,y,ne,eq⟩ := h
  exact ⟨c,j,x,y,fun hb => ne (Subtype.ext (List.append_cancel_left hb)),eq⟩

omit [HashSemantics] in
private theorem merge_chain (step : Step) (c j n x y) (diff : x ≠ y)
    (eq : walk (step c) j x n = walk (step c) j y n) : StepCollision step := by
  induction n generalizing j x y with
  | zero => exact False.elim (diff eq)
  | succ n ih =>
    by_cases join : step c j x = step c j y
    · exact ⟨c,j,x,y, diff, join⟩
    · exact ih _ _ _ join eq

omit [HashSemantics] in
private theorem earlier (step : Step) (c a b v w) (less : b < a) (bound : a ≤ 15)
    (eq : walk (step c) a v (remaining a) = walk (step c) b w (remaining b)) :
    StepCollision step ∨ ∃ j x, a = j+1 ∧ step c j x = v := by
  let f := step c
  let k := a-b-1
  let x := Id.run (walk f b w k)
  let j := b+k
  have aj : a = j+1 := by dsimp [j,k]; omega
  have len : remaining b = k+(remaining a+1) := by dsimp [k,remaining]; omega
  have split := walk_add f b k (remaining a+1) w
  rw [len, split] at eq
  change walk f a v (remaining a) = walk f (j+1) (f j x) (remaining a) at eq
  rw [← aj] at eq
  by_cases join : f j x = v
  · exact Or.inr ⟨j,x,aj,join⟩
  · exact Or.inl (merge_chain _ _ _ _ _ _ (Ne.symm join) eq)

omit [HashSemantics] in
theorem descending (step : Step) (start ds es vs ws) (lv : vs.length = ds.length)
    (lw : ws.length = es.length) (bounded : ∀ a ∈ ds, a ≤ 15)
    (lower : ∃ ab ∈ ds.zip es, ab.2 < ab.1)
    (same : endpoints (step) start ds vs = endpoints (step) start es ws) :
    StepCollision step ∨ StepPreimage step start ds vs := by
  induction ds generalizing start es vs ws with
  | nil => simp at lower
  | cons a ds ih =>
    cases es with
    | nil => simp at lower
    | cons b es =>
      cases vs with
      | nil => simp at lv
      | cons v vs =>
        cases ws with
        | nil => simp at lw
        | cons w ws =>
          change _ :: endpoints (m := Id) (step) (start+1) ds vs =
                 _ :: endpoints (m := Id) (step) (start+1) es ws at same
          obtain ⟨head,tailEq⟩ := List.cons.inj same
          by_cases lt : b < a
          · rcases earlier _ _ _ _ _ _ lt (bounded a (by simp)) head with col | ⟨j,x,ha,pre⟩
            · exact Or.inl col
            · exact Or.inr ⟨0,j,v,x,by simp [ha],rfl, by simpa using pre⟩
          · obtain ⟨ab,mem,ord⟩ := lower
            simp only [List.zip_cons_cons, List.mem_cons] at mem
            have memTail := mem.resolve_left (by intro he; subst ab; exact lt ord)
            rcases ih _ _ _ _ (by simpa using lv) (by simpa using lw)
                (fun t ht => bounded t (by simp [ht])) ⟨ab,memTail,ord⟩ tailEq with col | ⟨i,j,t,x,d,vh,pre⟩
            · exact Or.inl col
            · exact Or.inr ⟨i+1,j,t,x,d,vh, by simpa [Nat.add_assoc, Nat.add_comm 1] using pre⟩

omit [HashSemantics] in
theorem equal_digits_fork (step : Step) (start ds vs ws)
    (lv : vs.length = ds.length) (lw : ws.length = ds.length) (diff : vs ≠ ws)
    (eq : WotsC.endpoints (step) start ds vs = WotsC.endpoints (step) start ds ws) :
    StepCollision step := by
  induction ds generalizing start vs ws with
  | nil => simp_all
  | cons d ds ih =>
    cases vs with
    | nil => simp at lv
    | cons v vs =>
      cases ws with
      | nil => simp at lw
      | cons w ws =>
        change _ :: WotsC.endpoints (m := Id) (step) (start+1) ds vs =
               _ :: WotsC.endpoints (m := Id) (step) (start+1) ds ws at eq
        by_cases hv : v = w
        · subst w
          exact ih _ _ _ (by simpa using lv) (by simpa using lw)
            (fun he => diff (congrArg (List.cons v) he)) (List.cons.inj eq).2
        · exact merge_chain _ _ _ _ _ _ hv (List.cons.inj eq).1

omit [HashSemantics] in
theorem tips_inj {xs ys : List Node} (eq : xs.flatMap Subtype.val = ys.flatMap Subtype.val) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := congrArg List.length eq; simp only [nodes_length, List.length_cons, List.length_nil] at this; omega
  | cons x xs ih =>
    cases ys with
    | nil => have := congrArg List.length eq; simp only [nodes_length, List.length_cons, List.length_nil] at this; omega
    | cons y ys =>
      obtain ⟨h,t⟩ := List.append_inj eq (x.property.trans y.property.symm)
      rw [show x = y from Subtype.ext h, ih t]

def tipsInput (seed : Node) (p : Position) (vs : List Node) :=
  paddedSeed seed ++ addressBytes p .wotsPk ++ vs.flatMap Subtype.val

theorem recovered_tips {seed p m c vs leaf} (ok : recover evalHash seed p m c vs = some leaf) :
    ∃ ds, digitsAt seed p m c = some ds ∧ vs.length = ds.length ∧
      Hash16 (tipsInput seed p (endpoints (chain seed p) 0 ds vs)) = leaf := by
  unfold recover at ok
  cases h : digitsAt seed p m c with
  | none => unfold digitsAt at h; simp [bind, pure, h] at ok
  | some ds =>
    refine ⟨ds,rfl,?_⟩
    unfold digitsAt at h
    simp only [bind, pure, h] at ok
    split at ok
    · cases ok
    · rename_i len
      split at ok <;> cases ok
      rename_i payload hp
      have he := sized_read (n := Params.chainBytes) (x := payload) (by rw [hp]; rfl)
      constructor
      · simpa using len
      · change Hash16 (_ ++ _) = Hash16 (_ ++ payload.val)
        rw [he]
        rfl

/-- Two distinct digest/counter inputs accepted at the same WOTS+C leaf. The
    first opening supplies the targets for the preimage alternative. -/
theorem wots_binding (seed p m m' c c' vs ws leaf)
    (a : recover evalHash seed p m c vs = some leaf) (b : recover evalHash seed p m' c' ws = some leaf)
    (distinct : (m,c) ≠ (m',c')) :
    Collision (grindInput seed p m c) (grindInput seed p m' c') ∨
    (∃ xs ys, Collision (tipsInput seed p xs) (tipsInput seed p ys)) ∨
    ChainCollision seed p ∨ ∃ ds, digitsAt seed p m c = some ds ∧ Preimage seed p 0 ds vs := by
  classical
  obtain ⟨ds,hd,lv,ha⟩ := recovered_tips a
  obtain ⟨es,he,lw,hb⟩ := recovered_tips b
  by_cases digitEq : ds = es
  · exact Or.inl (grind_binding _ _ _ _ _ _ _ hd (digitEq ▸ he) distinct)
  let left := endpoints (chain seed p) 0 ds vs
  let right := endpoints (chain seed p) 0 es ws
  by_cases tipEq : left = right
  · have lower : ∃ ab ∈ ds.zip es, ab.2 < ab.1 := by
      apply Classical.byContradiction
      intro no
      exact digitEq (encoding_antichain hd he (fun ab mem => Nat.le_of_not_gt (fun lt => no ⟨ab,mem,lt⟩)))
    rcases descending (chain seed p) _ _ _ _ _ lv lw (digit_facts hd).2.2 lower tipEq with col | pre
    · exact Or.inr (Or.inr (Or.inl (sf_collision col)))
    · exact Or.inr (Or.inr (Or.inr ⟨ds,hd,pre⟩))
  · exact Or.inr (Or.inl ⟨left,right,fun h => tipEq (tips_inj (List.append_cancel_left h)),ha.trans hb.symm⟩)

/-- Same digest and counter with different chain values. A merger must occur
    inside a chain or in the final compression of the 32 tips. -/
theorem same_input_binding (seed p m c vs ws leaf) (diff : vs ≠ ws)
    (a : WotsC.recover evalHash seed p m c vs = some leaf)
    (b : WotsC.recover evalHash seed p m c ws = some leaf) :
    (∃ xs ys, Collision (tipsInput seed p xs) (tipsInput seed p ys)) ∨ ChainCollision seed p := by
  obtain ⟨ds,hd,lv,ha⟩ := recovered_tips a
  obtain ⟨es,he,lw,hb⟩ := recovered_tips b
  have h := Option.some.inj (hd.symm.trans he)
  subst es
  by_cases eq : WotsC.endpoints (chain seed p) 0 ds vs = WotsC.endpoints (chain seed p) 0 ds ws
  · exact Or.inr (sf_collision (equal_digits_fork (chain seed p) _ _ _ _ lv lw diff eq))
  · exact Or.inl ⟨_,_,fun h => eq (tips_inj (List.append_cancel_left h)),ha.trans hb.symm⟩

end Shrincs.Binding
