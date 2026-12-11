import Proofs.ForgeryBound

namespace Shrincs.Security
attribute [local irreducible] samples tapes

def indices (b : Budget) : Risk → List (Nat × Nat)
  | .target => (List.range 256).map (·,0)
  | .collision | .chains =>
      (List.range 256).flatMap fun i => (List.range (256*(b.stateful+b.stateless))).map (i,·)
  | .statefulDigest | .forestCoverage => [(0,0)]

def multiplicity (b : Budget) : Risk → Nat
  | .target => 256
  | .collision | .chains => 256*(256*(b.stateful+b.stateless))
  | .statefulDigest | .forestCoverage => 1

theorem indices_length (b i) : (indices b i).length = multiplicity b i := by
  have grid (n m : Nat) : ((List.range n).flatMap fun k => (List.range m).map (k,·)).length = n*m := by
    simp [List.length_flatMap,List.map_const']
  cases i
  · exact (List.length_map ..).trans List.length_range
  · exact grid ..
  · exact grid ..
  · rfl
  · rfl

def indexedWitness (pk : StatefulPublicKey) (t : Transcript) (x : Triple) (o : Opening)
    (i : Risk) (atPair : Nat × Nat) :=
  witnessOn pk t x o ((o.tree.eval pk.seed).calls[atPair.1]?).toList
    ((book pk t)[atPair.2]?).toList i

noncomputable def indexedEvent (b : Budget) (i : Risk) (atPair : Nat × Nat) (k : StatefulSecretKey)
    (t : Transcript) (x : Triple) : Bool := by
  classical
  exact within b k.publicKey t x && match opening k.publicKey x with
    | none => false
    | some o => decide (indexedWitness k.publicKey t x o i atPair)

private theorem single_index {xs : List α} {x N} (mem : x ∈ xs) (lim : xs.length ≤ N) :
    ∃ i < N, x ∈ xs[i]?.toList := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  exact ⟨i,by omega,by simp [List.getElem?_eq_getElem hi]⟩

private theorem pair_mem {i j n : Nat} (hi : i < 256) (hj : j < n) :
    (i,j) ∈ (List.range 256).flatMap (fun k => (List.range n).map (k,·)) :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩

private theorem localize {pk t x o b risk} (h : witness pk t x o risk)
    (candidate : (o.tree.eval pk.seed).calls.length ≤ 256)
    (logged : (book pk t).length ≤ 256*(b.stateful+b.stateless)) :
    ∃ ij ∈ indices b risk, indexedWitness pk t x o risk ij := by
  cases risk with
  | target =>
    obtain ⟨c,hit,exposed,newInput⟩ := h
    obtain ⟨i,hi,mem⟩ := single_index hit candidate
    exact ⟨(i,0),List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,c,mem,exposed,newInput⟩
  | collision =>
    obtain ⟨c,hc,r,hr,col⟩ := h
    obtain ⟨i,hi,mc⟩ := single_index hc candidate
    obtain ⟨j,hj,mr⟩ := single_index hr logged
    exact ⟨(i,j),pair_mem hi hj,c,mc,r,mr,col⟩
  | chains =>
    obtain ⟨k,w,vs,z,ws,hc,hr,ne,eq⟩ := h
    obtain ⟨i,hi,mc⟩ := single_index hc candidate
    obtain ⟨j,hj,mr⟩ := single_index hr logged
    exact ⟨(i,j),pair_mem hi hj,k,w,vs,z,ws,mc,mr,ne,eq⟩
  | statefulDigest => exact ⟨_,List.mem_cons_self,h⟩
  | forestCoverage => exact ⟨_,List.mem_cons_self,h⟩

private theorem count_split (xs : List α) (p q : α → Bool) :
    xs.countP p ≤ xs.countP q + xs.countP (fun x => p x && !q x) := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases hp : p x <;> cases hq : q x <;> simp [hp,hq] <;> omega

private theorem finite_union (xs : List α) (ids : List β) (p : α → Bool) (q : β → α → Bool)
    (h : ∀ x, p x → ∃ i ∈ ids, q i x = true) :
    xs.countP p ≤ (ids.map (fun i => xs.countP (q i))).sum := by
  induction ids generalizing p with
  | nil =>
    have no : ∀ x ∈ xs, p x = false := by intro x _; cases hp : p x <;> simp_all
    simpa using no
  | cons i ids ih =>
    have tail := ih (fun x => p x && !q i x) (by
      intro x hx
      obtain ⟨j,hj,ok⟩ := h x (Bool.and_eq_true_iff.mp hx).1
      refine ⟨j,(List.mem_cons.mp hj).resolve_left ?_,ok⟩
      intro eq; subst j; simp [ok] at hx)
    simp only [List.map_cons,List.sum_cons]
    exact Nat.le_trans (count_split xs p (q i)) (Nat.add_le_add_left tail _)

private theorem uniform_sum (ids : List α) (f : α → Nat) (scale cap : Nat)
    (h : ∀ i ∈ ids, f i * scale ≤ cap) : (ids.map f).sum * scale ≤ ids.length * cap := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_mul]
    have hd := h i List.mem_cons_self
    have tl := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    omega

/-- Bounds for one fixed candidate call, one fixed candidate/log pair, or the
    whole digest event. The indices are fixed before sampling the key and coins. -/
def IndexedAssumptions (l : Layout) (b : Budget) (A : Adversary coins) (H : HashBounds) :=
  ∀ risk ij, ij ∈ indices b risk →
    countRuns l b A (indexedEvent b risk ij) * H.scale ≤ samples coins * H.losses b risk

def amplified (H : HashBounds) : HashBounds :=
  { H with losses := fun b i => multiplicity b i * H.losses b i }

theorem indexed_assumptions_suffice (l : Layout) (b : Budget) (A : Adversary coins)
    (H : HashBounds) (h : IndexedAssumptions l b A H) : HashAssumptions l b A (amplified H) := by
  intro i
  let single := fun ij (e,r) => trial l b A (indexedEvent b i ij) e r
  have cover := finite_union (tapes coins) (indices b i)
    (fun (e,r) => trial l b A (hashEvent b i) e r) single (by
      intro ⟨e,r⟩ ok
      unfold single trial at *
      cases hr : play l b A e r with
      | none => simp [hr] at ok
      | some pair =>
        obtain ⟨t,x⟩ := pair
        simp only [hr,hashEvent,Bool.and_eq_true] at ok
        obtain ⟨charged,bad⟩ := ok
        cases ho : opening (keyFromTape l e).publicKey x with
        | none => simp [ho] at bad
        | some o =>
          simp only [ho,decide_eq_true_eq] at bad
          have nc := opening_gates ho
          have nc' : (o.tree.eval (keyFromTape l e).publicKey.seed).calls.length ≤ 256 := by split at nc <;> omega
          obtain ⟨ij,mem,ev⟩ := localize bad nc' (book_budget hr charged)
          exact ⟨ij,mem,by simp [hr,indexedEvent,charged,ho,ev]⟩)
  have cap := uniform_sum (indices b i) (fun ij => (tapes coins).countP (single ij))
    H.scale (samples coins * H.losses b i) (h i)
  change _ * H.scale ≤ samples coins * (multiplicity b i * H.losses b i)
  exact Nat.le_trans (Nat.mul_le_mul_right _ cover)
    (by rw [indices_length,Nat.mul_left_comm] at cap; exact cap)

/-- Explicit union losses for a fixed-index primitive estimate and a per-path signing budget. -/
theorem indexed_forgery_bound (l : Layout) (b : Budget) (A : Adversary coins)
    (H : HashBounds) (h : IndexedAssumptions l b A H) :
    winsCount l b A * H.scale ≤ samples coins *
      (256 * H.losses b .target + 65536*(b.stateful+b.stateless) *
        (H.losses b .collision + H.losses b .chains) +
        H.losses b .statefulDigest + H.losses b .forestCoverage) := by
  have result := mixed_forgery_bound l b A (amplified H) (indexed_assumptions_suffice l b A H h)
  simpa [totalLoss,amplified,multiplicity,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc] using result

end Shrincs.Security
