import Proofs.PriorDrawFiber
import Proofs.JointStopReduction

namespace Shrincs.Security.ROM.FirstHidden
open DigestSpace Grinding

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- A draw that collides with another tape prefix, a secret word, or one of
    the fixed padding words needed by the draw coupling. -/
def badDrawAt (e : Fin (2^384)) (idx : Nat) (ds : List Digest) : Bool :=
  match ds[idx]? with
  | none => false
  | some d => badDrawBool e (ds.eraseIdx idx) d

private theorem eraseIdx_insertAt (idx : Nat) (d : Digest) (rest : List Digest)
    (hidx : idx ≤ rest.length) :
    (insertAt idx d rest).eraseIdx idx = rest := by
  induction idx generalizing rest with
  | zero => cases rest <;> rfl
  | succ j ih =>
      cases rest with
      | nil => simp at hidx
      | cons x xs =>
          simp only [insertAt, List.eraseIdx_cons_succ]
          rw [ih xs (by simp at hidx; omega)]

private theorem getElem_insertAt (idx : Nat) (d : Digest) (rest : List Digest)
    (hidx : idx ≤ rest.length) :
    (insertAt idx d rest)[idx]? = some d := by
  induction idx generalizing rest with
  | zero => cases rest <;> rfl
  | succ j ih =>
      cases rest with
      | nil => simp at hidx
      | cons x xs =>
          simp only [insertAt, List.getElem?_cons_succ]
          exact ih xs (by simp at hidx; omega)

theorem badDrawAt_insertAt (e : Fin (2^384)) (idx : Nat)
    (d : Digest) (rest : List Digest) (hidx : idx ≤ rest.length) :
    badDrawAt e idx (insertAt idx d rest) = badDrawBool e rest d := by
  simp only [badDrawAt, getElem_insertAt idx d rest hidx,
    eraseIdx_insertAt idx d rest hidx]

private theorem draws_length {q : Nat} {ds : List Digest}
    (h : ds ∈ draws domain q) : ds.length = q := by
  induction q generalizing ds with
  | zero => simp [draws] at h; subst h; rfl
  | succ n ih =>
      change ds ∈ domain.flatMap (fun d => (draws domain n).map (d :: ·)) at h
      obtain ⟨d, _, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨rest, hr, rfl⟩ := List.mem_map.mp hm
      simp [ih hr]

/-- All bad draw coordinates together cost at most `q(q+9)/2^128` in the
    uniform ideal tape ensemble. -/
theorem badDrawTape_bound (e : Fin (2^384)) (q : Nat) :
    (draws domain q).countP (fun ds =>
      (List.range q).any (fun idx => badDrawAt e idx ds)) * domain.length ≤
      domain.length^q * (q * ((q - 1 + 10) * 2^128)) := by
  have hsum := countP_any_indexed (draws domain q) (List.range q) (badDrawAt e)
  have hcoord : ∀ idx ∈ List.range q,
      (draws domain q).countP (badDrawAt e idx) * domain.length ≤
        domain.length^q * ((q - 1 + 10) * 2^128) := by
    intro idx hmem
    have hi : idx < q := List.mem_range.mp hmem
    have fiber := draws_countP_of_fiber_bound domain q idx
      ((q - 1 + 10) * 2^128) hi (badDrawAt e idx) (by
        intro rest hrest
        have len : rest.length = q - 1 := draws_length hrest
        have le : idx ≤ rest.length := by omega
        have heq : domain.countP (fun d => badDrawAt e idx (insertAt idx d rest)) =
            domain.countP (badDrawBool e rest) := by
          apply List.countP_congr
          intro d _
          rw [badDrawAt_insertAt e idx d rest le]
        rw [heq, ← len]
        exact countP_badDraw_le e rest
      )
    have scaled := Nat.mul_le_mul_right domain.length fiber
    have hpow : domain.length^(q - 1) * domain.length = domain.length^q := by
      cases q with
      | zero => omega
      | succ n => exact (Nat.pow_succ domain.length n).symm
    calc
      _ ≤ (domain.length^(q - 1) * ((q - 1 + 10) * 2^128)) * domain.length := scaled
      _ = (domain.length^(q - 1) * domain.length) * ((q - 1 + 10) * 2^128) := by
        rw [Nat.mul_right_comm]
      _ = domain.length^q * ((q - 1 + 10) * 2^128) := by rw [hpow]
  have hmul : ∀ (xs : List Nat) (M : Nat),
      (∀ idx ∈ xs, (draws domain q).countP (badDrawAt e idx) * domain.length ≤ M) →
      (xs.map fun idx => (draws domain q).countP (badDrawAt e idx)).sum * domain.length ≤
        xs.length * M := by
    intro xs M hM
    induction xs with
    | nil => simp
    | cons idx rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul]
        have h1 := hM idx List.mem_cons_self
        have h2 := ih (fun j hj => hM j (List.mem_cons_of_mem _ hj))
        omega
  have htotal := hmul (List.range q)
    (domain.length^q * ((q - 1 + 10) * 2^128)) hcoord
  rw [List.length_range] at htotal
  calc
    _ ≤ ((List.range q).map fun idx => (draws domain q).countP (badDrawAt e idx)).sum * domain.length :=
      Nat.mul_le_mul_right domain.length hsum
    _ ≤ q * (domain.length^q * ((q - 1 + 10) * 2^128)) := htotal
    _ = domain.length^q * (q * ((q - 1 + 10) * 2^128)) := by
      rw [Nat.mul_left_comm]

/-- The bad-draw allowance over keys, adversary coins, and all ideal tapes. -/
theorem badDrawJoint_bound (coins q : Nat) :
    (jointWorlds coins q).countP (fun w =>
      (List.range q).any (fun idx => badDrawAt w.1 idx w.2.2)) * domain.length ≤
      total coins q * (q * ((q - 1 + 10) * 2^128)) := by
  apply countP_jointWorlds_of_draws_bound
  intro e r
  exact badDrawTape_bound e q

private theorem goodDraw_of_cons_false (e : Fin (2^384))
    (head x : Digest) (rest : List Digest)
    (h : badDrawBool e (head :: rest) x = false) :
    badDrawBool e rest x = false := by
  unfold badDrawBool at h ⊢
  by_cases hm : truncate16 x ∈ badDrawTargets e rest
  · have hm' : truncate16 x ∈ badDrawTargets e (head :: rest) := by
      simpa [badDrawTargets] using Or.inr hm
    simp [hm'] at h
  · simp [hm]

/-- Excluding every coordinate's bad-draw event implies that the tape has
    pairwise distinct 128-bit prefixes and contains no zero prefix. -/
theorem goodPriorTape_of_no_bad_draw (e : Fin (2^384)) :
    ∀ (ds : List Digest),
      goodSeedConst (seedNode (splitSeed e).2.2) →
      (∀ idx < ds.length, badDrawAt e idx ds = false) →
      goodPriorTape e ds
  | [], hseed, _ => ⟨hseed, rfl, by simp⟩
  | d :: rest, hseed, hall => by
      have hhead : badDrawBool e rest d = false := by
        simpa [badDrawAt] using hall 0 (by simp)
      have htail : ∀ idx < rest.length, badDrawAt e idx rest = false := by
        intro idx hi
        have h := hall (idx + 1) (by simp; omega)
        simp only [badDrawAt, List.getElem?_cons_succ,
          List.eraseIdx_cons_succ] at h
        cases hget : rest[idx]? with
        | none => simp [badDrawAt, hget]
        | some x =>
            simp only [hget] at h
            simp only [badDrawAt, hget]
            exact goodDraw_of_cons_false e d x (rest.eraseIdx idx) h
      obtain ⟨_, hdist, hzeroRest⟩ := goodPriorTape_of_no_bad_draw e rest hseed htail
      have hnotRest := not_mem_rest_of_goodDraw hhead
      have hzeroD : truncate16 d ≠ (⟨List.replicate 16 0, by decide⟩ : Node) := by
        intro hz
        have hm : truncate16 d ∈ badDrawTargets e rest := by
          rw [hz]
          simp only [badDrawTargets, List.mem_append, List.mem_cons]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        simp [badDrawBool, hm] at hhead
      refine ⟨hseed, ?_, ?_⟩
      · exact tapeTruncDistinct_cons.mpr ⟨hnotRest, hdist⟩
      · simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨Ne.symm hzeroD, hzeroRest⟩

/-- The Boolean union event used in `badDrawTape_bound` is exactly the
    exception needed to establish `goodPriorTape` on a length-`q` tape. -/
theorem goodPriorTape_of_badDrawEvent_false
    (e : Fin (2^384)) (q : Nat) (ds : List Digest)
    (hlen : ds.length = q)
    (hseed : goodSeedConst (seedNode (splitSeed e).2.2))
    (hbad : (List.range q).any (fun idx => badDrawAt e idx ds) = false) :
    goodPriorTape e ds := by
  apply goodPriorTape_of_no_bad_draw e ds hseed
  intro idx hi
  have hmem : idx ∈ List.range q := List.mem_range.mpr (hlen ▸ hi)
  have h := List.any_eq_false.mp hbad idx hmem
  exact Bool.eq_false_iff.mpr h

end Shrincs.Security.ROM.FirstHidden
