import Proofs.FutureChunkWitness
import Proofs.FiberSplit
import Proofs.WinningSeedQueries
import Statements.StoppedClassical

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace Grinding

set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

private theorem draws_member_length (D : List α) (q : Nat)
    {xs : List α} (member : xs ∈ draws D q) : xs.length = q := by
  induction q generalizing xs with
  | zero =>
      simp [draws] at member
      subst xs
      rfl
  | succ j ih =>
      change xs ∈ D.flatMap (fun d => (draws D j).map (d :: ·)) at member
      obtain ⟨head,_,hmap⟩ := List.mem_flatMap.mp member
      obtain ⟨tail,tailMem,rfl⟩ := List.mem_map.mp hmap
      simp [ih tailMem]

private theorem insertAt_self (i : Nat) (x : α) (rest : List α)
    (hi : i ≤ rest.length) : (insertAt i x rest)[i]? = some x := by
  induction rest generalizing i with
  | nil =>
      have iz : i = 0 := by simp at hi; omega
      subst iz
      rfl
  | cons head tail ih =>
      cases i with
      | zero => rfl
      | succ j =>
          change (insertAt j x tail)[j]? = some x
          exact ih j (by simpa using hi)

/-- The future-draw anticipation event at one concrete tape coordinate. -/
def futureDrawMatch (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n) (idx : Nat)
    (ds : List Digest) : Bool :=
  (ds[idx]?).any fun d =>
    (beforeFreshDraw (gameBeforeIssued l b A e r) ⟨[],ds⟩ idx).any fun pref =>
      decide (truncate16 d ∈ alignedPayloadChunks pref.trace)

/-- One slot's future-draw event is bounded over every length-`q` ideal
    tape, without conditioning the experiment on a later winning response. -/
theorem winning_future_draw_slot_count
    (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n) (q idx : Nat)
    (within : idx < q) :
    (draws domain q).countP (fun ds =>
      won l b A e r ds && futureDrawMatch l b A e r idx ds) *
        2^128 ≤ domain.length^q * (4 * b.hash) := by
  let P : List Digest → Bool := fun ds =>
    won l b A e r ds && futureDrawMatch l b A e r idx ds
  have perFiber : ∀ rest ∈ draws domain (q - 1),
      domain.countP (fun d => P (insertAt idx d rest)) ≤
        4 * b.hash * 2^128 := by
    intro rest restMem
    have restLen : rest.length = q - 1 :=
      draws_member_length domain (q - 1) restMem
    have idxLe : idx ≤ rest.length := by omega
    by_cases existsWin : ∃ d ∈ domain,
        won l b A e r (insertAt idx d rest) = true
    · obtain ⟨base,baseMem,win⟩ := existsWin
      let ds0 := insertAt idx base rest
      have dsLen : ds0.length = q := by
        rw [insertAt_length,restLen]
        omega
      have idxIn : idx < ds0.length := by omega
      obtain ⟨pk,t,x,tr,last,run⟩ := winning_sample_exists win
      have bound := winning_future_draw_fiber_le_budget idx idxIn run win
      have same (d : Digest) : ds0.set idx d = insertAt idx d rest :=
        insertAt_set idx base d rest idxLe
      have eventEq (d : Digest) :
          futureDrawMatch l b A e r idx (insertAt idx d rest) =
            (beforeFreshDraw (gameBeforeIssued l b A e r)
              ⟨[],ds0.set idx d⟩ idx).any fun pref =>
                decide (truncate16 d ∈ alignedPayloadChunks pref.trace) := by
        simp only [futureDrawMatch,insertAt_self idx d rest idxLe,
          Option.any_some,same]
      have sub : domain.countP (fun d => P (insertAt idx d rest)) ≤
          domain.countP (fun d =>
            (beforeFreshDraw (gameBeforeIssued l b A e r)
              ⟨[],ds0.set idx d⟩ idx).any fun pref =>
                decide (truncate16 d ∈ alignedPayloadChunks pref.trace)) := by
        apply List.countP_mono_left
        intro d _ yes
        have h := (Bool.and_eq_true_iff.mp yes).2
        simpa only [eventEq d] using h
      exact Nat.le_trans sub bound
    · have zero : domain.countP (fun d => P (insertAt idx d rest)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro d mem yes
        have win : won l b A e r (insertAt idx d rest) = true :=
          (Bool.and_eq_true_iff.mp yes).1
        exact (existsWin ⟨d,mem,win⟩).elim
      rw [zero]
      exact Nat.zero_le _
  have tapes := draws_countP_of_fiber_bound domain q idx
    (4 * b.hash * 2^128) within P perFiber
  have pow : domain.length^q = domain.length^(q-1) * domain.length := by
    cases q with
    | zero => omega
    | succ j => simp only [Nat.add_sub_cancel,Nat.pow_succ]
  rw [domain_length] at tapes pow ⊢
  calc
    (draws domain q).countP P * 2^128 ≤
        ((2^256)^(q-1) * (4 * b.hash * 2^128)) * 2^128 :=
      Nat.mul_le_mul_right _ tapes
    _ = (2^256)^q * (4 * b.hash) := by
      rw [pow]
      have bits : (2:Nat)^128 * 2^128 = 2^256 := by decide
      simp only [Nat.mul_assoc,bits]
      ac_rfl

/-- Unioning all `q` possible fresh-draw coordinates gives the exact
    cost-weighted anticipation allowance for one fixed key and coin tape. -/
theorem winning_future_draw_any_slot_count
    (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n) (q : Nat) :
    (draws domain q).countP (fun ds =>
      won l b A e r ds &&
      (List.range q).any (fun idx => futureDrawMatch l b A e r idx ds)) *
        2^128 ≤ domain.length^q * (q * (4 * b.hash)) := by
  let P : Nat → List Digest → Bool := fun idx ds =>
    won l b A e r ds && futureDrawMatch l b A e r idx ds
  have disj (ds : List Digest) :
      (won l b A e r ds &&
        (List.range q).any (fun idx => futureDrawMatch l b A e r idx ds)) =
      (List.range q).any (fun idx => P idx ds) := by
    cases h : won l b A e r ds <;> simp [P,h]
  have union := countP_any_indexed (draws domain q) (List.range q) P
  simp only [← disj] at union
  have term (idx : Nat) (mem : idx ∈ List.range q) :
      (draws domain q).countP (P idx) * 2^128 ≤
        domain.length^q * (4 * b.hash) :=
    winning_future_draw_slot_count l b A e r q idx (List.mem_range.mp mem)
  have sumBound (idxs : List Nat)
      (subset : idxs ⊆ List.range q) :
      ((idxs.map fun idx => (draws domain q).countP (P idx)).sum) * 2^128 ≤
        idxs.length * (domain.length^q * (4 * b.hash)) := by
    induction idxs with
    | nil => simp
    | cons idx rest ih =>
        have head := term idx (subset List.mem_cons_self)
        have tail := ih (fun i mem => subset (List.mem_cons_of_mem _ mem))
        change (List.countP (P idx) (draws domain q) +
            (rest.map fun j => (draws domain q).countP (P j)).sum) * 2^128 ≤
          (rest.length + 1) * (domain.length^q * (4 * b.hash))
        calc
          _ = List.countP (P idx) (draws domain q) * 2^128 +
              (rest.map fun j => (draws domain q).countP (P j)).sum * 2^128 :=
            Nat.add_mul ..
          _ ≤ domain.length^q * (4 * b.hash) +
              rest.length * (domain.length^q * (4 * b.hash)) :=
            Nat.add_le_add head tail
          _ = (rest.length + 1) * (domain.length^q * (4 * b.hash)) := by
            rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have all := sumBound (List.range q) (fun _ h => h)
  rw [List.length_range] at all
  have scaled := Nat.mul_le_mul_right (2^128) union
  calc
    _ ≤ ((List.range q).map fun idx =>
          (draws domain q).countP (P idx)).sum * 2^128 := scaled
    _ ≤ q * (domain.length^q * (4 * b.hash)) := all
    _ = domain.length^q * (q * (4 * b.hash)) := by ac_rfl

/-- Numerator form used by the residual profile statements. -/
theorem winning_future_draw_any_slot_numerator
    (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n) (q : Nat) :
    (draws domain q).countP (fun ds =>
      won l b A e r ds &&
      (List.range q).any (fun idx => futureDrawMatch l b A e r idx ds)) *
        domain.length ≤ domain.length^q * (q * 4 * b.hash * 2^128) := by
  have bound := winning_future_draw_any_slot_count l b A e r q
  have scaled := Nat.mul_le_mul_right (2^128) bound
  rw [domain_length] at scaled ⊢
  have bits : (2:Nat)^128 * 2^128 = 2^256 := by decide
  calc
    _ = ((draws domain q).countP (fun ds =>
        won l b A e r ds &&
        (List.range q).any (fun idx => futureDrawMatch l b A e r idx ds)) *
          2^128) * 2^128 := by rw [Nat.mul_assoc,bits]
    _ ≤ ((2^256)^q * (q * (4 * b.hash))) * 2^128 := scaled
    _ = (2^256)^q * (q * 4 * b.hash * 2^128) := by ac_rfl

/-- The future-draw event's numerator bound on the full Bitcoin key, coin,
    and oracle-tape ensemble. This is an event bound; the still-open source
    classifier must show which fresh residuals imply this event. -/
theorem winning_future_draw_joint_numerator
    (l : Layout) (b : Budget) (A : Adversary n) (q : Nat) :
    (jointWorlds n q).countP (fun w =>
      won l b A w.1 w.2.1 w.2.2 &&
      (List.range q).any (fun idx =>
        futureDrawMatch l b A w.1 w.2.1 idx w.2.2)) *
        domain.length ≤ total n q * (q * 4 * b.hash * 2^128) := by
  let f : Coins n → Nat := fun er =>
    (draws domain q).countP (fun ds =>
      won l b A er.1 er.2 ds &&
      (List.range q).any (fun idx =>
        futureDrawMatch l b A er.1 er.2 idx ds))
  have point (er : Coins n) :
      f er * domain.length ≤
        domain.length^q * (q * 4 * b.hash * 2^128) :=
    winning_future_draw_any_slot_numerator l b A er.1 er.2 q
  have summed (xs : List (Coins n)) :
      (xs.map f).sum * domain.length ≤
        xs.length * (domain.length^q * (q * 4 * b.hash * 2^128)) := by
    induction xs with
    | nil => simp
    | cons er rest ih =>
        change (f er + (rest.map f).sum) * domain.length ≤
          (rest.length + 1) * (domain.length^q *
            (q * 4 * b.hash * 2^128))
        calc
          _ = f er * domain.length + (rest.map f).sum * domain.length :=
            Nat.add_mul ..
          _ ≤ domain.length^q * (q * 4 * b.hash * 2^128) +
              rest.length * (domain.length^q * (q * 4 * b.hash * 2^128)) :=
            Nat.add_le_add (point er) ih
          _ = (rest.length + 1) * (domain.length^q *
              (q * 4 * b.hash * 2^128)) := by
            rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have count : (jointWorlds n q).countP (fun w =>
      won l b A w.1 w.2.1 w.2.2 &&
      (List.range q).any (fun idx =>
        futureDrawMatch l b A w.1 w.2.1 idx w.2.2)) =
      ((tapes n).map f).sum := by
    simp only [jointWorlds,experiments,List.countP_map,
      List.countP_flatMap,Function.comp_def,f]
  rw [count]
  have bound := summed (tapes n)
  rw [sample_count] at bound
  change ((tapes n).map f).sum * domain.length ≤
    (samples n * domain.length^q) * (q * 4 * b.hash * 2^128)
  simpa only [Nat.mul_assoc,total] using bound

theorem winning_profile_future_draw_joint_numerator
    (shape : TreeShape) (use : Profiles.Usage)
    (A : Adversary n) (q : Nat) :
    (jointWorlds n q).countP (fun w =>
      won (Profiles.layout shape) (Profiles.budget use) A w.1 w.2.1 w.2.2 &&
      (List.range q).any (fun idx =>
        futureDrawMatch (Profiles.layout shape) (Profiles.budget use)
          A w.1 w.2.1 idx w.2.2)) *
        domain.length ≤ total n q * (q * 262144 * 2^128) := by
  have bound := winning_future_draw_joint_numerator
    (Profiles.layout shape) (Profiles.budget use) A q
  have budget : 4 * (Profiles.budget use).hash = 262144 := by
    cases use <;> decide
  simpa only [budget,Nat.mul_assoc] using bound

end Shrincs.Security.ROM.FirstHidden
