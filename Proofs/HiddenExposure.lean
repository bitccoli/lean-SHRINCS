import Proofs.HiddenMass
import Proofs.ROMBound

namespace Shrincs.Security.ROM.FirstHidden
open Shared Grinding
set_option exponentiation.threshold 512
attribute [local irreducible] game DigestSpace.domain draws

/-- At a public query record all still-hidden cache keys, before answering.
    Keep all public queries on the shared run, including after a first hit. -/
structure Opportunity where
  asked : Bytes
  sealed : List Bytes

def opportunities (release : Disclosure) : Query α → Table → Trace → List Opportunity
  | .done _,_,_ => []
  | .ask role a next,s,past =>
    let rest := match s.answer a with
      | none => []
      | some (d,u) => opportunities release (next d) u (⟨role,a,d⟩::past)
    if ordinary role then
      ⟨a,(s.answers.map Prod.fst).filter (fun k => !visible release past k)⟩ :: rest
    else rest

def namesHidden (x : Opportunity) := x.sealed.contains x.asked

private theorem cached (s : List (Bytes × Digest)) (a : Bytes) :
    (s.lookup a).isSome = decide (a ∈ s.map Prod.fst) := by
  induction s with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨k,d⟩ := row
    by_cases eq : a = k
    · subst k; simp
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,eq,ih]

theorem hit_has_opportunity (release) (p : Query α) (s past) :
    isHit (stopped true release p s past) = true →
      (opportunities release p s past).any namesHidden = true := by
  rw [agreement]
  induction p generalizing s past with
  | done => simp [stopped,isHit]
  | ask role a next ih =>
    by_cases hit : hidden release past s role a = true
    · simp only [hidden,Bool.and_eq_true,Bool.not_eq_true',cached,decide_eq_true_eq] at hit
      simp [opportunities,hit.1.1,namesHidden,hit.1.2,hit.2]
    · simp only [stopped,hit,Bool.false_and,Bool.false_eq_true,ite_false]
      cases ans : s.answer a with
      | none => simp [isHit]
      | some v =>
        intro h
        have tail := ih v.1 v.2 _ h
        cases hr : ordinary role <;> simp [opportunities,hr,ans,tail]

/-- Group by the public guess. A group's maximum is over *all* possible
    hidden operands, irrespective of which operand was actually guessed. -/
structure Group where
  asked : Bytes
  sets : List (List Bytes)

def place (x : Opportunity) : List Group → List Group
  | [] => [⟨x.asked,[x.sealed]⟩]
  | g::gs => if g.asked = x.asked then {g with sets := x.sealed::g.sets}::gs else g::place x gs

def groups (rows : List Opportunity) := rows.foldr place []
def occupancy (sets : List (List Bytes)) (k : Bytes) := sets.countP (·.contains k)
def peak (sets : List (List Bytes)) :=
  (sets.flatten.map (occupancy sets)).foldr max 0

theorem occupancy_le_peak (sets k) : occupancy sets k ≤ peak sets := by
  by_cases mem : k ∈ sets.flatten
  · have bound (xs : List Nat) (x : Nat) (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
      induction xs with
      | nil => contradiction
      | cons y ys ih =>
        rcases List.mem_cons.mp h with rfl | hit
        · exact Nat.le_max_left ..
        · exact Nat.le_trans (ih hit) (Nat.le_max_right ..)
    exact bound _ _ (List.mem_map_of_mem mem)
  · have no : occupancy sets k = 0 := by
      apply List.countP_eq_zero.mpr
      intro xs hx
      simpa using (fun h => mem (List.mem_flatten.mpr ⟨xs,hx,h⟩) : k ∉ xs)
    simp [no]

private def weight (gs : List Group) := (gs.map (fun g => occupancy g.sets g.asked)).sum

private theorem placed (row gs) :
    weight (place row gs) = (if namesHidden row then 1 else 0) + weight gs := by
  induction gs with
  | nil => simp [place,weight,occupancy,namesHidden,List.countP_cons]
  | cons g gs ih =>
    by_cases same : g.asked = row.asked
    · simp [place,same,weight,occupancy,namesHidden,List.countP_cons]; split <;> omega
    · simp only [place,same,ite_false,weight,List.map_cons,List.sum_cons] at *
      rw [ih]; omega

theorem rows_bound (rows : List Opportunity) :
    rows.countP namesHidden ≤ ((groups rows).map (fun g => peak g.sets)).sum := by
  have eq : rows.countP namesHidden = weight (groups rows) := by
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      change _ = weight (place r (groups rs))
      rw [placed,List.countP_cons,ih]; split <;> omega
  rw [eq]
  generalize groups rows = gs
  induction gs with
  | nil => exact Nat.le_refl 0
  | cons g gs ih => exact Nat.add_le_add (occupancy_le_peak ..) ih

/-- Union bound over opportunities on an arbitrary finite collection of
    joint entropy, coin and oracle tapes. Correlated survivors stay together. -/
theorem exposure_bound (worlds : List α) (rows : α → List Opportunity) (hit : α → Bool)
    (witness : ∀ w ∈ worlds, hit w = true → (rows w).any namesHidden = true) :
    worlds.countP hit ≤ ((groups (worlds.flatMap rows)).map (fun g => peak g.sets)).sum := by
  apply Nat.le_trans _ (rows_bound _)
  induction worlds with
  | nil => simp
  | cons w ws ih =>
    have tail := ih (fun v hv => witness v (List.mem_cons_of_mem _ hv))
    have here := witness w List.mem_cons_self
    simp only [List.countP_cons,List.flatMap_cons,List.countP_append]
    cases h : hit w
    · simp; omega
    · have pos := List.countP_pos_iff.mpr (List.any_eq_true.mp (here h))
      simp; omega

def actualHit (l : Layout) (b : Budget) (A : Adversary n) (e : Fin (2^384)) (r : Fin n) (ds : List Digest) : Bool :=
  let p := game l b A e r
  (p.sample ⟨[],ds⟩).any fun (out,_,last) =>
    letI := world last
    isHit (stopped true (released out.1 (bitcoinSchedule l b A e r)) p ⟨[],ds⟩ [])

def actualRows (l : Layout) (b : Budget) (A : Adversary n) (e : Fin (2^384)) (r : Fin n) (ds : List Digest) : List Opportunity :=
  let p := game l b A e r
  match p.sample ⟨[],ds⟩ with
  | none => []
  | some (out,_,last) =>
    letI := world last
    opportunities (released out.1 (bitcoinSchedule l b A e r)) p ⟨[],ds⟩ []

abbrev Trial (coins : Nat) := Fin (2^384) × Fin coins × List Digest

def exposure (l b) (A : Adversary n) (ws : List (Trial n)) :=
  let rows := ws.flatMap (fun (e,r,ds) => actualRows l b A e r ds)
  ((groups rows).map (fun g => peak g.sets)).sum

theorem bitcoin_exposure (l b) (A : Adversary n) (ws : List (Trial n)) :
    ws.countP (fun (e,r,ds) => actualHit l b A e r ds) ≤ exposure l b A ws := by
  apply exposure_bound
  rintro ⟨e,r,ds⟩ _ h
  simp only [actualHit] at h
  simp only [actualRows]
  cases run : (game l b A e r).sample ⟨[],ds⟩ with
  | none => simp [run] at h
  | some res => obtain ⟨out,tr,last⟩ := res; rw [run] at h; exact hit_has_opportunity _ _ _ _ h

theorem group_size (rs : List Opportunity) :
    ((groups rs).map (fun g => g.sets.length)).sum = rs.length := by
  let size := fun gs : List Group => (gs.map (fun g => g.sets.length)).sum
  have place_size (r : Opportunity) (gs : List Group) : size (place r gs) = size gs+1 := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      by_cases same : g.asked = r.asked <;> simp [place,same,size] at * <;> omega
  induction rs with
  | nil => rfl
  | cons r rs ih => exact (place_size r (groups rs)).trans (congrArg (·+1) ih)

/-- A conditional point-mass certificate scales linearly in the number of
    public query opportunities. Denominator, allowance and cohort sizes use
    integers, so a certificate can be checked without division or rounding. -/
theorem density_bound (gs : List Group) (den allowance : Nat)
    (density : ∀ g ∈ gs, peak g.sets * den ≤ g.sets.length * allowance) :
    (gs.map (fun g => peak g.sets)).sum * den ≤ (gs.map (fun g => g.sets.length)).sum * allowance := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (density _ List.mem_cons_self) (ih (fun _ m => density _ (List.mem_cons_of_mem _ m)))

def coefficient (l b) (A : Adversary n) (e r q) :=
  let ds := draws DigestSpace.domain q
  min (hitMass DigestSpace.domain (fun _ _ => false) (game l b A e r) [] [] q)
    (exposure l b A (ds.map (fun d => (e,r,d))))

theorem bitcoin_coefficient (l b) (A : Adversary n) (e r q) :
    (draws DigestSpace.domain q).countP (actualHit l b A e r) ≤ coefficient l b A e r q := by
  apply Nat.le_min.mpr
  refine ⟨bitcoin_first_hit ..,?_⟩
  have h := bitcoin_exposure l b A ((draws DigestSpace.domain q).map (fun d => (e,r,d)))
  simpa only [List.countP_map,Function.comp_def] using h

private theorem split_count (xs : List α) (event hit : α → Bool) :
    xs.countP event ≤ xs.countP hit + xs.countP (fun d => event d && !hit d) := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : hit x <;> cases v : event x <;> simp [h,v] <;> omega

/-- The actual first-hit coefficient can pay for the hit portion of the
    operand event in the adaptive ROM forgery theorem. A no-hit operand match
    remains a separate term. The hash and forest collision terms are unchanged. -/
theorem mixed_hidden (l b) (A : Adversary n) (e r q) :
    let p := game l b A e r
    let ds := draws DigestSpace.domain q
    let d := DigestSpace.domain.length
    ds.countP (onTape p (fun out _ last => accepted b out last)) * d ≤
      (coefficient l b A e r q + ds.countP (fun tape => onTape p operand tape && !actualHit l b A e r tape)) * d +
      d^q * (q*q*(2^128 + forestFiber b.stateless)) := by
  intro p ds d
  apply Nat.le_trans (mixed l b A e r q)
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  exact Nat.le_trans (split_count ..) (Nat.add_le_add_right (bitcoin_coefficient ..) _)


end Shrincs.Security.ROM.FirstHidden
