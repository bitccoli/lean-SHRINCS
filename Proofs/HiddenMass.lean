import Proofs.DisclosureSchedule
import Proofs.DigestSpace

namespace Shrincs.Security.ROM.FirstHidden
open Shared Grinding

def isHit : Outcome α → Bool | .hit .. => true | _ => false

/-- Number of padded tapes reaching the first hidden input. Branch only on a
    fresh SHA request. A hit charges every possible unused suffix exactly once. -/
def hitMass (domain : List Digest) (release : Disclosure) :
    Query α → List (Bytes × Digest) → Trace → Nat → Nat
  | .done _, _, _, _ => 0
  | .ask role a next, cache, past, q =>
    if hidden release past ⟨cache,[]⟩ role a then domain.length^q
    else match cache.lookup a with
      | some d => hitMass domain release (next d) cache (⟨role,a,d⟩::past) q
      | none => match q with
        | 0 => 0
        | n+1 => (domain.map fun d => hitMass domain release (next d) ((a,d)::cache) (⟨role,a,d⟩::past) n).sum

private theorem count_hits (domain : List Digest) (release : Disclosure) (p : Query α)
    (cache : List (Bytes × Digest)) (past q) :
    (draws domain q).countP (fun ds => isHit (stopped false release p ⟨cache,ds⟩ past)) =
      hitMass domain release p cache past q := by
  induction p generalizing cache past q with
  | done => simp [stopped,isHit,hitMass]
  | ask role a next ih =>
    by_cases hit : hidden release past ⟨cache,[]⟩ role a = true
    · have same (ds) : hidden release past ⟨cache,ds⟩ role a = true := hit
      cases q <;> simp [stopped,hitMass,same,isHit,draws_length]
    · have miss (ds) : hidden release past ⟨cache,ds⟩ role a = false := Bool.eq_false_iff.mpr hit
      cases eq : cache.lookup a with
      | some d =>
        cases q <;> simp only [stopped,miss,hitMass,Table.answer,eq,Bool.false_and,Bool.false_eq_true,ite_false,ih]
      | none =>
        cases q with
        | zero => simp [draws,stopped,hitMass,miss,Table.answer,eq,isHit]
        | succ n =>
          simp only [draws,List.countP_flatMap,List.countP_map,Function.comp_def,stopped,miss,Table.answer,eq,
            hitMass,Bool.false_and,Bool.false_eq_true,ite_false,ih]

/-- Adding disclosures can only postpone or eliminate the first hit. -/
theorem hit_mono {small large : Disclosure} (inc : ∀ tr a, small tr a = true → large tr a = true)
    (p : Query α) (s : Table) (past : Trace) :
    isHit (stopped false large p s past) = true → isHit (stopped false small p s past) = true := by
  induction p generalizing s past with
  | done => simp [stopped,isHit]
  | ask role a next ih =>
    by_cases early : hidden small past s role a = true
    · simp [stopped,early,isHit]
    have later : hidden large past s role a = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      apply early
      simp only [hidden,Bool.and_eq_true,Bool.not_eq_true'] at h ⊢
      refine ⟨⟨h.1.1,?_⟩,h.2⟩
      simp only [visible,Bool.or_eq_false_iff] at h ⊢
      exact ⟨Bool.eq_false_iff.mpr (fun yes => Bool.noConfusion ((inc _ _ yes).symm.trans h.1.2.1)),h.1.2.2⟩
    simp only [stopped,later,early,Bool.false_and,Bool.false_eq_true,ite_false]
    cases ans : s.answer a with
    | none => simp [isHit]
    | some v => exact ih v.1 v.2 _

/-- This upper count also admits a tape-dependent release schedule. No
    independence of the public key, signed messages, or guesses is used. -/
theorem first_hit_bound (domain : List Digest) (p : Query α) (q : Nat)
    (policy : List Digest → Disclosure) (floor : Disclosure)
    (inc : ∀ ds tr a, floor tr a = true → policy ds tr a = true) :
    (draws domain q).countP (fun ds => isHit (stopped true (policy ds) p ⟨[],ds⟩ [])) ≤
      hitMass domain floor p [] [] q := by
  rw [← count_hits]
  apply List.countP_mono_left
  intro ds _ h
  rw [agreement] at h
  exact hit_mono (inc ds) p _ _ h

/-- Compare the actual Bitcoin release policy with a conservative empty
    release ledger. Direct prequeries are visible under both policies. -/
theorem bitcoin_first_hit (l b) (A : Adversary n) (e r q) :
    let p := game l b A e r
    let tapes := draws DigestSpace.domain q
    tapes.countP (fun ds => (p.sample ⟨[],ds⟩).any fun (out,_,last) =>
      letI := world last
      isHit (stopped true (released out.1 (bitcoinSchedule l b A e r)) p ⟨[],ds⟩ [])) ≤
      hitMass DigestSpace.domain (fun _ _ => false) p [] [] q := by
  intro p tapes
  rw [← count_hits]
  apply List.countP_mono_left
  intro ds _ h
  cases run : p.sample ⟨[],ds⟩ with
  | none => simp [run] at h
  | some res =>
    obtain ⟨out,tr,last⟩ := res
    simp only [run,Option.any_some,agreement] at h
    exact hit_mono (fun _ _ h => by contradiction) p _ _ h

end Shrincs.Security.ROM.FirstHidden
