import Proofs.MultiKey

namespace Shrincs.Security.MultiKey
open Quantum

/-- A successful candidate has a single target key. Exact sum identity, even
    if different key indices generated the same public key. -/
theorem target_sum (t : Experiment users base a) (m xs v) :
    (value m xs t).score v = (xs.map (fun i => (value m [i] t).score v)).sum := by
  induction xs with
  | nil =>
    have h := targets_append t m [] [] v
    simp only [List.nil_append] at h
    change _ = 0
    omega
  | cons i xs ih =>
    have h := targets_append t m [i] xs v
    rw [List.singleton_append,ih] at h
    exact h

/-- Born numerator for the real joint experiment, bounded by the sum of
    per-target address-measured experiments. All public keys and signing
    oracles are present in every term. Denominator is 2^rounds at initial. -/
theorem bitcoin_quantum_multi [HashSemantics] (layout : Fin users → Layout) b work addr rounds calls A entropy :
    let t := play layout b work addr rounds calls A entropy
    let v := initial (work+256+addr)
    (value false (List.finRange users) t).score v ≤
      ((2:Int)^addr)^calls * ((List.finRange users).map (fun i => (value true [i] t).score v)).sum := by
  intro t v
  rw [← target_sum]
  exact coherent_bound t _ calls (compiled_budget ..) v

theorem bitcoin_normalized [HashSemantics] (layout : Fin users → Layout) b work addr rounds calls A entropy m :
    let t := play layout b work addr rounds calls A entropy
    let numerator := (value m (List.finRange users) t).score (initial (work+256+addr))
    0 ≤ numerator ∧ numerator ≤ (2:Int)^rounds := by
  intro t numerator
  exact ⟨(value m _ t).nonneg _,by
    simpa only [initial_mass,Int.mul_one] using score_cap t m _ rounds (List.nodup_finRange users)
      (compiled_depth ..) (initial (work+256+addr))⟩

/-- Pointwise transfer also applies to a finite mixture of worlds. Repetition
    supplies integer weights, including uniform independent key and hash tapes. -/
theorem sum_worlds (worlds : List α) (coherent marked : α → Int) (c : Int)
    (bound : ∀ w ∈ worlds, coherent w ≤ c*marked w) :
    (worlds.map coherent).sum ≤ c*(worlds.map marked).sum := by
  induction worlds with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons,Int.mul_add]
    exact Int.add_le_add (bound _ List.mem_cons_self) (ih (fun _ h => bound _ (List.mem_cons_of_mem _ h)))

end Shrincs.Security.MultiKey
