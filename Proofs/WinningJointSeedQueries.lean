import Proofs.WinningJointPublicCost

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Work
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

/-- The seed-word search bound applies to every winning joint stop, including
    a private call that reuses an earlier public prequery. -/
theorem winning_joint_seedSk_query_fiber
    (l : Layout) (depth : l.depth = 8)
    (b : Budget) (A : Adversary n) (r : Fin n)
    (prf pubWord : Fin SeedRange) (ds : List Digest)
    (length : bxKeygenDraws ≤ ds.length)
    (nonzero : (seedNode pubWord).val ≠ List.replicate 16 0) :
    (List.finRange SeedRange).countP (fun sk =>
      winningJointStopWorld l b A (joinSeed (sk,prf,pubWord),r,ds) &&
      ((sampledJointQueries l b A (joinSeed (sk,prf,pubWord)) r ds).eraseDups.any
        (seedSkQueryMatch sk))) ≤ b.hash := by
  let good : Fin SeedRange → Bool := fun sk =>
    winningJointStopWorld l b A (joinSeed (sk,prf,pubWord),r,ds)
  let qs : Fin SeedRange → List Bytes := fun sk =>
    (sampledJointQueries l b A (joinSeed (sk,prf,pubWord)) r ds).eraseDups
  have lenBound : ∀ sk ∈ List.finRange SeedRange,
      good sk = true → (qs sk).length ≤ b.hash := by
    intro sk _ hg
    exact (sampledJointQueries_winning_joint_budget hg).1
  have comparable : ∀ skL ∈ List.finRange SeedRange,
      ∀ skR ∈ List.finRange SeedRange,
      good skL = true → good skR = true →
      qs skL <+: qs skR ∨ qs skR <+: qs skL := by
    intro skL _ skR _ hgL hgR
    obtain ⟨pkL,tL,xL,trL,lastL,runL⟩ :=
      winning_sample_exists (Bool.and_eq_true_iff.mp hgL).1
    obtain ⟨pkR,tR,xR,trR,lastR,runR⟩ :=
      winning_sample_exists (Bool.and_eq_true_iff.mp hgR).1
    rcases sampledJointQueries_seed_prefix skL skR prf prf pubWord
        l depth b A r ds length nonzero runL runR with lr | rl
    · exact Or.inl (eraseDups_queries_prefix lr)
    · exact Or.inr (eraseDups_queries_prefix rl)
  have witness : ∀ sk ∈ List.finRange SeedRange,
      good sk = true → (qs sk).any (seedSkQueryMatch sk) = true →
      ∃ a ∈ qs sk, seedSkQueryMatch sk a = true := by
    intro sk _ _ hit
    exact List.any_eq_true.mp hit
  have bound := canonical_fiber_bound (List.finRange SeedRange)
    good qs (fun sk => (qs sk).any (seedSkQueryMatch sk))
    seedSkQueryMatch b.hash 1 lenBound comparable witness
    seedSkQueryMatch_fiber
  simpa only [good,qs,Nat.mul_one] using bound

/-- The PRF-word HMAC search bound likewise applies to the combined stop. -/
theorem winning_joint_seedPrf_query_fiber
    (l : Layout) (depth : l.depth = 8)
    (b : Budget) (A : Adversary n) (r : Fin n)
    (sk pubWord : Fin SeedRange) (ds : List Digest)
    (length : bxKeygenDraws ≤ ds.length)
    (nonzero : (seedNode pubWord).val ≠ List.replicate 16 0) :
    (List.finRange SeedRange).countP (fun prf =>
      winningJointStopWorld l b A (joinSeed (sk,prf,pubWord),r,ds) &&
      ((sampledJointQueries l b A (joinSeed (sk,prf,pubWord)) r ds).eraseDups.any
        (seedPrfQueryMatch prf))) ≤ b.hash := by
  let good : Fin SeedRange → Bool := fun prf =>
    winningJointStopWorld l b A (joinSeed (sk,prf,pubWord),r,ds)
  let qs : Fin SeedRange → List Bytes := fun prf =>
    (sampledJointQueries l b A (joinSeed (sk,prf,pubWord)) r ds).eraseDups
  have lenBound : ∀ prf ∈ List.finRange SeedRange,
      good prf = true → (qs prf).length ≤ b.hash := by
    intro prf _ hg
    exact (sampledJointQueries_winning_joint_budget hg).1
  have comparable : ∀ prfL ∈ List.finRange SeedRange,
      ∀ prfR ∈ List.finRange SeedRange,
      good prfL = true → good prfR = true →
      qs prfL <+: qs prfR ∨ qs prfR <+: qs prfL := by
    intro prfL _ prfR _ hgL hgR
    obtain ⟨pkL,tL,xL,trL,lastL,runL⟩ :=
      winning_sample_exists (Bool.and_eq_true_iff.mp hgL).1
    obtain ⟨pkR,tR,xR,trR,lastR,runR⟩ :=
      winning_sample_exists (Bool.and_eq_true_iff.mp hgR).1
    rcases sampledJointQueries_seed_prefix sk sk prfL prfR pubWord
        l depth b A r ds length nonzero runL runR with lr | rl
    · exact Or.inl (eraseDups_queries_prefix lr)
    · exact Or.inr (eraseDups_queries_prefix rl)
  have witness : ∀ prf ∈ List.finRange SeedRange,
      good prf = true → (qs prf).any (seedPrfQueryMatch prf) = true →
      ∃ a ∈ qs prf, seedPrfQueryMatch prf a = true := by
    intro prf _ _ hit
    exact List.any_eq_true.mp hit
  have bound := canonical_fiber_bound (List.finRange SeedRange)
    good qs (fun prf => (qs prf).any (seedPrfQueryMatch prf))
    seedPrfQueryMatch b.hash 1 lenBound comparable witness
    seedPrfQueryMatch_fiber
  simpa only [good,qs,Nat.mul_one] using bound

end Shrincs.Security.ROM.FirstHidden
