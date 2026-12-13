import Proofs.WinningHitPublicCost
import Proofs.SeedGuessFiber

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Work

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- Public queries of the actual jointly stopped game, with its release
    schedule evaluated in the completed sampled hash world. -/
def sampledJointQueries (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n) (ds : List Digest) : List Bytes :=
  match (game l b A e r).sample ⟨[],ds⟩ with
  | none => []
  | some (_,_,last) =>
      letI : HashSemantics := world last
      jointPublicQueries
        (released (keyFromTape l e).publicKey (bitcoinSchedule l b A e r))
        (game l b A e r) ⟨[],ds⟩ []

/-- On a winning first-hit run, the sampled query list is exactly the
    release-aware list charged by the public query budget. -/
theorem sampledJointQueries_of_winning_run
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last)) :
    sampledJointQueries l b A e r ds =
      letI : HashSemantics := world last
      jointPublicQueries (released pk (bitcoinSchedule l b A e r))
        (game l b A e r) ⟨[],ds⟩ [] := by
  letI : HashSemantics := world last
  have pkEq := sampled_game_public_key run
  simp only [sampledJointQueries,run,pkEq]

/-- Varying either private seed word on a common ideal tape leaves the
    two sampled stopped-query lists prefix-comparable. -/
theorem sampledJointQueries_seed_prefix
    (skL skR prfL prfR pubWord : Fin SeedRange)
    (l : Layout) (depth : l.depth = 8)
    (b : Budget) (A : Adversary n) (r : Fin n)
    (ds : List Digest) (length : bxKeygenDraws ≤ ds.length)
    (nonzero : (seedNode pubWord).val ≠ List.replicate 16 0)
    {pkL pkR : StatefulPublicKey} {tL tR : Transcript}
    {xL xR : Triple} {trL trR : Trace} {lastL lastR : Table}
    (runL : (game l b A (joinSeed (skL,prfL,pubWord)) r).sample ⟨[],ds⟩ =
      some ((pkL,some (tL,xL,true)),trL,lastL))
    (runR : (game l b A (joinSeed (skR,prfR,pubWord)) r).sample ⟨[],ds⟩ =
      some ((pkR,some (tR,xR,true)),trR,lastR)) :
    sampledJointQueries l b A (joinSeed (skL,prfL,pubWord)) r ds <+:
      sampledJointQueries l b A (joinSeed (skR,prfR,pubWord)) r ds ∨
    sampledJointQueries l b A (joinSeed (skR,prfR,pubWord)) r ds <+:
      sampledJointQueries l b A (joinSeed (skL,prfL,pubWord)) r ds := by
  letI : HashSemantics := world lastL
  have left := sampledJointQueries_of_winning_run runL
  have pkEqL : pkL = (@keyFromTape (world lastL) l
      (joinSeed (skL,prfL,pubWord))).publicKey :=
    sampled_game_public_key runL
  letI : HashSemantics := world lastR
  have right := sampledJointQueries_of_winning_run runR
  have pkEqR : pkR = (@keyFromTape (world lastR) l
      (joinSeed (skR,prfR,pubWord))).publicKey :=
    sampled_game_public_key runR
  rw [left,right]
  rw [pkEqL,pkEqR]
  exact depth8_entropy_game_actual_release_prefix_tape
    (world lastL) (world lastR) skL skR prfL prfR pubWord
    l depth b A r ds length nonzero

/-- A winning game has a completed, accepted sampled execution. -/
theorem winning_sample_exists
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    (win : won l b A e r ds = true) :
    ∃ pk t x tr last,
      (game l b A e r).sample ⟨[],ds⟩ =
        some ((pk,some (t,x,true)),tr,last) := by
  cases run : (game l b A e r).sample ⟨[],ds⟩ with
  | none => simp [won,onTape,run] at win
  | some result =>
      obtain ⟨⟨pk,out⟩,tr,last⟩ := result
      cases out with
      | none => simp [won,onTape,run,accepted] at win
      | some tx =>
          obtain ⟨t,x,ok⟩ := tx
          cases ok with
          | false => simp [won,onTape,run,accepted] at win
          | true => exact ⟨pk,t,x,tr,last,rfl⟩

/-- A winning first-hit fiber has at most the admitted number of distinct
    raw public queries, even if the completed game later replays signatures. -/
theorem sampledJointQueries_winning_hit_budget
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    (win : won l b A e r ds = true)
    (hit : actualHit l b A e r ds = true) :
    ((sampledJointQueries l b A e r ds).eraseDups).length ≤ b.hash := by
  obtain ⟨pk,t,x,tr,last,run⟩ := winning_sample_exists win
  rw [sampledJointQueries_of_winning_run run]
  exact sampled_winning_hit_joint_distinct_queries_budget run win hit

/-- A fixed public query can identify at most one 128-bit secret-seed word
    through the final sixteen bytes of an addressed PRF input. -/
def seedSkQueryMatch (word : Fin SeedRange) (a : Bytes) : Bool :=
  decide ((seedNode word).val = (a.drop 86).take 16)

theorem seedSkQueryMatch_fiber (a : Bytes) :
    (List.finRange SeedRange).countP (fun word => seedSkQueryMatch word a) ≤ 1 :=
  addressed_suffix_single_fiber a

/-- With the PRF word, public seed, adversary coins, and oracle tape fixed,
    at most `b.hash` secret-seed choices can both win with a first hidden hit
    and expose a public query whose addressed secret suffix matches that seed.
    The remaining classification of all first hits is a separate obligation. -/
theorem winning_hit_seedSk_query_fiber
    (l : Layout) (depth : l.depth = 8)
    (b : Budget) (A : Adversary n) (r : Fin n)
    (prf pubWord : Fin SeedRange) (ds : List Digest)
    (length : bxKeygenDraws ≤ ds.length)
    (nonzero : (seedNode pubWord).val ≠ List.replicate 16 0) :
    (List.finRange SeedRange).countP (fun sk =>
      won l b A (joinSeed (sk,prf,pubWord)) r ds &&
      actualHit l b A (joinSeed (sk,prf,pubWord)) r ds &&
      ((sampledJointQueries l b A (joinSeed (sk,prf,pubWord)) r ds).eraseDups.any
        (seedSkQueryMatch sk))) ≤ b.hash := by
  let good : Fin SeedRange → Bool := fun sk =>
    won l b A (joinSeed (sk,prf,pubWord)) r ds &&
    actualHit l b A (joinSeed (sk,prf,pubWord)) r ds
  let qs : Fin SeedRange → List Bytes := fun sk =>
    (sampledJointQueries l b A (joinSeed (sk,prf,pubWord)) r ds).eraseDups
  have lenBound : ∀ sk ∈ List.finRange SeedRange,
      good sk = true → (qs sk).length ≤ b.hash := by
    intro sk _ hg
    obtain ⟨win,hit⟩ := Bool.and_eq_true_iff.mp hg
    exact sampledJointQueries_winning_hit_budget win hit
  have comparable : ∀ skL ∈ List.finRange SeedRange,
      ∀ skR ∈ List.finRange SeedRange,
      good skL = true → good skR = true →
      qs skL <+: qs skR ∨ qs skR <+: qs skL := by
    intro skL _ skR _ hgL hgR
    obtain ⟨winL,_⟩ := Bool.and_eq_true_iff.mp hgL
    obtain ⟨winR,_⟩ := Bool.and_eq_true_iff.mp hgR
    obtain ⟨pkL,tL,xL,trL,lastL,runL⟩ := winning_sample_exists winL
    obtain ⟨pkR,tR,xR,trR,lastR,runR⟩ := winning_sample_exists winR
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
  simpa only [good,qs,Nat.mul_one,Bool.and_assoc] using bound

/-- The HMAC framing chooses one XOR mask from the raw input shape. -/
def seedPrfQueryMatch (word : Fin SeedRange) (a : Bytes) : Bool :=
  if 89 ≤ a.length ∧ isHmacInnerPad a = true then
    decide ((seedNode word).val.map (· ^^^ 0x36) = a.take 16)
  else if a.length = 96 ∧ isHmacOuterPad a = true then
    decide ((seedNode word).val.map (· ^^^ 0x5c) = a.take 16)
  else false

theorem seedPrfQueryMatch_fiber (a : Bytes) :
    (List.finRange SeedRange).countP (fun word => seedPrfQueryMatch word a) ≤ 1 := by
  unfold seedPrfQueryMatch
  split
  · exact hmac_prefix_single_fiber 0x36 a
  split
  · exact hmac_prefix_single_fiber 0x5c a
  · simp

/-- The same actual-run coupling gives one candidate PRF word per public
    HMAC-shaped query, with inner and outer masks selected by raw framing. -/
theorem winning_hit_seedPrf_query_fiber
    (l : Layout) (depth : l.depth = 8)
    (b : Budget) (A : Adversary n) (r : Fin n)
    (sk pubWord : Fin SeedRange) (ds : List Digest)
    (length : bxKeygenDraws ≤ ds.length)
    (nonzero : (seedNode pubWord).val ≠ List.replicate 16 0) :
    (List.finRange SeedRange).countP (fun prf =>
      won l b A (joinSeed (sk,prf,pubWord)) r ds &&
      actualHit l b A (joinSeed (sk,prf,pubWord)) r ds &&
      ((sampledJointQueries l b A (joinSeed (sk,prf,pubWord)) r ds).eraseDups.any
        (seedPrfQueryMatch prf))) ≤ b.hash := by
  let good : Fin SeedRange → Bool := fun prf =>
    won l b A (joinSeed (sk,prf,pubWord)) r ds &&
    actualHit l b A (joinSeed (sk,prf,pubWord)) r ds
  let qs : Fin SeedRange → List Bytes := fun prf =>
    (sampledJointQueries l b A (joinSeed (sk,prf,pubWord)) r ds).eraseDups
  have lenBound : ∀ prf ∈ List.finRange SeedRange,
      good prf = true → (qs prf).length ≤ b.hash := by
    intro prf _ hg
    obtain ⟨win,hit⟩ := Bool.and_eq_true_iff.mp hg
    exact sampledJointQueries_winning_hit_budget win hit
  have comparable : ∀ prfL ∈ List.finRange SeedRange,
      ∀ prfR ∈ List.finRange SeedRange,
      good prfL = true → good prfR = true →
      qs prfL <+: qs prfR ∨ qs prfR <+: qs prfL := by
    intro prfL _ prfR _ hgL hgR
    obtain ⟨winL,_⟩ := Bool.and_eq_true_iff.mp hgL
    obtain ⟨winR,_⟩ := Bool.and_eq_true_iff.mp hgR
    obtain ⟨pkL,tL,xL,trL,lastL,runL⟩ := winning_sample_exists winL
    obtain ⟨pkR,tR,xR,trR,lastR,runR⟩ := winning_sample_exists winR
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
  simpa only [good,qs,Nat.mul_one,Bool.and_assoc] using bound

end Shrincs.Security.ROM.FirstHidden
