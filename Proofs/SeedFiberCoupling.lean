import Proofs.SampledPublicCost
import Proofs.KeyEntropy

namespace Shrincs.Security.ROM.FirstHidden
open Shared Work

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512
attribute [local irreducible] Oracle.generateKey

def seedGameProgram (sk prf seed : Node) (layout : Layout)
    (b : Budget) (fuel : Nat) (A : Adversary n) (r : Fin n) :
    Query Output :=
  Oracle.generateKey (query .keygen) sk prf seed layout >>= fun k =>
    interact k b fuel {} (A r k.publicKey.bytes) >>= finish k.publicKey

def seedNode (v : Fin SeedRange) : Node :=
  ⟨beBytes 16 v.val,beBytes_length ..⟩

private theorem seedWordBytes128 (v : Nat) :
    beBytes 16 (v % SeedRange) = beBytes 16 v := by
  have base : SeedRange = 256^16 := by decide
  simpa only [base] using seedWordBytes 16 v

/-- The three entropy words in the Bitcoin game are exactly the words used
    by the seed-parameterized oracle program. -/
theorem game_joinSeed_eq_seedGameProgram
    (words : SeedWords) (layout : Layout) (b : Budget)
    (A : Adversary n) (r : Fin n) :
    game layout b A (joinSeed words) r =
      seedGameProgram (seedNode words.1) (seedNode words.2.1)
        (seedNode words.2.2) layout b
        (b.stateful+b.stateless+b.hash+1) A r := by
  have split := split_join_seed words
  have high : (joinSeed words).val / 2^256 = words.1.val := by
    have h := congrArg (fun w : SeedWords => w.1.val) split
    exact h
  have middle : beBytes 16 ((joinSeed words).val / 2^128) =
      beBytes 16 words.2.1.val := by
    have h := congrArg (fun w : SeedWords => w.2.1.val) split
    change ((joinSeed words).val / 2^128) % SeedRange = words.2.1.val at h
    calc
      _ = beBytes 16 (((joinSeed words).val / 2^128) % SeedRange) :=
        (seedWordBytes128 ((joinSeed words).val / 2^128)).symm
      _ = _ := congrArg (beBytes 16) h
  have low : beBytes 16 (joinSeed words).val =
      beBytes 16 words.2.2.val := by
    have h := congrArg (fun w : SeedWords => w.2.2.val) split
    change (joinSeed words).val % SeedRange = words.2.2.val at h
    calc
      _ = beBytes 16 ((joinSeed words).val % SeedRange) :=
        (seedWordBytes128 (joinSeed words).val).symm
      _ = _ := congrArg (beBytes 16) h
  simp only [game,seedGameProgram,seedNode,high,middle,low]

theorem joined_public_seed [HashSemantics]
    (words : SeedWords) (layout : Layout) :
    (keyFromTape layout (joinSeed words)).publicKey.seed =
      seedNode words.2.2 := by
  rw [keyFromTape_split]
  rw [split_join_seed]
  rfl

/-- Sufficient tape length supplies a sampled keygen for either depth-eight
    layout, independently of the private seed words. -/
theorem depth8_keygen_sample_exists
    (sk prf seed : Node) (layout : Layout)
    (depth : layout.depth = 8) (ds : List Digest)
    (length : bxKeygenDraws ≤ ds.length) :
    ∃ k tr last,
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample
        ⟨[],ds⟩ = some (k,tr,last) := by
  cases shape : layout.shape with
  | ux =>
      have uxLength : uxKeygenDraws ≤ ds.length := by
        dsimp [uxKeygenDraws,bxKeygenDraws] at *
        omega
      obtain ⟨k,tr,rest,last,run,_,_,_⟩ :=
        ux_keygen_tape sk prf seed layout shape depth ds uxLength
      exact ⟨k,tr,last,run⟩
  | bx =>
      obtain ⟨k,tr,rest,last,run,_,_,_⟩ :=
        bx_keygen_tape sk prf seed layout shape depth ds length
      exact ⟨k,tr,last,run⟩

/-- The complete adaptive public-query prefixes remain comparable for any
    two private seed choices on one sufficiently long ideal tape. -/
theorem depth8_seed_game_prefix_tape
    (skL skR prfL prfR seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    (b : Budget) (fuel : Nat) (A : Adversary n) (r : Fin n)
    (ds : List Digest) (length : bxKeygenDraws ≤ ds.length)
    (nonzero : seed.val ≠ List.replicate 16 0)
    (releaseL releaseR : Disclosure)
    (neverL : ∀ a, IsSeedBearing a → ∀ past, releaseL past a = false)
    (neverR : ∀ a, IsSeedBearing a → ∀ past, releaseR past a = false) :
    jointPublicQueries releaseL
      (seedGameProgram skL prfL seed layout b fuel A r) ⟨[],ds⟩ [] <+:
    jointPublicQueries releaseR
      (seedGameProgram skR prfR seed layout b fuel A r) ⟨[],ds⟩ [] ∨
    jointPublicQueries releaseR
      (seedGameProgram skR prfR seed layout b fuel A r) ⟨[],ds⟩ [] <+:
    jointPublicQueries releaseL
      (seedGameProgram skL prfL seed layout b fuel A r) ⟨[],ds⟩ [] := by
  obtain ⟨kL,trL,tL,runL⟩ := depth8_keygen_sample_exists
    skL prfL seed layout depth ds length
  obtain ⟨kR,trR,tR,runR⟩ := depth8_keygen_sample_exists
    skR prfR seed layout depth ds length
  change jointPublicQueries releaseL
      (Oracle.generateKey (query .keygen) skL prfL seed layout >>= fun k =>
        interact k b fuel {} (A r k.publicKey.bytes) >>= finish k.publicKey)
        ⟨[],ds⟩ [] <+: _ ∨ _ <+: _
  exact depth8_seed_game_prefix skL skR prfL prfR seed layout depth
    b fuel A r length runL runR nonzero releaseL releaseR neverL neverR

/-- The seed-fiber coupling is now stated on the actual 384-bit Bitcoin
    entropy parameter, with the public seed word held fixed. -/
theorem depth8_entropy_game_prefix_tape
    (skL skR prfL prfR pubWord : Fin SeedRange)
    (layout : Layout) (depth : layout.depth = 8)
    (b : Budget) (A : Adversary n) (r : Fin n)
    (ds : List Digest) (length : bxKeygenDraws ≤ ds.length)
    (nonzero : (seedNode pubWord).val ≠ List.replicate 16 0)
    (releaseL releaseR : Disclosure)
    (neverL : ∀ a, IsSeedBearing a → ∀ past, releaseL past a = false)
    (neverR : ∀ a, IsSeedBearing a → ∀ past, releaseR past a = false) :
    jointPublicQueries releaseL
      (game layout b A (joinSeed (skL,prfL,pubWord)) r) ⟨[],ds⟩ [] <+:
    jointPublicQueries releaseR
      (game layout b A (joinSeed (skR,prfR,pubWord)) r) ⟨[],ds⟩ [] ∨
    jointPublicQueries releaseR
      (game layout b A (joinSeed (skR,prfR,pubWord)) r) ⟨[],ds⟩ [] <+:
    jointPublicQueries releaseL
      (game layout b A (joinSeed (skL,prfL,pubWord)) r) ⟨[],ds⟩ [] := by
  rw [game_joinSeed_eq_seedGameProgram (skL,prfL,pubWord),
    game_joinSeed_eq_seedGameProgram (skR,prfR,pubWord)]
  exact depth8_seed_game_prefix_tape (seedNode skL) (seedNode skR)
    (seedNode prfL) (seedNode prfR) (seedNode pubWord) layout depth
    b (b.stateful+b.stateless+b.hash+1) A r ds length nonzero
    releaseL releaseR neverL neverR

/-- The release schedules may be evaluated in different completed sampled
    worlds. Their only required shared property is seed-bearing exclusion. -/
theorem depth8_entropy_game_actual_release_prefix_tape
    (HL HR : HashSemantics)
    (skL skR prfL prfR pubWord : Fin SeedRange)
    (layout : Layout) (depth : layout.depth = 8)
    (b : Budget) (A : Adversary n) (r : Fin n)
    (ds : List Digest) (length : bxKeygenDraws ≤ ds.length)
    (nonzero : (seedNode pubWord).val ≠ List.replicate 16 0) :
    let eL := joinSeed (skL,prfL,pubWord)
    let eR := joinSeed (skR,prfR,pubWord)
    let releaseL := @released HL (@keyFromTape HL layout eL).publicKey
      (@bitcoinSchedule HL n layout b A eL r)
    let releaseR := @released HR (@keyFromTape HR layout eR).publicKey
      (@bitcoinSchedule HR n layout b A eR r)
    jointPublicQueries releaseL (game layout b A eL r) ⟨[],ds⟩ [] <+:
      jointPublicQueries releaseR (game layout b A eR r) ⟨[],ds⟩ [] ∨
    jointPublicQueries releaseR (game layout b A eR r) ⟨[],ds⟩ [] <+:
      jointPublicQueries releaseL (game layout b A eL r) ⟨[],ds⟩ [] := by
  let eL := joinSeed (skL,prfL,pubWord)
  let eR := joinSeed (skR,prfR,pubWord)
  let releaseL := @released HL (@keyFromTape HL layout eL).publicKey
    (@bitcoinSchedule HL n layout b A eL r)
  let releaseR := @released HR (@keyFromTape HR layout eR).publicKey
    (@bitcoinSchedule HR n layout b A eR r)
  have depthLe : layout.depth ≤ 8 := by rw [depth]; exact Nat.le_refl _
  have neverL : ∀ a, IsSeedBearing a → ∀ past, releaseL past a = false := by
    intro a bearing past
    letI : HashSemantics := HL
    have seedEq := joined_public_seed (skL,prfL,pubWord) layout
    have nz : (keyFromTape layout eL).publicKey.seed.val ≠
        List.replicate 16 0 := by rw [seedEq]; exact nonzero
    exact bitcoin_released_not_seed_bearing layout depthLe b A eL r
      nz past a bearing
  have neverR : ∀ a, IsSeedBearing a → ∀ past, releaseR past a = false := by
    intro a bearing past
    letI : HashSemantics := HR
    have seedEq := joined_public_seed (skR,prfR,pubWord) layout
    have nz : (keyFromTape layout eR).publicKey.seed.val ≠
        List.replicate 16 0 := by rw [seedEq]; exact nonzero
    exact bitcoin_released_not_seed_bearing layout depthLe b A eR r
      nz past a bearing
  exact depth8_entropy_game_prefix_tape skL skR prfL prfR pubWord
    layout depth b A r ds length nonzero releaseL releaseR neverL neverR

end Shrincs.Security.ROM.FirstHidden
