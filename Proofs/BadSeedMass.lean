import Proofs.PriorDrawGoodFiber
import Proofs.ZeroSeedMass

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512
attribute [local irreducible] domain

private def upperWords (e : Fin (2^384)) : Fin (2^256) :=
  ⟨e.val / SeedRange, by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < SeedRange)).mpr
    simpa only [show 2^256 * SeedRange = 2^384 by decide] using e.isLt⟩

/-- Every fixed value of the public 128-bit entropy word has exactly one
    candidate for each pair of upper secret words. -/
theorem fixed_low_word_count (target : Fin SeedRange) :
    (List.finRange (2^384)).countP
      (fun e => decide (e.val % SeedRange = target.val)) ≤ 2^256 := by
  let filtered := (List.finRange (2^384)).filter
    (fun e => decide (e.val % SeedRange = target.val))
  have distinct : filtered.Nodup := (List.nodup_finRange _).filter _
  have injective : (filtered.map upperWords).Nodup := by
    apply List.pairwise_map.mpr
    apply distinct.imp_of_mem
    intro e f he hf ne same
    have lowE : e.val % SeedRange = target.val :=
      decide_eq_true_eq.mp (List.mem_filter.mp he).2
    have lowF : f.val % SeedRange = target.val :=
      decide_eq_true_eq.mp (List.mem_filter.mp hf).2
    have high : e.val / SeedRange = f.val / SeedRange :=
      congrArg Fin.val same
    apply ne
    apply Fin.ext
    calc
      e.val = SeedRange * (e.val / SeedRange) + e.val % SeedRange :=
        (Nat.div_add_mod e.val SeedRange).symm
      _ = SeedRange * (f.val / SeedRange) + f.val % SeedRange := by
        rw [high, lowE, lowF]
      _ = f.val := Nat.div_add_mod f.val SeedRange
  have limit := injective.length_le_of_subset
    (l₂ := List.finRange (2^256)) (fun ⦃x⦄ _ => List.mem_finRange x)
  simpa only [filtered, List.length_map, List.length_finRange,
    List.countP_eq_length_filter] using limit

/-- A prescribed 16-byte public seed occurs on at most `2^256` key tapes. -/
theorem fixed_public_seed_count (node : Node) :
    (List.finRange (2^384)).countP (fun e =>
      decide (seedNode (splitSeed e).2.2 = node)) ≤ 2^256 := by
  by_cases hex : ∃ target : Fin SeedRange, seedNode target = node
  · obtain ⟨target, htarget⟩ := hex
    have heq : (List.finRange (2^384)).countP (fun e =>
        decide (seedNode (splitSeed e).2.2 = node)) =
        (List.finRange (2^384)).countP (fun e =>
          decide (e.val % SeedRange = target.val)) := by
      apply List.countP_congr
      intro e _
      have hiff : seedNode (splitSeed e).2.2 = node ↔
          e.val % SeedRange = target.val := by
        rw [← htarget]
        constructor
        · intro h
          exact congrArg Fin.val (seedNode_injective h)
        · intro h
          have : (splitSeed e).2.2 = target := Fin.ext h
          rw [this]
      simpa only [decide_eq_true_eq] using hiff
    rw [heq]
    exact fixed_low_word_count target
  · have hzero : (List.finRange (2^384)).countP (fun e =>
        decide (seedNode (splitSeed e).2.2 = node)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro e _ h
      exact False.elim (hex ⟨(splitSeed e).2.2, of_decide_eq_true h⟩)
    rw [hzero]
    exact Nat.zero_le _

/-- The five public-seed values excluded by `goodSeedConst`. -/
def badSeedNodes : List Node :=
  [⟨List.replicate 16 0, by simp⟩,
   ⟨List.replicate 16 0x36, by simp⟩,
   ⟨List.replicate 16 0x5c, by simp⟩,
   ⟨List.replicate 16 0xc9, by simp⟩,
   ⟨List.replicate 16 0xa3, by simp⟩]

theorem badSeedNodes_iff (seed : Node) :
    seed ∈ badSeedNodes ↔ ¬ goodSeedConst seed := by
  simp only [badSeedNodes, goodSeedConst, Subtype.ext_iff,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro hm hgood
    rcases hm with h0 | h1 | h2 | h3 | h4
    · exact hgood.1 h0
    · exact hgood.2.1 h1
    · exact hgood.2.2.1 h2
    · exact hgood.2.2.2.1 h3
    · exact hgood.2.2.2.2 h4
  · intro hnot
    by_cases hnone :
        seed.val = List.replicate 16 0 ∨
        seed.val = List.replicate 16 0x36 ∨
        seed.val = List.replicate 16 0x5c ∨
        seed.val = List.replicate 16 0xc9 ∨
        seed.val = List.replicate 16 0xa3
    · exact hnone
    have h0 : seed.val ≠ List.replicate 16 0 :=
      fun eq => hnone (Or.inl eq)
    have h1 : seed.val ≠ List.replicate 16 0x36 :=
      fun eq => hnone (Or.inr (Or.inl eq))
    have h2 : seed.val ≠ List.replicate 16 0x5c :=
      fun eq => hnone (Or.inr (Or.inr (Or.inl eq)))
    have h3 : seed.val ≠ List.replicate 16 0xc9 :=
      fun eq => hnone (Or.inr (Or.inr (Or.inr (Or.inl eq))))
    have h4 : seed.val ≠ List.replicate 16 0xa3 :=
      fun eq => hnone (Or.inr (Or.inr (Or.inr (Or.inr eq))))
    exact False.elim (hnot ⟨h0, h1, h2, h3, h4⟩)

noncomputable def badPubSeed (e : Fin (2^384)) : Bool := by
  classical
  exact decide (¬ goodSeedConst (seedNode (splitSeed e).2.2))

/-- All five exceptional public-seed values together cost at most five
    128-bit fibers in the full 384-bit key entropy tape. -/
theorem bad_public_seed_count :
    (List.finRange (2^384)).countP badPubSeed ≤
      5 * 2^256 := by
  classical
  have bound := Probability.target_count (List.finRange (2^384))
    (fun e => seedNode (splitSeed e).2.2) badSeedNodes (2^256)
    fixed_public_seed_count
  have heq : (List.finRange (2^384)).countP badPubSeed =
    (List.finRange (2^384)).countP (fun e =>
      decide (seedNode (splitSeed e).2.2 ∈ badSeedNodes)) := by
    apply List.countP_congr
    intro e _
    simpa only [badPubSeed, decide_eq_true_eq] using
      (badSeedNodes_iff (seedNode (splitSeed e).2.2)).symm
  rw [heq]
  simpa [badSeedNodes] using bound

theorem bad_public_seed_joint (coins q : Nat) :
    (jointWorlds coins q).countP (fun w => badPubSeed w.1) * domain.length ≤
      total coins q * (5 * 2^128) := by
  apply countP_jointWorlds_of_entropy_bound coins q 5
  intro r ds _
  exact bad_public_seed_count

end Shrincs.Security.ROM.FirstHidden
