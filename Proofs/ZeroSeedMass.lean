import Proofs.KeyEntropy

namespace Shrincs.Security.ROM.FirstHidden
set_option exponentiation.threshold 512

private def highWords (e : Fin (2^384)) : Fin (2^256) :=
  ⟨e.val / SeedRange, by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < SeedRange)).mpr
    simpa only [show 2^256 * SeedRange = 2^384 by decide] using e.isLt⟩

/-- The low 128-bit public-seed word is zero for at most 2^256 of the
    2^384 independent key-entropy tapes. -/
theorem zero_low_word_count :
    (List.finRange (2^384)).countP
      (fun e => decide (e.val % SeedRange = 0)) ≤ 2^256 := by
  let filtered := (List.finRange (2^384)).filter
    (fun e => decide (e.val % SeedRange = 0))
  have distinct : filtered.Nodup := (List.nodup_finRange _).filter _
  have injective : (filtered.map highWords).Nodup := by
    apply List.pairwise_map.mpr
    apply distinct.imp_of_mem
    intro e f he hf ne same
    have lowE : e.val % SeedRange = 0 :=
      decide_eq_true_eq.mp (List.mem_filter.mp he).2
    have lowF : f.val % SeedRange = 0 :=
      decide_eq_true_eq.mp (List.mem_filter.mp hf).2
    have high : e.val / SeedRange = f.val / SeedRange :=
      congrArg Fin.val same
    change e.val / SeedRange = f.val / SeedRange at high
    apply ne
    apply Fin.ext
    calc
      e.val = SeedRange * (e.val / SeedRange) + e.val % SeedRange :=
        (Nat.div_add_mod e.val SeedRange).symm
      _ = SeedRange * (f.val / SeedRange) + f.val % SeedRange := by
        rw [high,lowE,lowF]
      _ = f.val := Nat.div_add_mod f.val SeedRange
  have limit := injective.length_le_of_subset
    (l₂ := List.finRange (2^256)) (fun ⦃x⦄ _ => List.mem_finRange x)
  simpa only [filtered,List.length_map,List.length_finRange,
    List.countP_eq_length_filter] using limit

/-- The low entropy word is exactly the public seed in the generated key. -/
theorem zero_public_seed_iff [HashSemantics]
    (layout : Layout) (e : Fin (2^384)) :
    (keyFromTape layout e).publicKey.seed.val = List.replicate 16 0 ↔
      e.val % SeedRange = 0 := by
  have range : SeedRange = 256^16 := by decide
  constructor
  · intro zero
    change beBytes 16 e.val = List.replicate 16 0 at zero
    have modBytes : beBytes 16 (e.val % SeedRange) = List.replicate 16 0 := by
      rw [range,seedWordBytes]
      exact zero
    have read := congrArg fromBytes modBytes
    have small : e.val % SeedRange < 256^16 := by
      rw [← range]
      exact Nat.mod_lt _ (by decide)
    simp only [from_beBytes 16 _ small] at read
    simpa [fromBytes] using read
  · intro zero
    change beBytes 16 e.val = List.replicate 16 0
    rw [← seedWordBytes 16 e.val,show 256^16 = SeedRange by decide,zero]
    decide

theorem zero_public_seed_count [HashSemantics] (layout : Layout) :
    (List.finRange (2^384)).countP (fun e =>
      decide ((keyFromTape layout e).publicKey.seed.val =
        List.replicate 16 0)) ≤ 2^256 := by
  have eq : (List.finRange (2^384)).countP (fun e =>
      decide ((keyFromTape layout e).publicKey.seed.val =
        List.replicate 16 0)) =
      (List.finRange (2^384)).countP
        (fun e => decide (e.val % SeedRange = 0)) := by
    apply List.countP_congr
    intro e _
    simpa only [decide_eq_true_eq] using zero_public_seed_iff layout e
  rw [eq]
  exact zero_low_word_count

end Shrincs.Security.ROM.FirstHidden
