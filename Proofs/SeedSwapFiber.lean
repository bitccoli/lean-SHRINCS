import Proofs.SeedGuessFiber

namespace Shrincs.Security.ROM.FirstHidden

/-- The seed-swap map has at most one PRF word producing a fixed raw
    HMAC-inner input, even when the remainder of the input is arbitrary. -/
theorem hmac_inner_swap_injective (sk : Node) (a : Bytes)
    (shape : 89 ≤ a.length ∧ isHmacInnerPad a = true) :
    Function.Injective (fun word : Fin SeedRange =>
      swapSecret sk (seedNode word) a) := by
  intro left right equal
  have raw :
      (seedNode left).val.map (· ^^^ 0x36) ++ a.drop 16 =
      (seedNode right).val.map (· ^^^ 0x36) ++ a.drop 16 := by
    simpa only [swapSecret, ite_eq_left shape] using equal
  exact seedNode_injective
    (hmac_prefix_seed_unique 0x36 (seedNode left) (seedNode right)
      (a.drop 16) (a.drop 16) raw)

/-- The outer HMAC branch is likewise injective in the PRF word. -/
theorem hmac_outer_swap_injective (sk : Node) (a : Bytes)
    (notInner : ¬ (89 ≤ a.length ∧ isHmacInnerPad a = true))
    (outer : a.length = 96 ∧ isHmacOuterPad a = true) :
    Function.Injective (fun word : Fin SeedRange =>
      swapSecret sk (seedNode word) a) := by
  intro left right equal
  have raw :
      (seedNode left).val.map (· ^^^ 0x5c) ++ a.drop 16 =
      (seedNode right).val.map (· ^^^ 0x5c) ++ a.drop 16 := by
    simpa only [swapSecret, ite_eq_right notInner,
      ite_eq_left outer] using equal
  exact seedNode_injective
    (hmac_prefix_seed_unique 0x5c (seedNode left) (seedNode right)
      (a.drop 16) (a.drop 16) raw)

/-- The addressed PRF branch is injective in the secret seed word. -/
theorem addressed_swap_injective (prf : Node) (a : Bytes)
    (notInner : ¬ (89 ≤ a.length ∧ isHmacInnerPad a = true))
    (notOuter : ¬ (a.length = 96 ∧ isHmacOuterPad a = true))
    (addressed : a.length = 102 ∧ secretPad a = List.replicate 48 0 ∧
      isPrfTag a = true) :
    Function.Injective (fun word : Fin SeedRange =>
      swapSecret (seedNode word) prf a) := by
  intro left right equal
  have raw : a.take 86 ++ (seedNode left).val =
      a.take 86 ++ (seedNode right).val := by
    simpa only [swapSecret, ite_eq_right notInner,
      ite_eq_right notOuter, ite_eq_left addressed] using equal
  have prefixLength : (a.take 86).length = 86 := by
    rw [List.length_take]
    omega
  exact seedNode_injective
    (addressed_secret_suffix_unique (a.take 86) (a.take 86)
      (seedNode left) (seedNode right) prefixLength prefixLength raw)

/-- Each fixed raw HMAC inner target has at most one candidate PRF word
    under a seed swap. -/
theorem hmac_inner_swap_single_fiber (sk : Node) (a target : Bytes)
    (shape : 89 ≤ a.length ∧ isHmacInnerPad a = true) :
    (List.finRange SeedRange).countP (fun word =>
      decide (swapSecret sk (seedNode word) a = target)) ≤ 1 := by
  apply countP_unique _ (List.nodup_finRange SeedRange) _
  intro left right hl hr
  exact (hmac_inner_swap_injective sk a shape)
    ((of_decide_eq_true hl).trans (of_decide_eq_true hr).symm)

/-- Each fixed raw HMAC outer target has at most one candidate PRF word
    under a seed swap. -/
theorem hmac_outer_swap_single_fiber (sk : Node) (a target : Bytes)
    (notInner : ¬ (89 ≤ a.length ∧ isHmacInnerPad a = true))
    (outer : a.length = 96 ∧ isHmacOuterPad a = true) :
    (List.finRange SeedRange).countP (fun word =>
      decide (swapSecret sk (seedNode word) a = target)) ≤ 1 := by
  apply countP_unique _ (List.nodup_finRange SeedRange) _
  intro left right hl hr
  exact (hmac_outer_swap_injective sk a notInner outer)
    ((of_decide_eq_true hl).trans (of_decide_eq_true hr).symm)

/-- Each fixed raw addressed PRF target has at most one candidate secret
    seed word under a seed swap. -/
theorem addressed_swap_single_fiber (prf : Node) (a target : Bytes)
    (notInner : ¬ (89 ≤ a.length ∧ isHmacInnerPad a = true))
    (notOuter : ¬ (a.length = 96 ∧ isHmacOuterPad a = true))
    (addressed : a.length = 102 ∧ secretPad a = List.replicate 48 0 ∧
      isPrfTag a = true) :
    (List.finRange SeedRange).countP (fun word =>
      decide (swapSecret (seedNode word) prf a = target)) ≤ 1 := by
  apply countP_unique _ (List.nodup_finRange SeedRange) _
  intro left right hl hr
  exact (addressed_swap_injective prf a notInner notOuter addressed)
    ((of_decide_eq_true hl).trans (of_decide_eq_true hr).symm)

end Shrincs.Security.ROM.FirstHidden
