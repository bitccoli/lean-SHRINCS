import Proofs.FullNodeSources

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- At a fixed stateful chain address, equal raw SHA inputs require equal
    128-bit predecessor prefixes. -/
theorem sf_chain_reply_injective (k : StatefulSecretKey)
    (left right : Trace) (p : Position) (chain step : UInt32)
    (row : Nat) (leftRow : row < left.length) (rightRow : row < right.length)
    (same : (sfChainOrigin p chain step row).eval k left =
      (sfChainOrigin p chain step row).eval k right) :
    truncate16 left[row].output = truncate16 right[row].output := by
  rw [sf_chain_exact k left p chain step row leftRow,
    sf_chain_exact k right p chain step row rightRow] at same
  have bytes := List.append_cancel_left same
  exact Subtype.ext bytes

/-- At a fixed stateless chain address, equal raw SHA inputs require equal
    128-bit predecessor prefixes. -/
theorem sl_chain_reply_injective (k : StatefulSecretKey)
    (left right : Trace) (site : Stateless.Site)
    (chain step row : Nat) (leftRow : row < left.length)
    (rightRow : row < right.length)
    (same : (slChainOrigin site chain step row).eval k left =
      (slChainOrigin site chain step row).eval k right) :
    truncate16 left[row].output = truncate16 right[row].output := by
  rw [sl_chain_exact k left site chain step row leftRow,
    sl_chain_exact k right site chain step row rightRow] at same
  have bytes := List.append_cancel_left same
  exact Subtype.ext bytes

/-- With the other child fixed, a stateful Merkle input retains the entire
    left child prefix. -/
theorem sf_parent_left_injective (k : StatefulSecretKey)
    (first second : Trace) (p : Position) (left right : Nat)
    (fl : left < first.length) (fr : right < first.length)
    (sl : left < second.length) (sr : right < second.length)
    (other : truncate16 first[right].output =
      truncate16 second[right].output)
    (same : (sfParentOrigin p left right).eval k first =
      (sfParentOrigin p left right).eval k second) :
    truncate16 first[left].output = truncate16 second[left].output := by
  rw [sf_parent_exact k first p left right fl fr,
    sf_parent_exact k second p left right sl sr] at same
  have payload := List.append_cancel_left same
  have otherBytes := congrArg Subtype.val other
  rw [otherBytes] at payload
  exact Subtype.ext (List.append_cancel_right payload)

theorem sf_parent_right_injective (k : StatefulSecretKey)
    (first second : Trace) (p : Position) (left right : Nat)
    (fl : left < first.length) (fr : right < first.length)
    (sl : left < second.length) (sr : right < second.length)
    (other : truncate16 first[left].output =
      truncate16 second[left].output)
    (same : (sfParentOrigin p left right).eval k first =
      (sfParentOrigin p left right).eval k second) :
    truncate16 first[right].output = truncate16 second[right].output := by
  rw [sf_parent_exact k first p left right fl fr,
    sf_parent_exact k second p left right sl sr] at same
  have payload := List.append_cancel_left same
  have otherBytes := congrArg Subtype.val other
  rw [otherBytes] at payload
  exact Subtype.ext (List.append_cancel_left payload)

/-- The same fixed-sibling injection holds for the stateless XMSS parent. -/
theorem sl_parent_left_injective (k : StatefulSecretKey)
    (first second : Trace) (p : Position) (height index left right : Nat)
    (fl : left < first.length) (fr : right < first.length)
    (sl : left < second.length) (sr : right < second.length)
    (other : truncate16 first[right].output =
      truncate16 second[right].output)
    (same : (slParentOrigin p height index left right).eval k first =
      (slParentOrigin p height index left right).eval k second) :
    truncate16 first[left].output = truncate16 second[left].output := by
  rw [sl_parent_exact k first p height index left right fl fr,
    sl_parent_exact k second p height index left right sl sr] at same
  have payload := List.append_cancel_left same
  have otherBytes := congrArg Subtype.val other
  rw [otherBytes] at payload
  exact Subtype.ext (List.append_cancel_right payload)

theorem sl_parent_right_injective (k : StatefulSecretKey)
    (first second : Trace) (p : Position) (height index left right : Nat)
    (fl : left < first.length) (fr : right < first.length)
    (sl : left < second.length) (sr : right < second.length)
    (other : truncate16 first[left].output =
      truncate16 second[left].output)
    (same : (slParentOrigin p height index left right).eval k first =
      (slParentOrigin p height index left right).eval k second) :
    truncate16 first[right].output = truncate16 second[right].output := by
  rw [sl_parent_exact k first p height index left right fl fr,
    sl_parent_exact k second p height index left right sl sr] at same
  have payload := List.append_cancel_left same
  have otherBytes := congrArg Subtype.val other
  rw [otherBytes] at payload
  exact Subtype.ext (List.append_cancel_left payload)

end Shrincs.Security.ROM.FirstHidden
