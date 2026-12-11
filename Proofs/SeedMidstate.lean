import Proofs.CostPrimitives

namespace Shrincs.Cost
open LeanSVM.Sha256

private theorem parse_boundary (words : Nat) (pre tail : Bytes) (acc : List UInt32)
    (len : pre.length = 4*words) :
    parse16WordsRev words (pre ++ tail) acc = ((parse16WordsRev words pre acc).1, tail) := by
  induction words generalizing pre acc with
  | zero => have : pre = [] := by simpa using len
            simp [this, parse16WordsRev]
  | succ n ih =>
    cases pre with
    | nil => simp at len
    | cons a pre =>
      cases pre with
      | nil => simp [Nat.mul_succ] at len
      | cons b pre =>
        cases pre with
        | nil => simp [Nat.mul_succ] at len
        | cons c pre =>
          cases pre with
          | nil => simp [Nat.mul_succ] at len
          | cons d rest =>
            simp only [List.cons_append, parse16WordsRev]
            apply ih
            simp at len
            omega

/-- The one-time cost of producing this state is one compression per public seed. -/
def seedMidstate (seed : Node) := compressBlock initState (parse16WordsRev 16 (paddedSeed seed) []).1

/-- The reference hash can resume from a cached state with exactly one fewer
    compression. The final padded length still encodes the entire message. -/
theorem resume_seed (seed : Node) (tail : Bytes) :
    let bs := paddedSeed seed ++ tail
    LeanSVM.Sha256.hash bs = stateToBytes (compressBlocks (blocks bs.length - 1) ((pad bs).drop 64) (seedMidstate seed)) := by
  let pre := paddedSeed seed
  let bs := pre ++ tail
  have prefixEq : pad bs = pre ++ (pad bs).drop 64 := by
    simp only [bs, pad, List.append_assoc, List.drop_left' (show pre.length = 64 from padded_length seed)]
  have len := blocks_eq_compressions bs
  have pos : 0 < blocks bs.length := by simp [blocks, bs, pre]
  change stateToBytes (compressBlocks ((pad bs).length/64) (pad bs) initState) = _
  conv => lhs; rw [← len, show blocks bs.length = (blocks bs.length-1)+1 by omega, compressBlocks]
  have read : parse16WordsRev 16 (pad bs) [] =
      ((parse16WordsRev 16 pre []).1, (pad bs).drop 64) := by
    conv => lhs; rw [prefixEq]
    exact parse_boundary 16 pre _ _ (padded_length seed)
  rw [read]
  rfl

end Shrincs.Cost
