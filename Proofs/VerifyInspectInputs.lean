import Proofs.PublicReplay
import Proofs.VerificationTree
import Proofs.AuditCost

namespace Shrincs.Security.Replay
open Shared

/-- The replay walk is the byte-query walk used by both verifier branches. -/
theorem walk_eq_wots_query (seed : Node) (k : WotsKey)
    (c j : Nat) (v : Node) (n : Nat) :
    walk seed k c j v n =
      WotsC.walk (fun step x =>
        truncate16 <$> query .verification (stepInput seed k c step x)) j v n := by
  induction n generalizing j v with
  | zero => rfl
  | succ n ih =>
      simp only [walk,WotsC.walk]
      change Query.ask .verification (stepInput seed k c j v)
        (fun d => walk seed k c (j+1) (truncate16 d) n) =
        Query.ask .verification (stepInput seed k c j v)
          (fun d => WotsC.walk (fun step x =>
            truncate16 <$> query .verification (stepInput seed k c step x))
            (j+1) (truncate16 d) n)
      exact congrArg (Query.ask .verification (stepInput seed k c j v))
        (funext fun d => ih (j+1) (truncate16 d))

theorem tips_eq_endpoints_query (seed : Node) (k : WotsKey)
    (c : Nat) (ds : List Nat) (vs : List Node) :
    tips seed k c ds vs =
      WotsC.endpoints (fun c j v =>
        truncate16 <$> query .verification (stepInput seed k c j v)) c ds vs := by
  induction ds generalizing c vs with
  | nil =>
      cases vs <;> rfl
  | cons digit rest ih =>
      cases vs with
      | nil => rfl
      | cons v more =>
          simp only [tips,WotsC.endpoints,walk_eq_wots_query]
          rw [ih]

theorem sfStep_eq_query (seed : Node) (p : Position)
    (c j : Nat) (v : Node) :
    Oracle.sfStep (query .verification) seed p c j v =
      truncate16 <$> query .verification (stepInput seed (.sf p) c j v) := by
  rfl

theorem slStep_eq_query (seed : Node) (p : Position) (i : UInt32)
    (c j : Nat) (v : Node) :
    Oracle.slStep (query .verification) seed ⟨p,i.toNat⟩ c j v =
      truncate16 <$> query .verification (stepInput seed (.sl p i) c j v) := by
  simp [Oracle.slStep,Oracle.tweak,stepInput,UInt32.ofNat_toNat]

theorem sfTips_eq_oracle (seed : Node) (p : Position)
    (c : Nat) (ds : List Nat) (vs : List Node) :
    tips seed (.sf p) c ds vs =
      WotsC.endpoints (Oracle.sfStep (query .verification) seed p) c ds vs := by
  rw [tips_eq_endpoints_query]
  congr 1

theorem slTips_eq_oracle (seed : Node) (p : Position) (i : UInt32)
    (c : Nat) (ds : List Nat) (vs : List Node) :
    tips seed (.sl p i) c ds vs =
      WotsC.endpoints (Oracle.slStep (query .verification) seed ⟨p,i.toNat⟩) c ds vs := by
  rw [tips_eq_endpoints_query]
  congr 1
  funext c j v
  exact (slStep_eq_query seed p i c j v).symm

theorem sfParent_query (seed : Node) (parent : Position)
    (side : Bool) (base : Tree Node) (sibling : Node) :
    tree seed (packed (.hash (sfMerkle parent) side) [base,.input sibling]) =
      (tree seed base >>= fun v =>
        if side then parentHash (query .verification) seed parent sibling v
        else parentHash (query .verification) seed parent v sibling) := by
  have parent_query (left right : Node) :
      parentHash (query .verification) seed parent left right =
        truncate16 <$> query .verification
          (paddedSeed seed ++ addressBytes parent .tree ++
            (left.val ++ right.val)) := rfl
  cases side <;>
    simp [tree,forest,gate,makeBlock,packed,Forest.ofList,
      Op.call,Block.bytes,parent_query,sfMerkle,List.append_assoc]

/-- Replaying a stateful Merkle path executes the same public query program
    as the byte-level verifier's path climb. -/
theorem sfPath_tree_eq_rootFromPath (seed : Node) (p : Position)
    (base : Tree Node) (path : List Node) :
    tree seed (sfPath p base path) =
      (tree seed base >>= fun v =>
        rootFromPath (query .verification) seed p v path) := by
  induction path generalizing p base with
  | nil => simp [sfPath,rootFromPath]
  | cons sibling rest ih =>
      let parent : Position := ⟨p.height+1,p.index >>> 1⟩
      simp only [sfPath,rootFromPath]
      rw [ih]
      rw [sfParent_query]
      rw [bind_assoc]
      congr 1
      funext v
      by_cases side : (p.index &&& 1 == 0) = true <;> simp [side]

theorem forest_inputs_pure (seed : Node) (xs : List Node) :
    forest seed (Forest.ofList (xs.map Tree.input)) = pure xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      change (x :: ·) <$> forest seed (Forest.ofList (rest.map Tree.input)) =
        pure (x :: rest)
      rw [ih]
      rfl

theorem sfChainTree_query (seed : Node) (p : Position)
    (word : Node) (vs : List Node) :
    tree seed (chainTree (.sf p) (.input word) vs) =
      (do
        let tips ← WotsC.endpoints (Oracle.sfStep (query .verification) seed p)
          0 ((wotsDigits word).getD []) vs
        truncate16 <$> query .verification
          (paddedSeed seed ++ addressBytes p .wotsPk ++
            tips.flatMap Subtype.val)) := by
  simp only [tree,gate,makeBlock,chainTree,packed,
    Op.call,WotsKey.digits,WotsKey.address,Block.bytes,sfTips_eq_oracle]
  rw [← List.map_cons,forest_inputs_pure]
  simp

theorem slChainTree_query (seed : Node) (p : Position) (i : UInt32)
    (word : Node) (vs : List Node) :
    tree seed (chainTree (.sl p i) (.input word) vs) =
      (do
        let tips ← WotsC.endpoints
          (Oracle.slStep (query .verification) seed ⟨p,i.toNat⟩)
          0 (Stateless.twDigits word) vs
        truncate16 <$> query .verification
          (paddedSeed seed ++ statelessAddressBytes p (.wotsPk i) ++
            tips.flatMap Subtype.val)) := by
  simp only [tree,gate,makeBlock,chainTree,packed,
    Op.call,WotsKey.digits,WotsKey.address,Block.bytes,slTips_eq_oracle]
  rw [← List.map_cons,forest_inputs_pure]
  simp

end Shrincs.Security.Replay
