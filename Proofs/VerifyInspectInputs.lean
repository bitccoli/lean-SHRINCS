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

end Shrincs.Security.Replay
