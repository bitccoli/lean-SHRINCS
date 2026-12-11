import Proofs.DisclosureSchedule
import Proofs.GameBudget

namespace Shrincs.Security.ROM.FirstHidden

variable [HashSemantics]
set_option exponentiation.threshold 512

/-- A completed interaction cannot exceed the two signing-attempt budgets. -/
theorem run_sign_counts_within {k : StatefulSecretKey} {b : Budget}
    {fuel : Nat} {t final : Transcript} {p : Program} {x : Triple}
    (runEq : run k b fuel t p = some (final,x))
    (startSf : t.stateful ≤ b.stateful)
    (startSl : t.stateless ≤ b.stateless) :
    final.stateful ≤ b.stateful ∧ final.stateless ≤ b.stateless := by
  induction fuel generalizing t p with
  | zero => cases runEq
  | succ n ih =>
      cases p with
      | finish => cases runEq; exact ⟨startSf,startSl⟩
      | hash bs next =>
          simp only [run] at runEq
          split at runEq
          · exact ih runEq startSf startSl
          · cases runEq
      | sign req next =>
          simp only [run] at runEq
          generalize er : (if req.reserve then Wallet.reserve k.layout t.wallet else
            (t.wallet,none)) = res at runEq
          split at runEq
          · cases runEq
          · rename_i ok
            have bounded :
                t.stateful + res.2.isSome.toNat ≤ b.stateful ∧
                t.stateless + res.2.isNone.toNat ≤ b.stateless := by
              simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Nat.not_lt] at ok
              exact ok
            exact ih runEq bounded.1 bounded.2

/-- A successful first-leaf-only game has at most one signing response.
    This bound counts successful replies, including a signing response on a
    run whose final forgery is rejected. -/
theorem one_sign_schedule_length {k : StatefulSecretKey} {b : Budget}
    {fuel : Nat} {p : Program} {final : Transcript} {x : Triple}
    (runEq : run k b fuel {} p = some (final,x))
    (one : b.stateful + b.stateless ≤ 1) (clock : Nat) :
    ((responses k b fuel {} p clock).filterMap signed).length ≤ 1 := by
  have account := (account runEq clock).1
  have issued := run_issued runEq (by decide)
  have counts := run_sign_counts_within runEq (by simp) (by simp)
  have length := congrArg List.length account
  simp only [List.length_append,List.length_reverse] at length
  omega

omit [HashSemantics] in
private theorem list_mem_unique {α : Type} {xs : List α} {a b : α}
    (short : xs.length ≤ 1) (ha : a ∈ xs) (hb : b ∈ xs) : a = b := by
  cases xs with
  | nil => cases ha
  | cons x xs =>
      cases xs with
      | nil => simp at ha hb; simp [ha,hb]
      | cons y ys => simp at short

/-- In a completed one-attempt game, any two successful schedule replies
    carry the same context/message/signature triple. -/
theorem one_sign_schedule_unique {k : StatefulSecretKey} {b : Budget}
    {fuel : Nat} {p : Program} {final : Transcript} {candidate : Triple}
    (runEq : run k b fuel {} p = some (final,candidate))
    (one : b.stateful + b.stateless ≤ 1) (clock : Nat)
    {event₁ event₂ : Nat × Reply} {x y : Triple}
    (mem₁ : event₁ ∈ responses k b fuel {} p clock)
    (mem₂ : event₂ ∈ responses k b fuel {} p clock)
    (signed₁ : signed event₁ = some x)
    (signed₂ : signed event₂ = some y) : x = y := by
  have short := one_sign_schedule_length runEq one clock
  have hx : x ∈ (responses k b fuel {} p clock).filterMap signed :=
    List.mem_filterMap.mpr ⟨event₁,mem₁,signed₁⟩
  have hy : y ∈ (responses k b fuel {} p clock).filterMap signed :=
    List.mem_filterMap.mpr ⟨event₂,mem₂,signed₂⟩
  exact list_mem_unique short hx hy

/-- The concrete Bitcoin response schedule inherits uniqueness of its
    successful signing reply whenever the usage budget admits one attempt. -/
theorem bitcoinSchedule_unique {l : Layout} {b : Budget}
    {A : Adversary n} {e : Fin (2^384)} {r : Fin n}
    {final : Transcript} {candidate : Triple}
    (runEq : play l b A e r = some (final,candidate))
    (one : b.stateful + b.stateless ≤ 1)
    {event₁ event₂ : Nat × Reply} {x y : Triple}
    (mem₁ : event₁ ∈ bitcoinSchedule l b A e r)
    (mem₂ : event₂ ∈ bitcoinSchedule l b A e r)
    (signed₁ : signed event₁ = some x)
    (signed₂ : signed event₂ = some y) : x = y := by
  let key := keyFromTape l e
  let start := ((Oracle.generateKey (Shared.query .keygen)
    key.skSeed key.skPrf key.publicKey.seed l).audit evalHash).2.length
  change event₁ ∈ responses key b
    (b.stateful+b.stateless+b.hash+1) {} (A r key.publicKey.bytes) start at mem₁
  change event₂ ∈ responses key b
    (b.stateful+b.stateless+b.hash+1) {} (A r key.publicKey.bytes) start at mem₂
  change run key b (b.stateful+b.stateless+b.hash+1) {}
    (A r key.publicKey.bytes) = some (final,candidate) at runEq
  exact one_sign_schedule_unique runEq one start mem₁ mem₂ signed₁ signed₂

theorem bitcoinSchedule_only {l : Layout} {b : Budget}
    {A : Adversary n} {e : Fin (2^384)} {r : Fin n}
    {final : Transcript} {candidate : Triple}
    (runEq : play l b A e r = some (final,candidate))
    (one : b.stateful + b.stateless ≤ 1)
    {anchor : Nat × Reply} {x : Triple}
    (member : anchor ∈ bitcoinSchedule l b A e r)
    (signedAnchor : signed anchor = some x) :
    ∀ event ∈ bitcoinSchedule l b A e r, ∀ y,
      signed event = some y → y = x := by
  intro event eventMem y signedY
  exact bitcoinSchedule_unique runEq one eventMem member signedY signedAnchor

end Shrincs.Security.ROM.FirstHidden
