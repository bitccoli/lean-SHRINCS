import Proofs.Phase8Bound
import Proofs.DisclosureSchedule

namespace Shrincs.Security.ROM.Profiles
open Shared FirstHidden

inductive Usage where | statefulOnly | statelessOnly | mixed | secondStateless | thirdStateless | fourthStateless | ninthStateless

def budget : Usage → Budget
  | .statefulOnly => stateful
  | .statelessOnly => stateless
  | .mixed => mixedUse
  | .secondStateless => repeatedSL
  | .thirdStateless => ⟨1,3,65536⟩
  | .fourthStateless => ⟨1,4,65536⟩
  | .ninthStateless => ⟨1,9,65536⟩

def layout : TreeShape → Layout | .ux => ux | .bx => bx

/-- (Maximum distinct oracle draws, exponent for the explicit ideal terms). -/
def certificate : TreeShape → Usage → Nat × Nat
  | .ux,.statefulOnly => (697659,89)
  | .bx,.statefulOnly => (951575,88)
  | .ux,.statelessOnly => (2317302,85)
  | .bx,.statelessOnly => (2444260,85)
  | .ux,.mixed => (2522398,85)
  | .bx,.mixed => (2776314,85)
  | .ux,.secondStateless => (4347137,57)
  | .bx,.secondStateless => (4601053,57)
  | .ux,.thirdStateless => (6171876,43)
  | .bx,.thirdStateless => (6425792,43)
  | .ux,.fourthStateless => (7996615,31)
  | .bx,.fourthStateless => (8250531,31)
  | .ux,.ninthStateless => (17120310,16)
  | .bx,.ninthStateless => (17374226,16)

set_option exponentiation.threshold 512
set_option maxRecDepth 4096
attribute [local irreducible] DigestSpace.domain Machine.adversary

/-- Units observable on every completed, budget-admitted play. Counting the
    direct calls separately allows a repeated or multi-block input. -/
theorem query_accounting [HashSemantics] {l b} {A : Adversary n} {e r t x}
    (played : play l b A e r = some (t,x))
    (admitted : within b (keyFromTape l e).publicKey t x = true) :
    let qs := (bitcoinSchedule l b A e r).flatMap direct
    qs.length ≤ t.direct ∧
      (qs.map (fun a => Cost.blocks a.length)).sum +
        (Cost.verify .cold x.message x.signature x.context (keyFromTape l e).publicKey.bytes).2 ≤ b.hash ∧
      t.stateful ≤ b.stateful ∧ t.stateless ≤ b.stateless := by
  let k := keyFromTape l e
  let gen := Oracle.generateKey (query .keygen) k.skSeed k.skPrf k.publicKey.seed l
  have h := (account played (gen.audit evalHash).2.length).2
  change (((bitcoinSchedule l b A e r).flatMap direct).map _).sum + 0 = t.direct at h
  rw [Nat.add_zero] at h
  have many (qs : List Bytes) : qs.length ≤ (qs.map (fun v => Cost.blocks v.length)).sum := by
    induction qs with
    | nil => exact Nat.le_refl 0
    | cons a xs ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      have : 1 ≤ Cost.blocks a.length := by unfold Cost.blocks; omega
      omega
  simp only [within,charged,Bool.and_eq_true,decide_eq_true_eq] at admitted
  exact ⟨h ▸ many _,by rw [h]; exact admitted.2,admitted.1⟩

/-- The concrete wire game uses the pinned SHA-256 interpreter, independent
    384-bit key entropy and a uniform private tape in Fin coins. A fresh
    verified triple wins subject to the two signing quotas and the charged
    cold SHA-256 compression budget. The caps include honest work and public
    replay when counting fresh ideal-oracle draws. -/
theorem bitcoin_profile (shape : TreeShape) (use : Usage) (coins : Nat)
    (code : List Machine.Op) (leak : Nat → Nat) (slack : Nat) :
    let l := layout shape
    let b := budget use
    let (q,bits) := certificate shape use
    let A := Machine.adversary (n := coins) code limits
    Work.drawCap l b = q ∧ b.hash = 65536 ∧
      idealNumerator l b * 2^bits < 2^256 ∧
      (KeyedPrediction l b A q leak → SHAComparison l b code limits coins slack →
        winsCount l b A * 2^256 ≤ samples coins * (idealNumerator l b + leakage leak * 2^128 + slack)) := by
  have values : Work.drawCap (layout shape) (budget use) = (certificate shape use).1 ∧
      (budget use).hash = 65536 ∧
      idealNumerator (layout shape) (budget use) * 2^(certificate shape use).2 < 2^256 := by
    cases shape <;> cases use <;> decide
  dsimp only
  exact ⟨values.1,values.2.1,values.2.2,fun keyed real => by
    rw [← values.1] at keyed
    simpa only [DigestSpace.domain_length] using machine_bound (layout shape) (budget use) code limits coins leak slack keyed real⟩

end Shrincs.Security.ROM.Profiles
