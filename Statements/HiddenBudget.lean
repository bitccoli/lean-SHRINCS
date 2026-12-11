import Proofs.HiddenExposure
import Proofs.GameWork

namespace Shrincs.Security.ROM.FirstHidden
open Shared Grinding
set_option exponentiation.threshold 512
attribute [local irreducible] game DigestSpace.domain draws

private theorem sampled_length {p : Query α} {s x tr last} (run : p.sample s = some (x,tr,last))
    (release past) : (opportunities release p s past).length ≤ tr.length := by
  induction p generalizing s x tr last past with
  | done => cases run; exact Nat.le_refl 0
  | ask role a next ih =>
    simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨⟨d,u⟩,ans,⟨v,es,ft⟩,sub,eq⟩ := run
    cases eq
    have tail := ih d sub (⟨role,a,d⟩::past)
    dsimp only at tail
    cases hr : ordinary role <;> simp only [opportunities,ans,hr,ite_true,ite_false,
      Bool.false_eq_true,List.length_cons] <;> omega

def won (l b) (A : Adversary n) (e r) := onTape (game l b A e r) (fun out _ last => accepted b out last)

def winningRows (l b) (A : Adversary n) (e r ds) :=
  if won l b A e r ds then actualRows l b A e r ds else []

/-- Rejected candidates that stay within the accounting limits also fit
    the draw cap. This statement does not use freshness or verification success. -/
theorem admitted_rows {l b} {A : Adversary n} {e r ds pk t x ok tr last}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some ((pk,some (t,x,ok)),tr,last))
    (budget : @within (world last) b pk t x = true) :
    (actualRows l b A e r ds).length ≤ Work.drawCap l b := by
  letI := world last
  have au := sampled_audit run
  have out := congrArg Prod.fst au
  rw [audit_read] at out
  have limit := Work.admitted_calls out budget
  change ((game l b A e r).audit (world last).digest).2.length ≤ _ at limit
  rw [au] at limit
  simp only [actualRows,run]
  exact Nat.le_trans (sampled_length run _ _) limit

theorem winning_queries (l b) (A : Adversary n) (e r ds) :
    (winningRows l b A e r ds).length ≤ Work.drawCap l b := by
  unfold winningRows
  split
  · rename_i yes
    cases run : (game l b A e r).sample ⟨[],ds⟩ with
    | none => simp [won,onTape,run] at yes
    | some res =>
      obtain ⟨⟨pk,out⟩,tr,last⟩ := res
      letI := world last
      cases out with
      | none => simp [won,onTape,run,accepted] at yes
      | some res =>
        obtain ⟨t,x,ok⟩ := res
        cases ok with
        | false => simp [won,onTape,run,accepted] at yes
        | true =>
          have bud : within b pk t x = true ∧ t.fresh x = true := by simpa [won,onTape,run,accepted] using yes
          exact admitted_rows run bud.1
  · exact Nat.zero_le _

def winningGroups (l b) (A : Adversary n) (ws : List (Trial n)) :=
  groups (ws.flatMap (fun (e,r,ds) => winningRows l b A e r ds))

/-- A density certificate refers to the entire set of still-hidden operands,
    measured on adaptive, accepted, budget-admitted trials. No guess or hidden
    operand is treated as independent of its public history. -/
def Density (gs : List Group) (allowance : Nat) :=
  ∀ g ∈ gs, peak g.sets * 2^128 ≤ g.sets.length * allowance

theorem winning_first_hit (l b) (A : Adversary n) (ws : List (Trial n)) (allowance)
    (density : Density (winningGroups l b A ws) allowance) :
    ws.countP (fun (e,r,ds) => won l b A e r ds && actualHit l b A e r ds) * 2^128 ≤
      ws.length * Work.drawCap l b * allowance := by
  let rows := fun w : Trial n => winningRows l b A w.1 w.2.1 w.2.2
  have h := exposure_bound ws rows (fun (e,r,ds) => won l b A e r ds && actualHit l b A e r ds) (by
    rintro ⟨e,r,ds⟩ _ yes
    obtain ⟨win,hit⟩ := Bool.and_eq_true_iff.mp yes
    simp only [rows,winningRows,win,ite_true,actualRows]
    simp only [actualHit] at hit
    cases run : (game l b A e r).sample ⟨[],ds⟩ with
    | none => simp [run] at hit
    | some res => obtain ⟨out,tr,last⟩ := res; rw [run] at hit; exact hit_has_opportunity _ _ _ _ hit)
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  apply Nat.le_trans (density_bound _ _ _ density)
  apply Nat.mul_le_mul_right
  change ((groups (ws.flatMap rows)).map (fun g => g.sets.length)).sum ≤ _
  rw [group_size]
  clear h density
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have bound := winning_queries l b A w.1 w.2.1 w.2.2
    change (rows w).length ≤ _ at bound
    omega

private theorem partition (xs : List α) (event hit : α → Bool) :
    xs.countP event = xs.countP (fun x => event x && hit x) + xs.countP (fun x => event x && !hit x) := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : event x <;> cases v : hit x <;> simp [h,v] <;> omega

/-- Conditional Q*T/2^128 term in the actual mixed-path bound. The residual
    operand event is restricted to no-hit samples. Collision costs are those
    of the original sampled game. -/
theorem mixed_density (l b) (A : Adversary n) (e r q T)
    (density : Density (winningGroups l b A ((draws DigestSpace.domain q).map (fun ds => (e,r,ds)))) T) :
    let ds := draws DigestSpace.domain q
    let d := DigestSpace.domain.length
    ds.countP (won l b A e r) * d ≤
      ((d^q * Work.drawCap l b * T) / 2^128 +
        ds.countP (fun tape => onTape (game l b A e r) operand tape && !actualHit l b A e r tape))*d +
      d^q * (q*q*(2^128 + forestFiber b.stateless)) := by
  intro ds d
  have hit := winning_first_hit _ _ _ _ _ density
  simp only [List.countP_map,Function.comp_def,List.length_map,draws_length] at hit
  have pay := (Nat.le_div_iff_mul_le (by decide : 0 < 2^128)).mpr hit
  have residual := mixed_restricted l b A e r q (fun tape => !actualHit l b A e r tape)
  rw [partition ds (won l b A e r) (actualHit l b A e r),Nat.add_mul,Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right d pay) residual) (Nat.le_of_eq (Nat.add_assoc ..).symm)

end Shrincs.Security.ROM.FirstHidden
