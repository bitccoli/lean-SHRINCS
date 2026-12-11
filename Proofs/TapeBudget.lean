import Proofs.GameWork

namespace Shrincs.Security.ROM
open Shared

/-- A completed run fits the shorter tape if the prefix even covers its raw
    invocation count. Cache hits can only leave additional draws unused. -/
theorem sample_prefix {p : Query α} {answers ds more x tr last}
    (run : p.sample ⟨answers,ds++more⟩ = some (x,tr,last)) (budget : tr.length ≤ ds.length) :
    ∃ rest, p.sample ⟨answers,ds⟩ = some (x,tr,⟨last.answers,rest⟩) ∧ last.fresh = rest++more := by
  induction p generalizing answers ds x tr last with
  | done =>
    cases run; exact ⟨ds,rfl,rfl⟩
  | ask role bs next ih =>
    simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨⟨d,u⟩,ans,⟨v,es,finalTable⟩,sub,eq⟩ := run
    cases eq
    cases lookup : answers.lookup bs with
    | some val =>
      simp only [Table.answer,lookup,Option.some.injEq,Prod.mk.injEq] at ans
      obtain ⟨rfl,rfl⟩ := ans
      obtain ⟨rest,part,suffix⟩ := ih _ sub (by simp only [List.length_cons] at budget; omega)
      exact ⟨rest,by simp [Query.sample,Table.answer,lookup,part],suffix⟩
    | none =>
      cases ds with
      | nil => simp at budget
      | cons hd tl =>
        simp only [Table.answer,lookup,List.cons_append,Option.some.injEq,Prod.mk.injEq] at ans
        obtain ⟨rfl,rfl⟩ := ans
        obtain ⟨rest,part,suffix⟩ := ih _ sub (by simpa only [List.length_cons,Nat.add_le_add_iff_right] using budget)
        exact ⟨rest,by simp [Query.sample,Table.answer,lookup,part],suffix⟩

/-- No successful budget-admitted run on any extension is lost to truncation.
    The verdict can be evaluated from the retained table alone. -/
theorem enough_tape {l b} {A : Adversary n} {e r ds more out tr last}
    (size : Work.drawCap l b ≤ ds.length)
    (run : (game l b A e r).sample ⟨[],ds++more⟩ = some (out,tr,last))
    (win : accepted b out last = true) :
    onTape (game l b A e r) (fun o _ s => accepted b o s) ds = true := by
  rcases out with ⟨pk,out⟩
  rcases out with _ | ⟨t,x,ok⟩
  · cases win
  cases ok with
  | false => cases win
  | true =>
    have bud := (Bool.and_eq_true_iff.mp win).1
    letI := world last
    have au := sampled_audit run
    change (game l b A e r).audit evalHash = _ at au
    have outEq := congrArg Prod.fst au
    rw [audit_read] at outEq
    have len := Work.admitted_calls outEq bud
    simp only [Work.calls,au] at len
    obtain ⟨rest,part,hrest⟩ := sample_prefix run (Nat.le_trans len size)
    exact (by simpa only [onTape,part,Option.any_some,accepted,world] using win)

end Shrincs.Security.ROM
