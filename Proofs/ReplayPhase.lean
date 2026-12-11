import Proofs.PublicReplay

namespace Shrincs.Security.Replay
open Shared

private def Public (p : Query α) : Prop :=
  ∀ H e, e ∈ (p.audit H).2 → e.phase = .verification

private theorem pure_public (a : α) : Public (.done a) := by
  intro _ _ h
  cases h

private theorem ask_public (a) : Public (query .verification a) := by
  intro _ e h
  simp [query,Query.audit] at h
  subst e
  rfl

private theorem bind_public {p : Query α} {f : α → Query β}
    (hp : Public p) (hf : ∀ a, Public (f a)) : Public (p >>= f) := by
  intro H e mem
  rw [audit_bind] at mem
  exact (List.mem_append.mp mem).elim (hp H e) (hf _ H e)

private theorem walk_public seed k c j x n : Public (walk seed k c j x n) := by
  induction n generalizing j x with
  | zero => exact pure_public _
  | succ n ih => exact bind_public (ask_public _) (fun d => ih _ _)

private theorem tips_public seed k c ds xs : Public (tips seed k c ds xs) := by
  induction ds generalizing c xs with
  | nil => exact pure_public _
  | cons d ds ih =>
    cases xs with
    | nil => exact pure_public _
    | cons x xs =>
      exact bind_public (walk_public _ _ _ _ _ _) (fun _ => bind_public (ih _ _) (fun _ => pure_public _))

private theorem make_public seed c : Public (makeBlock seed c) := by
  cases c with
  | raw => exact pure_public _
  | chains => exact bind_public (tips_public _ _ _ _ _) (fun _ => pure_public _)

private theorem gate_public seed c : Public (gate seed c) :=
  bind_public (make_public seed c) (fun _ => bind_public (ask_public _) (fun _ => pure_public _))

mutual
  private theorem tree_public seed : ∀ t, Public (tree seed t)
    | .input _ => pure_public _
    | .gate _ xs => bind_public (forest_public seed xs) (fun _ => gate_public _ _)
  private theorem forest_public seed : ∀ xs, Public (forest seed xs)
    | .nil => pure_public _
    | .cons x xs => bind_public (tree_public seed x)
      (fun _ => bind_public (forest_public seed xs) (fun _ => pure_public _))
end

theorem inspect_public pk x : ∀ H e, e ∈ ((inspect pk x).audit H).2 → e.phase = .verification := by
  unfold inspect
  split
  · exact pure_public _
  · split
    · apply bind_public (ask_public _)
      intro inner
      apply bind_public (ask_public _)
      intro outer
      apply bind_public (bind_public (ask_public _) (fun _ => pure_public _))
      intro value
      dsimp only
      split
      · split
        · exact bind_public (tree_public _ _) (fun _ => pure_public _)
        · exact pure_public _
      · exact pure_public _
    · exact pure_public _
  · split
    · exact bind_public (ask_public _) (fun _ =>
        bind_public (ask_public _) (fun _ => bind_public (tree_public _ _) (fun _ => pure_public _)))
    · exact pure_public _

theorem inspect_all_public pk xs : ∀ H e, e ∈ ((inspectAll pk xs).audit H).2 → e.phase = .verification := by
  induction xs with
  | nil => exact pure_public _
  | cons x xs ih => exact bind_public (inspect_public pk x) (fun _ => ih)

end Shrincs.Security.Replay
