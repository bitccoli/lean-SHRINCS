import Proofs.OriginByteSources

namespace Shrincs.Security.ROM.FirstHidden
open Shared
attribute [local irreducible] released
variable [HashSemantics]

/-- A successful signing response cannot retract a previously released hash
    input as more calls are appended to the chronological trace. -/
theorem released_append_left (pk : StatefulPublicKey)
    (events : Schedule) (newer past : Trace) (input : Bytes)
    (known : released pk events past input = true) :
    released pk events (newer ++ past) input = true := by
  obtain ⟨event,member,clock,x,signed,source⟩ :=
    (released_iff pk events past input).mp known
  apply (released_iff pk events (newer ++ past) input).mpr
  refine ⟨event,member,?_,x,signed,source⟩
  simp only [List.length_append]
  omega

/-- No response can release an input before the signing interface begins. -/
theorem released_before_response_start (pk : StatefulPublicKey)
    (events : Schedule) (start : Nat) (past : Trace) (input : Bytes)
    (after : ∀ event ∈ events, start ≤ event.1)
    (early : past.length < start) :
    released pk events past input = false := by
  cases known : released pk events past input with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨event,member,clock,_,_,_⟩ :=
        (released_iff pk events past input).mp known
      have lower := after event member
      omega

/-- If the completed prefix contains only private calls, neither a direct
    hash request nor a signing response has made the input visible yet. -/
theorem invisible_before_response_start (pk : StatefulPublicKey)
    (events : Schedule) (start : Nat) (past : Trace) (input : Bytes)
    (after : ∀ event ∈ events, start ≤ event.1)
    (early : past.length < start)
    (onlyPrivate : ∀ entry ∈ past, ordinary entry.phase = false) :
    visible (released pk events) past input = false := by
  have noRelease := released_before_response_start pk events start past
    input after early
  have noDirect :
      (past.any fun entry => ordinary entry.phase && entry.input == input) =
        false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨entry,member,condition⟩ := List.any_eq_true.mp yes
    have role := onlyPrivate entry member
    simp [role] at condition
  simp [visible,noRelease,noDirect]

/-- Public knowledge from either a signing response or a direct hash query
    persists when later calls are prepended to the reversed trace. -/
theorem visible_append_left (pk : StatefulPublicKey)
    (events : Schedule) (newer past : Trace) (input : Bytes)
    (known : visible (released pk events) past input = true) :
    visible (released pk events) (newer ++ past) input = true := by
  simp only [visible,Bool.or_eq_true,List.any_append] at *
  rcases known with released | queried
  · exact Or.inl (released_append_left pk events newer past input released)
  · exact Or.inr (by simp [queried])

/-- The graph's first-visible marker remains valid at every later prefix.
    This makes first disclosure an irreversible chronological boundary. -/
theorem first_visible_persists {pk events tr i input n}
    (found : firstVisibleAt pk events tr i input = some n)
    (m : Nat) (later : n ≤ m) :
    visible (released pk events) (tr.take m).reverse input = true := by
  have first := (first_visible_sound found).2
  have splitTake : tr.take m = tr.take n ++ (tr.take m).drop n := by
    calc
      tr.take m = (tr.take m).take n ++ (tr.take m).drop n := by
        exact (List.take_append_drop n (tr.take m)).symm
      _ = tr.take n ++ (tr.take m).drop n := by
        simp [List.take_take, Nat.min_eq_left later]
  rw [splitTake,List.reverse_append]
  exact visible_append_left pk events
    ((tr.take m).drop n).reverse (tr.take n).reverse input first

theorem first_visible_none {pk events tr i input}
    (absent : firstVisibleAt pk events tr i input = none)
    (m : Nat) (within : m ≤ i) :
    visible (released pk events) (tr.take m).reverse input = false := by
  change (List.range (i+1)).find?
    (fun n => visible (released pk events) (tr.take n).reverse input) = none at absent
  have never := (List.find?_eq_none.mp absent) m
    (List.mem_range.mpr (by omega))
  exact Bool.eq_false_iff.mpr never

/-- The marker is present exactly when this row's input is visible by the
    corresponding prefix. This is an executable disclosure classification
    for an actual graph row, not an entropy or prediction bound. -/
theorem first_visible_iff_current {pk events tr i input} :
    (firstVisibleAt pk events tr i input).isSome = true ↔
      visible (released pk events) (tr.take i).reverse input = true := by
  cases found : firstVisibleAt pk events tr i input with
  | none =>
      have invisible := first_visible_none found i (Nat.le_refl _)
      simp [invisible]
  | some n =>
      have early := (first_visible_sound found).1
      have visible := first_visible_persists found i early
      simp [visible]

theorem row_visible_iff_marker {pk events seeds tr i node}
    (built : row pk events seeds tr i = some node) :
    node.firstVisible.isSome = true ↔
      visible (released pk events) node.before.reverse node.entry.input = true := by
  have facts := row_facts built
  rcases facts with ⟨_,hbefore,_,_,_,hfirst⟩
  rw [hbefore,hfirst]
  exact first_visible_iff_current

end Shrincs.Security.ROM.FirstHidden
