import Model.HashTranscript

namespace Shrincs.Security

variable [HashSemantics]

omit [HashSemantics] in
private theorem op_inputs (op : Op) (xs : List Node) : ∀ x ∈ xs, x ∈ (op.call xs).inputs := by
  cases op with
  | hash a rev => cases rev <;> simp [Op.call,Call.inputs]
  | wots k => cases xs <;> simp [Op.call,Call.inputs]

omit [HashSemantics] in
private theorem op_inj (op : Op) {xs ys : List Node} (len : xs.length = ys.length)
    (h : op.call xs = op.call ys) : xs = ys := by
  cases op with
  | hash a rev => cases rev <;> simp_all [Op.call]
  | wots k => cases xs <;> cases ys <;> simp_all [Op.call]

/-- Trace-local collision freeness, applied only to calls made in these two evaluations. -/
def Align (seed : Node) (cs rs : List Call) :=
  ∀ c ∈ cs, ∀ r ∈ rs, c.output seed = r.output seed → c = r

private theorem Align.restrict {seed cs rs} (al : Align seed cs rs) {xs ys : List Call}
    (l : ∀ x ∈ xs, x ∈ cs) (r : ∀ y ∈ ys, y ∈ rs) : Align seed xs ys :=
  fun x hx y hy => al x (l x hx) y (r y hy)

private theorem arity (seed : Node) (xs ys : Forest Node) (eq : xs.shape = ys.shape) :
    (xs.eval seed).1.length = (ys.eval seed).1.length := by
  cases xs <;> cases ys <;> simp_all [Forest.shape,Forest.eval]
  apply arity
  exact eq.2
termination_by sizeOf xs

mutual
theorem tree_binding (seed : Node) (t u : Tree Node) (eq : t.shape = u.shape)
    (al : Align seed (t.eval seed).calls (u.eval seed).calls)
    (root : (t.eval seed).value = (u.eval seed).value) : t.leaves = u.leaves := by
  cases t with
  | input a => cases u with
    | input b => exact congrArg (fun n => [n]) root
    | gate _ _ => cases eq
  | gate op xs => cases u with
    | input _ => cases eq
    | gate op' ys =>
      obtain ⟨rfl, shapes⟩ := Tree.gate.inj eq
      have h := al _ List.mem_cons_self _ List.mem_cons_self root
      have v := op_inj op (arity seed xs ys shapes) h
      exact forest_binding seed xs ys shapes
        (al.restrict (fun _ => List.mem_cons_of_mem _) (fun _ => List.mem_cons_of_mem _)) v
termination_by sizeOf t

theorem forest_binding (seed : Node) (xs ys : Forest Node) (eq : xs.shape = ys.shape)
    (al : Align seed (xs.eval seed).2 (ys.eval seed).2)
    (v : (xs.eval seed).1 = (ys.eval seed).1) : xs.leaves = ys.leaves := by
  cases xs with
  | nil => cases ys <;> cases eq; rfl
  | cons t ts => cases ys with
    | nil => cases eq
    | cons u us =>
      obtain ⟨shape,shapes⟩ := Forest.cons.inj eq
      obtain ⟨head,tail⟩ := List.cons.inj v
      change _ ++ _ = _ ++ _
      rw [tree_binding seed t u shape (al.restrict (fun _ h => List.mem_append_left _ h)
        (fun _ h => List.mem_append_left _ h)) head,
        forest_binding seed ts us shapes (al.restrict (fun _ h => List.mem_append_right _ h)
        (fun _ h => List.mem_append_right _ h)) tail]
termination_by sizeOf xs
end

def Exposed (roots : List Node) (book : List Call) (x : Node) : Prop :=
  x ∈ roots ∨ ∃ r ∈ book, x ∈ r.inputs

def Registered (seed : Node) (roots : List Node) (book cs : List Call) :=
  ∀ c ∈ cs, Exposed roots book (c.output seed) → c ∈ book

mutual
theorem tree_registered (seed roots book) (t : Tree Node)
    (reg : Registered seed roots book (t.eval seed).calls) (hit : Exposed roots book (t.eval seed).value) :
    ∀ c ∈ (t.eval seed).calls, c ∈ book := by
  cases t with
  | input x => simp [Tree.eval]
  | gate op xs =>
    let row := op.call (xs.eval seed).1
    have found : row ∈ book := reg row List.mem_cons_self hit
    intro c hc
    rcases List.mem_cons.mp hc with rfl | sub
    · exact found
    · exact forest_registered seed roots book xs
        (fun a ha => reg a (List.mem_cons_of_mem _ ha))
        (fun x hx => Or.inr ⟨row,found,op_inputs op _ x hx⟩) c sub
termination_by sizeOf t

theorem forest_registered (seed roots book) (xs : Forest Node)
    (reg : Registered seed roots book (xs.eval seed).2) (hit : ∀ x ∈ (xs.eval seed).1, Exposed roots book x) :
    ∀ c ∈ (xs.eval seed).2, c ∈ book := by
  cases xs with
  | nil => simp [Forest.eval]
  | cons t ts =>
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact tree_registered seed roots book t (fun a ha => reg a (List.mem_append_left _ ha))
        (hit _ List.mem_cons_self) c h
    · exact forest_registered seed roots book ts (fun a ha => reg a (List.mem_append_right _ ha))
        (fun x hx => hit x (List.mem_cons_of_mem _ hx)) c h
termination_by sizeOf xs
end

end Shrincs.Security
