import Proofs.GameAllSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option exponentiation.threshold 512

/-- Agreement on the inputs visited by one adaptive execution is enough for
    the entire execution, including later branch choices, to agree. -/
theorem audit_eq_of_answers_on_trace (p : Query α)
    (H G : Bytes → Digest)
    (agree : ∀ e ∈ (p.audit H).2, H e.input = G e.input) :
    p.audit H = p.audit G := by
  induction p with
  | done value => rfl
  | ask role input next ih =>
    have head : H input = G input :=
      agree ⟨role,input,H input⟩ (by simp [Query.audit])
    have tail : ∀ e ∈ ((next (H input)).audit H).2,
        H e.input = G e.input := by
      intro e mem
      exact agree e (by simp [Query.audit,mem])
    simp only [Query.audit,← head,ih (H input) tail]

/-- Patching an unqueried input leaves the adaptive result and full trace
    unchanged, even when later queries depend on earlier hash replies. -/
theorem audit_eq_of_unqueried_patch (p : Query α)
    (H G : Bytes → Digest) (patched : Bytes)
    (away : ∀ input, input ≠ patched → H input = G input)
    (unqueried : ∀ e ∈ (p.audit H).2, e.input ≠ patched) :
    p.audit H = p.audit G := by
  exact audit_eq_of_answers_on_trace p H G
    (fun e mem => away e.input (unqueried e mem))

theorem read_eq_of_unqueried_patch (p : Query α)
    (H G : Bytes → Digest) (patched : Bytes)
    (away : ∀ input, input ≠ patched → H input = G input)
    (unqueried : ∀ e ∈ (p.audit H).2, e.input ≠ patched) :
    p.read H = p.read G := by
  have eq := audit_eq_of_unqueried_patch p H G patched away unqueried
  simpa only [audit_read] using congrArg Prod.fst eq

/-- A completed Bitcoin sample can be replayed under a patched hash function
    when the patched input was absent from its full game trace. -/
theorem sampled_game_unqueried_patch
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last))
    (G : Bytes → Digest) (patched : Bytes)
    (away : ∀ input, input ≠ patched → (world last).digest input = G input)
    (unqueried : ∀ row ∈ tr, row.input ≠ patched) :
    (game l b A e r).audit G = (out,tr) := by
  have same := audit_eq_of_unqueried_patch (game l b A e r)
    (world last).digest G patched away
  have initial := sampled_audit run
  have notVisited : ∀ row ∈ ((game l b A e r).audit (world last).digest).2,
      row.input ≠ patched := by
    rw [initial]
    exact unqueried
  exact (same notVisited).symm.trans initial

end Shrincs.Security.ROM.FirstHidden
