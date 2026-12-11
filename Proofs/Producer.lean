import Proofs.SampledReduction

namespace Shrincs.Security.ROM
open Shared Replay

/-- An actual oracle invocation, including its phase and full digest. -/
def produces (tr : Trace) (y : Node) := tr.filter fun e => decide (truncate16 e.output = y)

theorem same_producer_input {tr : Trace} (unique : ¬ TraceConflict truncate16 tr)
    {e f : Entry} {y : Node} (he : e ∈ produces tr y) (hf : f ∈ produces tr y) : e.input = f.input := by
  obtain ⟨hm,hy⟩ := List.mem_filter.mp he
  obtain ⟨fm,fy⟩ := List.mem_filter.mp hf
  exact Classical.byContradiction fun ne => unique ⟨e,hm,f,fm,ne,(of_decide_eq_true hy).trans (of_decide_eq_true fy).symm⟩

/-- This event tests the disclosed target and candidate-supplied operand. Every
    producing invocation is indexed, including private PRF and chain calls, prior
    direct calls, and cached replays. No successful-verification predicate occurs. -/
def OperandMatch [HashSemantics] (pk : StatefulPublicKey) (t : Transcript) (x : Triple) (tr : Trace) :=
  ∃ o, opening pk x = some o ∧ ∃ y ∈ exposedTargets pk t, ∃ e ∈ produces tr y,
    Eligible pk t o e.input y ∧ ∀ f ∈ produces tr y, f.input = e.input

theorem operand_of_hit {p : Query α} {start out tr last}
    (run : p.sample start = some (out,tr,last)) {pk t x}
    (no : ¬ TraceConflict truncate16 tr)
    (hit : ∃ o, @opening (world last) pk x = some o ∧ @OpeningPreimage (world last) pk t o (tr.map Entry.input)) :
    @OperandMatch (world last) pk t x tr := by
  letI := world last
  obtain ⟨o,op,_,hm,hy,eligible⟩ := hit
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  have eq : Binding.Hash16 e.input = truncate16 e.output := by
    change truncate16 ((last.answers.lookup e.input).getD _) = _
    rw [(sample_lookup run).1 e he]; rfl
  rw [eq] at hy eligible
  have prod : e ∈ produces tr (truncate16 e.output) := List.mem_filter.mpr ⟨he,by simp⟩
  exact ⟨o,op,_,hy,e,prod,eligible,fun _ hf => same_producer_input no hf prod⟩

/-- Actual input immediately preceding a positive signing-chain disclosure.
    The result names the operand even when verification has already queried it. -/
theorem last_step (H : Bytes → Digest) (role : Phase) (addr : Nat → Node → Bytes) (j x n) :
    let step := fun i v => truncate16 <$> query role (addr i v)
    let p := WotsC.walk step j x (n+1)
    ∃ v, ∃ e ∈ (p.audit H).2, e.phase = role ∧ e.input = addr (j+n) v ∧
      truncate16 e.output = p.read H := by
  induction n generalizing j x with
  | zero =>
    exact ⟨x,⟨role,addr j x,H (addr j x)⟩,List.mem_cons_self,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨v,e,he,hr,hi,ho⟩ := ih (j+1) (truncate16 (H (addr j x)))
    exact ⟨v,e,List.mem_cons_of_mem _ he,hr,by simpa only [Nat.add_assoc,Nat.add_comm 1 n] using hi,ho⟩

/-- Traverse the signer's actual chain list to the addressed invocation. -/
theorem signing_predecessor (H : Bytes → Digest) (role : Phase) (secret : Nat → Query Node)
    (addr : Nat → Nat → Node → Bytes) (start ds i j y)
    (hd : ds[i]? = some (j+1))
    (hy : ((Oracle.chains secret (fun c k v => truncate16 <$> query role (addr c k v)) start ds).read H)[i]? = some y) :
    let p := Oracle.chains secret (fun c k v => truncate16 <$> query role (addr c k v)) start ds
    ∃ v, ∃ e ∈ (p.audit H).2, e.phase = role ∧ e.input = addr (start+i) j v ∧ truncate16 e.output = y := by
  induction ds generalizing i start with
  | nil => simp at hd
  | cons d ds ih =>
    simp only [Oracle.chains,shrincs_audit] at hy
    simp only [Oracle.chains,Replay.audit_bind]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hd hy
      subst d
      obtain ⟨v,e,he,hr,hi,ho⟩ := last_step H role (addr start) 0 ((secret start).read H) j
      exact ⟨v,e,List.mem_append_right _ (List.mem_append_left _ he),hr,by simpa using hi,ho.trans hy⟩
    | succ i =>
      obtain ⟨v,e,he,hr,hi,ho⟩ := ih (start+1) i hd hy
      exact ⟨v,e,List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)),hr,
        by simpa only [Nat.add_assoc,Nat.add_comm 1 i] using hi,ho⟩

end Shrincs.Security.ROM
