import Proofs.SeedSwap
import Proofs.SeedCoupling

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Pair the two actual keygen rows at the same tape index. -/
def tracePairs (left right : Trace) : List (Bytes × Bytes) :=
  (left.zip right).map fun (l,r) => (l.input,r.input)

theorem pairedRows_tracePairs
    {left right : Trace} {sL sR : Table}
    (outputs : left.map Entry.output = right.map Entry.output)
    (cachedL : ∀ e ∈ left, sL.answers.lookup e.input = some e.output)
    (cachedR : ∀ e ∈ right, sR.answers.lookup e.input = some e.output) :
    PairedRows (tracePairs left right) sL sR := by
  induction left generalizing right with
  | nil =>
      intro aL aR member
      simp [tracePairs] at member
  | cons eL rest ih =>
      cases right with
      | nil => simp at outputs
      | cons eR more =>
          have sameOutput : eL.output = eR.output := by
            simpa using congrArg List.head? outputs
          have restOutputs : rest.map Entry.output = more.map Entry.output := by
            simpa using congrArg List.tail outputs
          have restCachedL : ∀ e ∈ rest,
              sL.answers.lookup e.input = some e.output := by
            intro e mem
            exact cachedL e (List.mem_cons_of_mem _ mem)
          have restCachedR : ∀ e ∈ more,
              sR.answers.lookup e.input = some e.output := by
            intro e mem
            exact cachedR e (List.mem_cons_of_mem _ mem)
          intro aL aR member
          change (aL,aR) ∈
            (eL.input,eR.input) :: tracePairs rest more at member
          rcases List.mem_cons.mp member with first | later
          · cases first
            exact ⟨eL.output,cachedL eL (List.mem_cons_self ..),
              sameOutput ▸ cachedR eR (List.mem_cons_self ..)⟩
          · exact ih restOutputs restCachedL restCachedR aL aR later

/-- A same-tape keygen output alignment initializes the paired cache rows.
    Showing that each right key equals `swapSecret` of its left key is a
    separate raw-input theorem. -/
theorem sampled_keygen_trace_pairs
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    {ds : List Digest} {k₁ k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Trace} {t₁ t₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂))
    (outputs : tr₁.map Entry.output = tr₂.map Entry.output) :
    PairedRows (tracePairs tr₁ tr₂) t₁ t₂ :=
  pairedRows_tracePairs outputs (sample_lookup run₁).1
    (sample_lookup run₂).1

/-- The same ideal tape supplies paired cached replies at every depth-eight
    keygen index for UXMSS and BXMSS. -/
theorem depth8_seed_keygen_trace_pairs
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : Work.bxKeygenDraws ≤ ds.length)
    {k₁ k₂ : StatefulSecretKey} {tr₁ tr₂ : Trace} {t₁ t₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂)) :
    PairedRows (tracePairs tr₁ tr₂) t₁ t₂ := by
  have outputs : tr₁.map Entry.output = tr₂.map Entry.output := by
    cases shape : layout.shape with
    | ux =>
        have len : Work.uxKeygenDraws ≤ ds.length := by
          dsimp [Work.uxKeygenDraws,Work.bxKeygenDraws] at *
          omega
        have first := Work.ux_keygen_output_trace sk₁ prf₁ seed layout
          shape depth len run₁
        have second := Work.ux_keygen_output_trace sk₂ prf₂ seed layout
          shape depth len run₂
        exact first.trans second.symm
    | bx =>
        obtain ⟨_,_,_,_,run,outLen,_,first⟩ :=
          Work.bx_keygen_tape sk₁ prf₁ seed layout shape depth ds length
        rw [run₁] at run
        cases run
        obtain ⟨_,_,_,_,run,_,_,second⟩ :=
          Work.bx_keygen_tape sk₂ prf₂ seed layout shape depth ds length
        rw [run₂] at run
        cases run
        exact first.trans second.symm
  exact sampled_keygen_trace_pairs sk₁ sk₂ prf₁ prf₂ seed layout
    run₁ run₂ outputs

end Shrincs.Security.ROM.FirstHidden
