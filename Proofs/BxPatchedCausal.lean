import Proofs.OriginShape
import Proofs.KeygenAddresses

namespace Shrincs.Security.ROM.FirstHidden
open Shared Work

theorem bx_keygen_output_trace (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .bx) (depth : layout.depth = 8)
    {ds : List Digest} (length : bxKeygenDraws ≤ ds.length)
    {key : StatefulSecretKey} {trace : Trace} {last : Table}
    (run : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (key,trace,last)) :
    trace.map Entry.output = ds.take bxKeygenDraws := by
  obtain ⟨other,otherTrace,_,_,otherRun,_,_,outputs⟩ :=
    bx_keygen_tape sk prf seed layout shape depth ds length
  have same : trace = otherTrace :=
    congrArg (fun result : StatefulSecretKey × Trace × Table => result.2.1)
      (Option.some.inj (run.symm.trans otherRun))
  exact (congrArg (List.map Entry.output) same).trans outputs

/-- A single BXMSS keygen tape patch changes no other row output. -/
theorem bx_keygen_patched_output_agree (sk prf seed : Node)
    (layout : Layout) (shape : layout.shape = .bx)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : bxKeygenDraws ≤ ds.length)
    {keyL keyR : StatefulSecretKey} {traceL traceR : Trace}
    {lastL lastR : Table}
    (runL : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (keyL,traceL,lastL))
    (index : Nat) (replacement : Digest)
    (runR : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds.set index replacement⟩ = some (keyR,traceR,lastR)) :
    ∀ j, j ≠ index →
      (traceL[j]?).map Entry.output = (traceR[j]?).map Entry.output := by
  have left := bx_keygen_output_trace sk prf seed layout shape depth length runL
  have newLength : bxKeygenDraws ≤ (ds.set index replacement).length := by
    simpa using length
  have right := bx_keygen_output_trace sk prf seed layout shape depth newLength runR
  intro j away
  have h : index ≠ j := Ne.symm away
  have indexed : (traceL.map Entry.output)[j]? =
      (traceR.map Entry.output)[j]? := by
    rw [left,right,List.getElem?_take,List.getElem?_take,
      List.getElem?_set_ne h]
  simpa only [List.getElem?_map] using indexed

/-- Every changed raw input in a patched BXMSS keygen run names the patched
    digest reply in its constructor-selected source expression. -/
theorem bx_keygen_patched_divergence_source (sk prf seed : Node)
    (layout : Layout) (shape : layout.shape = .bx)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : bxKeygenDraws ≤ ds.length)
    {keyL keyR : StatefulSecretKey} {traceL traceR : Trace}
    {lastL lastR : Table}
    (runL : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (keyL,traceL,lastL))
    (index : Nat) (replacement : Digest)
    (runR : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds.set index replacement⟩ = some (keyR,traceR,lastR)) :
    let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
    let program := keygenAtHeightOriginQuery Params.xmssHeight
      Phase.keygen sk prf seed layout
    let rowsL := (program.selectedAudit frame [] (ROM.world lastL).digest).2
    let rowsR := (program.selectedAudit frame [] (ROM.world lastR).digest).2
    ∀ (j : Nat) (expr : OriginExpr) (leftRow rightRow : Entry),
      rowsL[j]? = some (expr,leftRow) →
      rowsR[j]? = some (expr,rightRow) →
      leftRow.input ≠ rightRow.input → index ∈ expr.replySources := by
  exact pinned_keygen_sample_divergence_source sk prf seed layout
    runL runR index
      (bx_keygen_patched_output_agree sk prf seed layout shape depth length
        runL index replacement runR)

end Shrincs.Security.ROM.FirstHidden
