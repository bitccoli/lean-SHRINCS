import Proofs.KeygenPhase

namespace Shrincs.Security.ROM.FirstHidden
open Shared

variable [HashSemantics]

/-- No byte edge within a sampled, private key-generation trace is explicitly
    public at its consumer call, provided responses begin after that trace.
    This does not assert statistical independence from the eventual roots. -/
theorem sampled_keygen_edges_not_explicitly_known
    (role : Phase) (privateRole : ordinary role = false)
    (sk prf seed : Node) (layout : Layout)
    (start : Table) {key : StatefulSecretKey}
    {trace : Trace} {last : Table}
    (run :
      (Oracle.generateKey (query role) sk prf seed layout).sample start =
        some (key,trace,last))
    (rows : List (OriginExpr × Entry))
    (selected : SelectedRows key [] rows)
    (projection : rows.map Prod.snd = trace)
    (events : Schedule)
    (after : ∀ event ∈ events, trace.length ≤ event.1) :
    ∀ edge ∈ selectedByteEdges key [] rows,
      edge.explicitlyKnown key.publicKey events trace.length trace = false := by
  intro edge member
  obtain ⟨consumer,found,_⟩ :=
    selected_byte_edges_consumer_valid key [] rows selected edge member
  have foundTrace : (trace)[edge.consumer]? = some consumer := by
    simpa only [List.nil_append,projection] using found
  have early : edge.consumer < trace.length :=
    (List.getElem?_eq_some_iff.mp foundTrace).1
  have onlyPrivate : ∀ entry ∈ trace.take edge.consumer,
      ordinary entry.phase = false := by
    intro entry inPrefix
    have inTrace : entry ∈ trace :=
      List.mem_of_mem_take inPrefix
    rw [sampled_generate_key_phase role sk prf seed layout start run
      entry inTrace]
    exact privateRole
  exact edge.not_explicitly_known_before_keygen
    key.publicKey events trace.length trace after early onlyPrivate

end Shrincs.Security.ROM.FirstHidden
