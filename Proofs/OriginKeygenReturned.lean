import Proofs.OriginSignSelected

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] keygenAtHeightOriginQuery
attribute [local irreducible] Oracle.generateKey

theorem pinned_keygen_same_material (H : Bytes → Digest) (r : Phase)
    (sk prf seed : Node) (layout : Layout) :
    let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
    SameMaterial frame
      ((Oracle.generateKey (query r) sk prf seed layout).read H) := by
  let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
  have h := keygenAtHeight_material H r sk prf seed layout Params.xmssHeight
  have pinned := keygenAtHeight_pinned r sk prf seed layout
  rw [← pinned]
  exact ⟨h.skSeed,h.skPrf,h.publicSeed⟩

theorem pinned_keygen_selected_returned (H : Bytes → Digest) (r : Phase)
    (sk prf seed : Node) (layout : Layout) :
    let gen := Oracle.generateKey (query r) sk prf seed layout
    let key := gen.read H
    ∃ rows : List (OriginExpr × Entry),
      SelectedRows key [] rows ∧ rows.map Prod.snd = (gen.audit H).2 := by
  let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
  let program := keygenAtHeightOriginQuery Params.xmssHeight r sk prf seed layout
  let gen := Oracle.generateKey (query r) sk prf seed layout
  let key := gen.read H
  have same := pinned_keygen_same_material H r sk prf seed layout
  have selected := pinned_keygen_selected r sk prf seed layout H
  refine ⟨(program.selectedAudit frame [] H).2,
    selectedRows_same_material same [] _ selected.1,?_⟩
  exact congrArg Prod.snd selected.2

theorem sampled_pinned_keygen_selected
    {sk prf seed : Node} {layout : Layout} {r : Phase}
    {ds : List Digest} {out : StatefulSecretKey}
    {tr : Trace} {last : Table}
    (run : (Oracle.generateKey (query r) sk prf seed layout).sample
      ⟨[],ds⟩ = some (out,tr,last)) :
    ∃ rows : List (OriginExpr × Entry),
      SelectedRows out [] rows ∧ rows.map Prod.snd = tr := by
  let H := (world last).digest
  let gen := Oracle.generateKey (query r) sk prf seed layout
  obtain ⟨rows,source,trace⟩ :=
    pinned_keygen_selected_returned H r sk prf seed layout
  have audited := sampled_audit run
  have readEq : gen.read H = out :=
    (audit_read H gen).symm.trans (congrArg Prod.fst audited)
  refine ⟨rows,readEq ▸ source,?_⟩
  rw [audited] at trace
  exact trace

end Shrincs.Security.ROM.FirstHidden
