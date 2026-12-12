import Proofs.VerifyInspectInputs
import Proofs.ChunkCostBound

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

/-- A successful candidate's inspection uses exactly the verifier inputs. -/
theorem verified_inspection_inputs_subset [HashSemantics]
    (pk : StatefulPublicKey) (x : Triple)
    (ok : (Oracle.verify (query .verification)
      x.message x.signature x.context pk.bytes).read evalHash = true) :
    inputs evalHash (inspect pk x) ⊆
      inputs evalHash (Oracle.verify (query .verification)
        x.message x.signature x.context pk.bytes) := by
  rw [Replay.inspect_inputs_eq_verify_of_success pk x ok]
  intro a ha
  exact ha

/-- The second public pass contributes no new deduplicated SHA-256 charge. -/
theorem verified_inspection_no_extra_cost [HashSemantics]
    (pk : StatefulPublicKey) (x : Triple)
    (ok : (Oracle.verify (query .verification)
      x.message x.signature x.context pk.bytes).read evalHash = true) :
    ((((inputs evalHash (Oracle.verify (query .verification)
      x.message x.signature x.context pk.bytes)) ++
      inputs evalHash (inspect pk x)).eraseDups).map
        (fun a => Cost.blocks a.length)).sum =
      (((inputs evalHash (Oracle.verify (query .verification)
        x.message x.signature x.context pk.bytes)).eraseDups).map
          (fun a => Cost.blocks a.length)).sum := by
  exact eraseDups_append_subset_cost _ _
    (verified_inspection_inputs_subset pk x ok)

/-- The repeated inspection also adds no aligned 16-byte candidates. -/
theorem verified_inspection_no_extra_chunks [HashSemantics]
    (pk : StatefulPublicKey) (x : Triple)
    (ok : (Oracle.verify (query .verification)
      x.message x.signature x.context pk.bytes).read evalHash = true) :
    (((inputs evalHash (Oracle.verify (query .verification)
      x.message x.signature x.context pk.bytes)) ++
      inputs evalHash (inspect pk x)).eraseDups.flatMap inputChunks).length =
      ((inputs evalHash (Oracle.verify (query .verification)
        x.message x.signature x.context pk.bytes)).eraseDups.flatMap inputChunks).length := by
  exact eraseDups_append_subset_chunks _ _
    (verified_inspection_inputs_subset pk x ok)

end Shrincs.Security.ROM.FirstHidden
