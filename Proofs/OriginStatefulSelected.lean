import Proofs.OriginStatefulSigner

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- The actual stateful-signing trace carries constructor-selected sources,
    including every unsuccessful WOTS+C grinding candidate. -/
theorem pinned_stateful_sign_selected (r : Phase)
    (k : StatefulSecretKey) (loc : Location) (bound : Bytes)
    (H : Bytes → Digest) :
    let program := sfSignOriginQuery r k [] loc bound
    SelectedRows k [] (program.selectedAudit k [] H).2 ∧
      ((program.selectedAudit k [] H).1,
        (program.selectedAudit k [] H).2.map Prod.snd) =
          (Oracle.sfSign (query r) k loc bound).audit H := by
  let program := sfSignOriginQuery r k [] loc bound
  refine ⟨program.selectedAudit_sound k [] H
    (sf_sign_origin_sound r k [] loc bound),?_⟩
  rw [program.selectedAudit_erases k [] H]
  exact congrArg (fun q : Query (Except Error Bytes) => q.audit H)
    (sf_sign_origin_erases r k [] loc bound)

end Shrincs.Security.ROM.FirstHidden
