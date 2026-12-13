import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Proofs.SelectedDivergence
import Proofs.OriginShape
import Proofs.UxPatchedCausal
import Proofs.BxPatchedCausal

namespace Shrincs.Tests.Phase11Causal

run_elab
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  for name in [
      ``Security.ROM.FirstHidden.OriginExpr.eval_eq_of_no_secret,
      ``Security.ROM.FirstHidden.selected_input_divergence_names_patch,
      ``Security.ROM.FirstHidden.selected_rows_divergence_names_patch,
      ``Security.ROM.FirstHidden.keygenAtHeight_shape,
      ``Security.ROM.FirstHidden.keygenAtHeight_shape_secrets,
      ``Security.ROM.FirstHidden.pinned_keygen_selected_exprs,
      ``Security.ROM.FirstHidden.pinned_keygen_selected_exprs_secrets,
      ``Security.ROM.FirstHidden.pinned_keygen_sample_selected,
      ``Security.ROM.FirstHidden.sampled_keygen_selected_exprs_secrets,
      ``Security.ROM.FirstHidden.pinned_keygen_sample_divergence_source,
      ``Security.ROM.FirstHidden.ux_keygen_patched_output_agree,
      ``Security.ROM.FirstHidden.ux_keygen_patched_divergence_source,
      ``Security.ROM.FirstHidden.bx_keygen_patched_output_agree,
      ``Security.ROM.FirstHidden.bx_keygen_patched_divergence_source] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase11Causal
