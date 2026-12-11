import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Proofs.StatefulInspectInputs

namespace Shrincs.Tests.Phase10Release

run_elab
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  for name in [
      ``Security.Work.stateful_inspect_inputs,
      ``Security.Work.keygen_stateful_inspect_in_tree,
      ``Security.Work.keygen_divergence_stateful_inspect_in_tree,
      ``Security.Work.sfPath_one_input_site,
      ``Security.Work.chainTree_input_site,
      ``Security.Work.first_leaf_keygen_release_sites] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase10Release
