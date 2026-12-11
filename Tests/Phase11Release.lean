import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Proofs.UxSlotRelease

namespace Shrincs.Tests.Phase11Release

run_elab
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  for name in [
      ``Security.Work.first_leaf_predigit_not_replayed,
      ``Security.Work.first_leaf_predigit_unreleased] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase11Release
