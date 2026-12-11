import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Statements.ProfileResidual
import Proofs.ResidualReleased

namespace Shrincs.Tests.Phase12

run_elab
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  for name in [
      ``Security.ROM.FirstHidden.no_hit_residual_split,
      ``Security.ROM.FirstHidden.no_hit_residual_count,
      ``Security.ROM.FirstHidden.sampled_game_schedule_signed_issued,
      ``Security.ROM.FirstHidden.released_keygen_input_replay,
      ``Security.ROM.FirstHidden.no_hit_release_issued,
      ``Security.ROM.FirstHidden.residual_of_split,
      ``Security.ROM.FirstHidden.profile_stopped_bound_split,
      ``Security.ROM.FirstHidden.bitcoin_stopped_profile_split] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase12
