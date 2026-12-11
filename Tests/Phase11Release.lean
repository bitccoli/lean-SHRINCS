import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Proofs.UxSlotRelease
import Proofs.SampledOneSign

namespace Shrincs.Tests.Phase11Release

run_elab
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  for name in [
      ``Security.Work.first_leaf_predigit_not_replayed,
      ``Security.Work.first_leaf_offpath_not_replayed,
      ``Security.stateful_suffix_address,
      ``Security.Work.keygen_divergence_unreleased_only,
      ``Security.Work.keygen_divergence_unreleased_bitcoin,
      ``Security.Work.first_leaf_predigit_unreleased,
      ``Security.ROM.FirstHidden.run_sign_counts_within,
      ``Security.ROM.FirstHidden.one_sign_schedule_length,
      ``Security.ROM.FirstHidden.one_sign_schedule_unique,
      ``Security.ROM.FirstHidden.bitcoinSchedule_unique,
      ``Security.ROM.FirstHidden.bitcoinSchedule_only,
      ``Security.ROM.FirstHidden.sampled_game_one_schedule_unique,
      ``Security.ROM.FirstHidden.sampled_game_one_schedule_only,
      ``Security.Work.first_leaf_predigit_unreleased_bitcoin] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase11Release
