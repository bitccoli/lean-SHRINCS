import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Proofs.ZeroSfRoot
import Statements.StatelessZeroSfRoot
import Proofs.MultiKeyProfile
import Statements.MultiKeyProfile

namespace Shrincs.Tests.Phase13

run_elab
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  for name in [
      ``Security.ROM.ZeroSfRoot.read_zeroSfKeyGen,
      ``Security.ROM.ZeroSfRoot.stateful_ne_stateless_domain,
      ``Security.ROM.ZeroSfRoot.stateful_ne_slHmac_domain,
      ``Security.ROM.ZeroSfRoot.stateful_ne_slSelectInner_domain,
      ``Security.ROM.ZeroSfRoot.stateful_ne_slSelectOuter_domain,
      ``Security.ROM.ZeroSfRoot.verifyStateful_zeroSf_preimage_input,
      ``Security.ROM.ZeroSfRoot.zeroSf_stateful_branch_bound,
      ``Security.ROM.ZeroSfRoot.zeroSf_paddedSeed_domain_disjoint,
      ``Security.ROM.ZeroSfRoot.zeroSfWin_split,
      ``Security.ROM.ZeroSfRoot.zeroSf_stateful_and_badSeed_bound,
      ``Security.ROM.ZeroSfRoot.zeroSf_profile_bits_valid,
      ``Security.ROM.ZeroSfRoot.zeroSf_statelessOnly_of_stateless_branch,
      ``Security.MultiKey.signStep_sameNonDirect,
      ``Security.MultiKey.classicalRun_project_eq,
      ``Security.MultiKey.classicalWinner_project_wins,
      ``Security.MultiKey.decode_encode,
      ``Security.MultiKey.encode_decode,
      ``Security.MultiKey.mkWorlds_eq_tapes_countP,
      ``Security.MultiKey.bitcoin_multikey_rom_closed] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase13
