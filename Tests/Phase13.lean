import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Proofs.ZeroSfRoot
import Proofs.ZeroSfKeyOnly
import Statements.StatelessZeroSfRoot
import Proofs.MultiKeyProfile
import Statements.MultiKeyProfile
import Model.Checksigmux
import Proofs.Checksigmux
import Proofs.RogueMbs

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
      ``Security.ROM.ZeroSfRoot.verifyStateless_preimage_input,
      ``Security.ROM.ZeroSfRoot.zeroSf_zeroQuery_win_cases,
      ``Security.ROM.ZeroSfRoot.zeroSf_zeroQuery_ideal_bound,
      ``Security.ROM.ZeroSfRoot.zeroSf_zero_query_bits_valid,
      ``Security.ROM.ZeroSfRoot.zeroSf_zero_query_rom_closed,
      ``Security.MultiKey.signStep_sameNonDirect,
      ``Security.MultiKey.classicalRun_project_eq,
      ``Security.MultiKey.classicalWinner_project_wins,
      ``Security.MultiKey.decode_encode,
      ``Security.MultiKey.encode_decode,
      ``Security.MultiKey.mkWorlds_eq_tapes_countP,
      ``Security.MultiKey.bitcoin_multikey_rom_closed,
      ``Checksigmux.reserved_flag_checksig_succeeds,
      ``Checksigmux.reserved_flag_checksigVerify_succeeds,
      ``Checksigmux.reserved_flag_checksigAdd_succeeds,
      ``Checksigmux.reserved_flag_checks_succeed,
      ``Checksigmux.defined_flag_requires_verify_and_budget,
      ``Checksigmux.execChecksigVerify_budget_strict_decrease,
      ``Checksigmux.execChecksigAdd_budget_strict_decrease,
      ``Checksigmux.sighash_default_rejected,
      ``Checksigmux.shrincs_fits_0xc2_not_0xc0,
      ``Checksigmux.shrincs_ctx_separation,
      ``Checksigmux.shrincs_0xc2_cold_cost,
      ``Security.RogueMbs.recoverLayers_append,
      ``Security.RogueMbs.layerSite_layer4,
      ``Security.RogueMbs.rogue_stateless_mbs_of_layer3_collision,
      ``Security.RogueMbs.wotsDigits_injective,
      ``Security.RogueMbs.zeroNode_not_wotsValid,
      ``Security.RogueMbs.rogue_stateful_mbs_of_grind_equal,
      ``Security.RogueMbs.table_prefix_fiber,
      ``Security.RogueMbs.adaptive_mbs_collision_bound,
      ``Security.RogueMbs.wotsValidNodeCount_exact,
      ``Security.RogueMbs.wotsValidNodeCount_ratio,
      ``Security.RogueMbs.domain_wotsValid_density] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase13
