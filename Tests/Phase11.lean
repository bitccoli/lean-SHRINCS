import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Proofs.UxSignResampling
import Proofs.StoppedCoupling
import Proofs.UxGameStoppedCoupling
import Proofs.FiberSplit
import Proofs.PrivatePrequeryAlias
import Proofs.ReleasedReplayStop
import Proofs.InspectAllOmit
import Proofs.JointStopped
import Proofs.VerifyInspectInputs
import Proofs.VerifiedReplayDedup
import Proofs.GameJointCoupling
import Proofs.JointBindCoupling
import Proofs.SeedCoupling
import Proofs.SeedSignerCache
import Proofs.SeedSignerOpening
import Proofs.BxSignCache
import Proofs.AdaptiveSignCoupling
import Proofs.SeedHmacCoupling
import Statements.ProfileStopped
import Tests.Phase11Release
import Tests.Phase11Causal

namespace Shrincs.Tests.Phase11
open Security Shared ROM FirstHidden

run_elab
  let allowed := [`propext,`Quot.sound,`Classical.choice]
  for name in [
      ``Work.generateKey_inputs_keygen,
      ``Work.keygen_divergences_isKeygen,
      ``Work.sfSignPrefix_not_keygen,
      ``Work.fxValue_read_addressWorld,
      ``Work.fxOpening_read_addressWorld_eq,
      ``Work.chain_read_addressWorld,
      ``Work.chains_read_addressWorld_eq,
      ``Work.ux_sfSign_resampling,
      ``Work.bx_roots_from_tape,
      ``Work.bx_keygen_public,
      ``Work.bx_public_same,
      ``Work.keygen_addresses_fixed_secrets,
      ``Work.sampled_keygen_addresses_fixed_secrets,
      ``Work.addressCache_eq_of_maps,
      ``Work.addressWorld_eq_of_maps,
      ``stopped_hit_mem_publicQueries,
      ``stoppedPublicQueries_length_le,
      ``canonical_fiber_bound,
      ``stopped_ordinary_prefix_comparable,
      ``stoppedPublicQueries_priv_bind,
      ``stoppedPublicQueries_priv_none,
      ``privOnly_sign,
      ``privOnly_generateKey,
      ``ordOnly_verify,
      ``ordOnly_finish,
      ``interact_finish_prefix_comparable,
      ``ux_stateful_game_stopped_coupling,
      ``draws_countP_split,
      ``draws_countP_of_fiber_bound,
      ``countP_any_indexed,
      ``draws_canonical_slot_bound,
      ``prequery_alias_same_input,
      ``prequery_alias_changed_input,
      ``prequery_alias_no_hidden_hit,
      ``prequery_alias_stopped_results_differ,
      ``stopped_done_of_released_trace,
      ``stopped_bind_done,
      ``joint_reuse_nonempty_past_counterexample,
      ``stopped_hit_implies_joint_stop,
      ``joint_stop_input_seen,
      ``joint_stop_mem_publicQueries,
      ``OrdOnly.bind_head,
      ``OrdOnly.bind_unit_tail,
      ``OrdOnly.sample_ordinary,
      ``joint_done_of_released_ordinary_trace,
      ``joint_done_of_seen_ordinary_trace,
      ``issued_replay_joint_done,
      ``joint_bind_done,
      ``jointPublicQueries_bind_done,
      ``joint_sample_stop_or_done,
      ``joint_bind_stop_in_prefix,
      ``issued_replay_input_released,
      ``issued_replay_stopped_done,
      ``responses_clock_le_interact,
      ``bitcoin_schedule_clock_le_interaction,
      ``sampled_game_schedule_clock_le_trace,
      ``sampled_game_issued_in_schedule,
      ``sampled_game_issued_before_replay_clock,
      ``finish_issued_replay_split,
      ``game_eq_before_issued_bind,
      ``issuedReplayAfter_read,
      ``sampled_game_before_issued_replay_split,
      ``sampled_game_issued_replay_no_hidden_hit,
      ``sampled_game_joint_stop_before_issued,
      ``actual_hit_joint_stop_before_issued,
      ``winning_hit_prefix_admitted,
      ``Replay.walk_eq_wots_query,
      ``Replay.tips_eq_endpoints_query,
      ``Replay.sfStep_eq_query,
      ``Replay.slStep_eq_query,
      ``Replay.sfTips_eq_oracle,
      ``Replay.slTips_eq_oracle,
      ``Replay.sfParent_query,
      ``Replay.sfPath_tree_eq_rootFromPath,
      ``Replay.forest_inputs_pure,
      ``Replay.sfChainTree_query,
      ``Replay.slChainTree_query,
      ``Replay.rawParent_query,
      ``Replay.addPath_tree_eq_climb,
      ``Replay.forsLeaf_query,
      ``Replay.forsParent_query,
      ``Replay.forestTrees_eq_oracle,
      ``Replay.forsRoot_tree_eq_recoverForest,
      ``Replay.forest_base_inputs,
      ``Replay.slChainTree_query_base,
      ``Replay.slParent_query,
      ``Replay.xmssLayer_tree_eq_oracle,
      ``Replay.hypertree_eq_layers,
      ``Replay.slTree_query_eq,
      ``Replay.selection_sites_keypair_bound,
      ``Replay.slTree_query_eq_all,
      ``Replay.selection_query_eq,
      ``Replay.stateless_inspect_eq_verifier_map,
      ``Replay.stateless_inspect_inputs_eq_verify,
      ``Replay.stateless_inspect_inputs_eq_verify_of_success,
      ``Replay.query_endpoints_read_length,
      ``Replay.query_endpoints_sized,
      ``Replay.stateful_inspect_inputs_eq_verify,
      ``Replay.stateful_inspect_inputs_eq_verify_of_success,
      ``Replay.inspect_inputs_eq_verify_of_success,
      ``verified_inspection_inputs_subset,
      ``verified_inspection_no_extra_cost,
      ``verified_inspection_no_extra_chunks,
      ``TableAway.private_fresh_pair,
      ``TableAway.private_cached_pair,
      ``joint_ordinary_query_pair,
      ``joint_private_fresh_query_pair,
      ``joint_private_cached_query_pair,
      ``jointPublicQueries_bind_not_done,
      ``jointPublicQueries_done_eq_trace,
      ``jointPublicQueries_bind_completed,
      ``jointPublicQueries_eq_stopped_of_ordinary,
      ``joint_ordinary_prefix_comparable,
      ``jointPublicQueries_priv_nil,
      ``jointPublicQueries_priv_bind_completed,
      ``jointPublicQueries_priv_bind_not_done,
      ``depth8_seed_keygen_coupled,
      ``depth8_seed_addressCache_same,
      ``depth8_seed_addressWorld_same,
      ``depth8_seed_keygen_cached_address_same,
      ``depth8_keygen_address_unique,
      ``fxValue_read_seed_pair,
      ``chain_read_seed_pair,
      ``chains_read_seed_pair,
      ``fxOpening_read_openingValues,
      ``fxOpening_read_seed_pair,
      ``depth8_seed_opening_cached_pair,
      ``ux_seed_first_chains_cached_pair,
      ``Work.bxChildPath_position,
      ``Work.bxPathValue_surjective,
      ``Work.bx_leaf_has_path,
      ``Work.bx_selected_has_path,
      ``Work.bx_leaf_reuses_tree,
      ``Work.bx_chains_reuse_tree,
      ``Work.bx_selected_chains_reuse_tree,
      ``bx_seed_selected_chains_cached_pair,
      ``SignRel.fresh_private_unseenL,
      ``SignRel.fresh_private_unseenR,
      ``SignRel.no_reuse_of_missL,
      ``SignRel.no_reuse_of_missR,
      ``SignRel.private_fresh_pair,
      ``SignRel.private_cached_pair,
      ``SignRel.private_same_pair,
      ``SignRel.private_same_joint_pair,
      ``SignRel.ordinary_pair,
      ``depth8_seed_initial_signRel,
      ``hmac_two_fresh_seed_pair,
      ``profile_stopped_bound_direct,
      ``bitcoin_stopped_profile_direct] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase11
