import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Statements.ProfileResidual
import Proofs.ResidualReleased
import Proofs.ResidualDomainSeparation
import Proofs.OpeningBlockSeparation
import Proofs.BookStatefulSite
import Proofs.BookStatelessSite
import Statements.ReleasedProfile
import Proofs.CanonicalStatelessWord
import Statements.ZeroSeedProfile
import Proofs.FreshOrigin
import Proofs.FreshInspectSeparation
import Proofs.FutureDrawFiber
import Proofs.CostChunkCounterexample
import Proofs.ChunkCostBound
import Proofs.FreshStatefulPhaseA
import Proofs.FreshSignerDispatch

namespace Shrincs.Tests.Phase12

run_elab
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  for name in [
      ``Security.ROM.FirstHidden.no_hit_residual_split,
      ``Security.ROM.FirstHidden.no_hit_residual_count,
      ``Security.ROM.FirstHidden.sampled_game_schedule_signed_issued,
      ``Security.Replay.gate_inputs_exact,
      ``Security.Replay.tree_inputs_exact,
      ``Security.Replay.inspect_input_source,
      ``Security.run_issued_verifies,
      ``Security.play_issued_checked,
      ``Security.sampled_game_issued_checked,
      ``Security.run_issued_signed,
      ``Security.sampled_game_issued_signed,
      ``Security.sampled_game_issued_opened,
      ``Security.issued_checked_call_book,
      ``Security.checked_some_opening,
      ``Security.ROM.FirstHidden.released_keygen_input_replay,
      ``Security.ROM.FirstHidden.no_hit_release_issued,
      ``Security.ROM.FirstHidden.released_operand_issued_cases,
      ``Security.ROM.FirstHidden.block_bytes_length,
      ``Security.ROM.FirstHidden.eligible_not_publicGrind,
      ``Security.ROM.FirstHidden.eligible_not_descriptor,
      ``Security.ROM.FirstHidden.released_operand_issued_replay_cases,
      ``Security.ROM.FirstHidden.released_operand_book_input,
      ``Security.ROM.FirstHidden.eligible_new_gate_book_suffix,
      ``Security.ROM.FirstHidden.block_step_singleton,
      ``Security.ROM.FirstHidden.valid_chains_block_ne_step,
      ``Security.ROM.FirstHidden.opening_block_ne_step,
      ``Security.ROM.FirstHidden.book_raw_step_is_suffix,
      ``Security.ROM.FirstHidden.eligible_new_gate_not_book_raw,
      ``Security.ROM.FirstHidden.step_input_same_key,
      ``Security.ROM.FirstHidden.released_operand_only_predecessor,
      ``Security.ROM.FirstHidden.released_operand_same_site_suffix,
      ``Security.ROM.FirstHidden.step_input_coordinates,
      ``Security.ROM.FirstHidden.predecessor_not_same_suffix,
      ``Security.ROM.FirstHidden.valid_chain_digit_bounds,
      ``Security.ROM.FirstHidden.released_operand_impossible_of_site_deterministic,
      ``Security.ROM.FirstHidden.logged_chain_signer_origin,
      ``Security.signStateful_parsed_position,
      ``Security.signer_result_shape,
      ``Security.issued_sf_position_selected,
      ``Security.reserve_fresh_position,
      ``Security.issued_wallet_reserve_step,
      ``Security.run_issued_wallet_inv,
      ``Security.sampled_game_issued_wallet_inv,
      ``Security.issued_position_unique,
      ``Security.opening_sf_call_position,
      ``Security.opening_sf_chains_unique,
      ``Security.sampled_book_stateful_site_deterministic,
      ``Security.hypertree_chains_site,
      ``Security.honest_layer_root_value,
      ``Security.honest_hypertree_chains,
      ``Security.sampled_game_public_key,
      ``Security.opening_sl_call_decoded,
      ``Security.issued_stateless_exact,
      ``Security.sampled_book_stateless_call_honest,
      ``Security.honest_slTree_chains,
      ``Security.layerSite_same_predecessor,
      ``Security.selected_fors_word_same_bottom,
      ``Security.selected_honest_words_same_site,
      ``Security.honest_slTree_same_site,
      ``Security.sampled_book_stateless_site_deterministic,
      ``Security.ROM.FirstHidden.sampled_book_site_deterministic,
      ``Security.ROM.FirstHidden.released_operand_zero_seed,
      ``Security.ROM.FirstHidden.releasedResidual_only_zero,
      ``Security.ROM.FirstHidden.releasedResidual_bound,
      ``Security.ROM.FirstHidden.fresh_prequery_honest_input,
      ``Security.ROM.FirstHidden.fresh_prequery_not_keygen,
      ``Security.ROM.FirstHidden.fresh_prequery_postkey_origin,
      ``Security.ROM.FirstHidden.eligible_not_book_raw,
      ``Security.ROM.FirstHidden.eligible_not_issued_inspect,
      ``Security.ROM.FirstHidden.fresh_prequery_signer_origin,
      ``Security.ROM.FirstHidden.eligible_ne_stateful_hmac_inner,
      ``Security.ROM.FirstHidden.eligible_ne_stateful_hmac_outer,
      ``Security.ROM.FirstHidden.eligible_not_stateful_hmac,
      ``Security.ROM.FirstHidden.eligible_not_stateful_messageHash,
      ``Security.ROM.FirstHidden.eligible_not_stateful_grind,
      ``Security.ROM.FirstHidden.eligible_not_stateful_prefix,
      ``Security.ROM.FirstHidden.stateful_body_inputs_subset_tree,
      ``Security.ROM.FirstHidden.stateful_sign_inputs_prefix_or_tree,
      ``Security.ROM.FirstHidden.stateful_prefix_digit_facts,
      ``Security.ROM.FirstHidden.ux_first_sign_inputs_prefix_or_tree,
      ``Security.ROM.FirstHidden.bx_selected_sign_inputs_prefix_or_tree,
      ``Security.ROM.FirstHidden.eligible_not_stateful_sign_of_tree_replay,
      ``Security.ROM.FirstHidden.eligible_not_ux_first_sign,
      ``Security.ROM.FirstHidden.eligible_not_bx_selected_sign,
      ``Security.ROM.FirstHidden.selected_sign_inputs,
      ``Security.ROM.FirstHidden.successful_stateful_dispatch,
      ``Security.ROM.FirstHidden.eligible_not_bx_dispatch,
      ``Security.ROM.FirstHidden.eligible_not_ux_first_dispatch,
      ``Security.ROM.FirstHidden.alignedPayloadChunks_length_le,
      ``Security.ROM.FirstHidden.alignedPayloadChunks_fiber,
      ``Security.ROM.FirstHidden.beforeFreshDraw_set,
      ``Security.ROM.FirstHidden.beforeFreshDraw_keys,
      ``Security.ROM.FirstHidden.beforeFreshDraw_public_distinct_le,
      ``Security.ROM.FirstHidden.beforeFreshDraw_aligned_fiber,
      ``Security.ROM.FirstHidden.beforeFreshDraw_fiber_le_index,
      ``Security.ROM.FirstHidden.beforeFreshDraw_sound,
      ``Security.ROM.FirstHidden.beforeFreshDraw_sample_row,
      ``Security.ROM.FirstHidden.beforeFreshDraw_fiber_le_budget,
      ``Security.ROM.FirstHidden.untyped_chunk_ratio_exceeds_three_point_two,
      ``Security.ROM.FirstHidden.inputChunks_le_four_blocks,
      ``Security.ROM.FirstHidden.alignedPayloadChunks_le_four_blocks,
      ``Security.ROM.FirstHidden.eraseDups_nodup_bytes,
      ``Security.ROM.FirstHidden.eraseDups_append_subset_perm,
      ``Security.ROM.FirstHidden.eraseDups_append_subset_cost,
      ``Security.ROM.FirstHidden.eraseDups_append_subset_chunks,
      ``Security.ROM.FirstHidden.alignedPayloadChunks_append_replay,
      ``Security.ROM.FirstHidden.bitcoin_profile_released_closed,
      ``Security.ROM.FirstHidden.selected_fors_buckets,
      ``Security.ROM.FirstHidden.honest_fors_word_fixed,
      ``Security.ROM.FirstHidden.honest_fors_word_same_site,
      ``Security.ROM.FirstHidden.honest_xmss_word_same_site,
      ``Security.ROM.FirstHidden.signLayers_cons_root,
      ``Security.ROM.FirstHidden.zero_low_word_count,
      ``Security.ROM.FirstHidden.zero_public_seed_iff,
      ``Security.ROM.FirstHidden.zero_public_seed_count,
      ``Security.ROM.FirstHidden.zero_public_seed_joint,
      ``Security.ROM.FirstHidden.released_residual_of_zero_seed,
      ``Security.ROM.FirstHidden.residual_of_split,
      ``Security.ROM.FirstHidden.profile_stopped_bound_split,
      ``Security.ROM.FirstHidden.bitcoin_stopped_profile_split] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase12
