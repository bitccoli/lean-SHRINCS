import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Proofs.SourceStrength

namespace Shrincs.Tests.Phase10
open Security Shared ROM FirstHidden

private def digest (n : Nat) : Digest := ⟨beBytes 32 n,by simp⟩

#guard containsBytes [1,2,3,4] [2,3]
#guard !containsBytes [1,2,3,4] [2,4]
#guard parents [⟨.keygen,[9],digest 0⟩,
  ⟨.direct,(truncate16 (digest 0)).val,digest 1⟩] 1 == [0]

run_elab
  let allowed := [`propext,`Quot.sound,`Classical.choice]
  for name in [``containsBytes_of_prefix,``containsBytes_append_right,
      ``containsBytes_append_middle,``sf_step_predecessor,``sl_step_predecessor,
      ``sf_parent_children,``sl_parent_children,
      ``OriginExpr.reply_precedes,``hmac_inner_exact,``hmac_outer_exact,
      ``hmac_trace_sources,
      ``hmac_inner_secret,``hmac_outer_secret,``hmac_outer_reply,
      ``sf_chain_exact,``sf_chain_well_formed,``sf_parent_exact,
      ``sf_parent_well_formed,``sl_chain_exact,``sl_parent_exact,
      ``candidate_reply_precedes,
      ``sf_secret_seed_source,``sl_secret_seed_source,
      ``parent_precedes,``parent_has_matching_bytes,``first_visible_sound,
      ``first_visible_earliest,
      ``row_facts,``row_entry,``row_replay,``replay_has_prior,
      ``no_replay_of_unique,``actual_game_row,``keygen_graph_public_seed,
      ``ux_keygen_graph_fresh,
      ``traceSourced_append,``sourced_bind,``sourced_bind_produces,
      ``hmac_sourced,``sf_secret_sourced,``sl_secret_sourced,
      ``sf_walk_sourced,``sl_walk_sourced,
      ``sf_full_chain_sourced,``sl_full_chain_sourced,
      ``sourced_mapM_produces,``produced_nodes_origin,
      ``sf_leaf_sourced_produces,``sl_leaf_sourced_produces,
      ``sf_tree_sourced_produces,``sl_tree_sourced_produces,
      ``keygen_components_sourced,``generateKey_shape,
      ``keygenAtHeight_sourced,``keygenAtHeight_material,
      ``pinned_keygen_sourced,``sampled_pinned_keygen_sourced,
      ``sample_bind_trace,``game_keygen_prefix_sourced,
      ``hmac_pad_sourced,``hmac_pad_produces,
      ``message_hash_sourced,``message_hash_produces,
      ``grind_hash_sourced,``stateful_sign_prefix_sourced,
      ``selection_sourced,``stateless_sign_prefix_sourced,
      ``prior_digest_append,``grind_sourced,``stateful_grind_sourced,
      ``stateful_sign_through_grind_sourced,
      ``fx_opening_sourced,``sf_chain_length_sourced,
      ``sf_chains_sourced,``sf_sign_tail_sourced,
      ``sf_sign_sourced,``sampled_sf_sign_sourced,
      ``fors_secret_sourced_produces,``fors_hash_from_node_sourced_produces,
      ``fors_leaf_sourced_produces,``fors_parent_sourced_produces,
      ``fors_tree_sourced_produces,``fors_path_sourced,
      ``forsOpenAtHeight_pinned,``fors_open_at_height_sourced,
      ``fors_open_sourced,``fors_open_batch_at_height_sourced,
      ``fors_open_batch_sourced,
      ``stateless_sign_through_fors_at_height_sourced,
      ``stateless_sign_through_fors_sourced,
      ``sourced_cons_produces,``fors_path_sourced_produces,
      ``fors_open_at_height_produces,``fors_open_produces,
      ``sourced_mapM_lists_produces,``fors_open_batch_produces,
      ``all_produced_extend,``all_produced_take,``all_produced_drop,
      ``fors_climb_sourced_produces,``fors_forest_sourced_produces,
      ``recover_forest_sourced,
      ``read_fors_open_at_height_cons,``read_fors_open_cons,
      ``read_mapM_cons,``fors_batch_flatten_nonempty,
      ``forest_read_nonempty,``selection_indices_nonempty,
      ``recover_forest_from_batch_sourced,
      ``selection_then_recovery_sourced,
      ``sl_chain_length_sourced,``sl_chains_sourced_produces,
      ``sl_path_sourced_produces,``sl_climb_sourced_produces,
      ``sl_endpoints_sourced_produces,
      ``sl_wots_pk_from_nodes_sourced_produces,
      ``xmss_sourced_produces,``chain_read_length,
      ``endpoints_read_nonempty,``all_produced_concat,
      ``xmss_layer_block_sourced,
      ``sign_layers_at_height_sourced,``signLayersAtHeight_pinned,
      ``pinned_sign_layers_sourced,``stateless_tail_sourced,
      ``sl_sign_sourced,``sampled_sl_sign_sourced,
      ``sign_dispatch_sourced,``sampled_sign_dispatch_sourced,
      ``sampled_sign_prefix_in_bind,
      ``interact_sign_branch_shape,
      ``sampled_interact_sign_prefix_sourced,
      ``trace_sourced_at,``row_source_candidate,
      ``actual_graph_rows_sourced,``sampled_keygen_graph_rows_sourced,
      ``segment_take,``segment_get,``sourced_segment_at,
      ``row_source_of_local,``segment_row_source_candidate,
      ``all_game_sign_segments_sourced,``all_game_sign_segments_embedded,
      ``sampled_all_game_sign_segments,
      ``OriginExpr.eval_of_reply_agreement,
      ``OriginExpr.eval_ignores_unreferenced,
      ``OriginExpr.reply_agreement_of_prefix,``OriginExpr.eval_append,
      ``sampled_game_sign_segments,
      ``audit_eq_of_answers_on_trace,``audit_eq_of_unqueried_patch,
      ``read_eq_of_unqueried_patch,``sampled_game_unqueried_patch,
      ``supported_input_vacuous,``erased_seed_has_no_footprint,
      ``sk_seed_has_footprint,``sk_prf_has_footprint] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase10
