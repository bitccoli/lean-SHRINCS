import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Proofs.OriginExpr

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
      ``ux_keygen_graph_fresh] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase10
