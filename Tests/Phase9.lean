import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Statements.HiddenBudget
import Statements.UxFirstHidden
import Statements.StoppedClassical
import Statements.QuantumHiddenSearch
import Proofs.PythonVerifier
import Proofs.KeyEntropy
import Proofs.PrivateDraws
import Statements.UxKeygenSecrecy
import Proofs.UxDrawPrivacy
import Proofs.NoHitRelease
import Statements.ProfileStopped
import Proofs.UnreleasedPredecessor
import Proofs.QuantumKeygen
import Proofs.QuantumAdaptive
import Proofs.QuantumSigningCoupling
import Proofs.QuantumUxDraw
import Scheme.PythonBase2b
import Proofs.SignCache
import Tests.StatefulVectors
import Tests.StatelessVectors
import Proofs.BitcoinWallet
import Statements.BitcoinProfiles
import Statements.QuantumTapes
import Model.MultiKeyClassical

namespace Shrincs.Tests.Phase9
open Security Shared ROM FirstHidden

private def digest (n : Nat) : Digest := ⟨beBytes 32 n,by simp⟩
private def two := [digest 0,digest 1]

/-- A hidden input depends on an earlier independent draw. One of the two
    possibilities is guessed. The unused suffix contributes its full mass. -/
private def experiment : Query Unit := do
  let d ← query .signing [1]
  let _ ← query .signing (if d == digest 0 then [2] else [3])
  let _ ← query .direct [2]
  pure ()

#guard hitMass two (fun _ _ => false) experiment [] [] 3 == 4
#guard hitMass two (fun _ a => a == [2]) experiment [] [] 3 == 0
#guard peak [[[1]],[[2]],[[3]],[[4]]] == 1
#guard peak [[[1],[1]],[[1]],[]] == 2
#guard ((throughFirst [⟨[0],[[1]]⟩,⟨[1],[[1]]⟩,⟨[2],[[2]]⟩]).map
  Opportunity.asked) == [[0],[1]]
#guard (List.range 12).map forestFiber ==
  [0,2^81,2^154,2^167,2^179,2^191,2^191,2^191,2^191,2^191,2^198,2^198]

open Quantum MultiKey

private def bitOracle (input : Bytes) := digest (if input == [1] then 1 else 0)
private def encode (i : Nat) : Bytes := [i.toUInt8]
private def xorGate : Gate 2 where
  act := lookup bitOracle encode 0 1 1 0
  linear := lookup_add bitOracle encode 0 1 1 0
  hadamardScale := false
  norm v := by simpa using lookup_norm bitOracle encode 0 1 1 0 v

private def interference : Experiment 2 1 1 :=
  .query xorGate (.gate (hadamard 1) (.split (mask 1) (mask_add 1) (mask_norm 1)
    (fun r => .prize (some (if r then 0 else 1)) 0)))

private def plusMinus : Wave 2 := ((1,-1),(1,-1))

#guard mass 2 plusMinus == 4
#guard (value false [0] interference).score plusMinus == 32
#guard (value true [0] interference).score plusMinus == 16
#guard (value false [1] interference).score plusMinus == 0
#guard (value true [1] interference).score plusMinus == 16
#guard (value false [0,1] interference).score plusMinus == 32

#guard PythonVerifier.verify StatefulVectors.uxMessage StatefulVectors.uxSig
  StatefulVectors.uxContext StatefulVectors.uxKey
#guard PythonVerifier.verify StatefulVectors.bxMessage StatefulVectors.bxSig
  StatefulVectors.bxContext StatefulVectors.bxKey
#guard PythonVerifier.verify StatelessVectors.message StatelessVectors.deterministic
  StatelessVectors.context StatelessVectors.publicKey
#guard PythonVerifier.verify StatelessVectors.message StatelessVectors.randomized
  StatelessVectors.context StatelessVectors.publicKey

run_elab
  let allowed := [`propext,`Quot.sound,`Classical.choice]
  for name in [``earlier_counter,``bitcoin_first_hit,``bitcoin_exposure,``density_bound,``bitcoin_coefficient,``mixed_hidden,
      ``winning_queries,``winning_first_hit,``mixed_density,``ux_admitted_certificate,``ux_winning_certificate,
      ``ux_independent_certificate,``ux_tape_collision,``ux_collision_free_certificate,
      ``serial_fresh,``audit_fresh_tape,``privateDraws,
      ``Work.ux_keygen_unique,``Work.ux_keygen_tape,
      ``Work.bx_tree_unique,``Work.bx_keygen_unique,
      ``Work.bx_keygen_audit_length,``Work.bx_keygen_tape,
      ``Work.ux_roots_from_tape,``Work.ux_keygen_public,
      ``Work.ux_blind_prf_input,``Work.ux_blind_prf_batch,``predecessor_not_released_by_suffix,
      ``Work.ux_nonroot_draw_public,``Work.ux_nonroot_prefix_guess,``Work.ux_nonroot_prefix_batch,
      ``no_hit_release_witness,``profile_stopped_bound,``profile_sha_bound,``bitcoin_stopped_profile,
      ``ux_stateful_record_unique,
      ``predecessor_released_by_other_suffix,``PythonBase2b.run_length,
      ``PythonBase2b.run_four_bytes,``PythonBase2b.run_four_node,
      ``PythonBase2b.run_pending_lt_eight,``PythonVerifier.stateful_source_digits,
      ``PythonBase2b.run_thirteen_shape,``PythonBase2b.run_thirteen_value,
      ``PythonBase2b.run_total_bound,``PythonBase2b.digitsNumber_injective,
      ``PythonVerifier.source_four_windows,``PythonVerifier.source_checksum_windows,
      ``PythonVerifier.source_fors_windows,``PythonBase2b.run_succ_take,
      ``PythonVerifier.source_stateless_selection_eq,
      ``Work.opening_reuses_tree,``Work.ux_first_chains_reuse_tree,
      ``play_distinct_seed_snapshots,``eight_public_seed_collision,``join_split_seed,``split_join_seed,``keyFromTape_split,``clear_iff_no_hit,``first_public_use,
      ``no_hit_operand_origin,``stopped_ensemble,``ux_stateful_stopped_bound,``ux_stateful_sha_bound,
      ``lookup_distance,``Hybrid.world_mass,``hybrid_distance,``eight_key_search,``keygen_imports,
      ``measured_distance,``adaptive_lookup_distance,``measured_lookup_distance,
      ``eight_keygen_input_incidence,``eight_keygen_query_search,
      ``query_read_agrees,``signing_response_agrees,``signing_step_agrees,
      ``ux_draw_address_incidence,``ux_draw_quantum_search,
      ``PythonVerifier.stateful_header,``PythonVerifier.stateless_fields_eq,``PythonVerifier.climb_eq,
      ``PythonVerifier.base_windows_eq,``PythonVerifier.recoverWots_eq,``PythonVerifier.verify_stateless_eq,``PythonVerifier.verify_translation,
      ``ForestCoverage.TwoDonor.many_donors,``ForestCoverage.TwoDonor.quota_weight,``Profiles.bitcoin_profile,
      ``BitcoinWallet.wire_verdict,``BitcoinWallet.distinct_commits,``BitcoinWallet.committed_refines,``BitcoinWallet.committed_verifies,
      ``lookup_norm,``pinch,``sign_refines,``compiled_budget,``compiled_depth,``score_cap,``bitcoin_normalized,``classical_refines,``classical_targets,``bitcoin_quantum_multi,``sum_worlds,``world_count,``finite_random_function] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase9
