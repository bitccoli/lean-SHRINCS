import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Statements.Security
import Tests.StatelessVectors

namespace Shrincs.Tests.Phase6
open Security StatelessVectors

private def triple (sig : Bytes) : Triple := ⟨context,message,sig⟩

-- Re-use of a signed message with a different valid signature is a strong forgery.
private def freshnessAndCost : Bool := Id.run do
  let some pk := StatefulPublicKey.parse publicKey | return false
  let issued : Transcript := {issued := [triple stateful], stateful := 1}
  let cheap : Budget := ⟨1,0,498⟩
  let noQueries : Transcript := {}
  return wins cheap pk noQueries (triple stateful) &&
    !wins {cheap with hash := 497} pk noQueries (triple stateful) &&
    !wins cheap pk issued (triple stateful) &&
    wins ⟨1,0,6000⟩ pk issued (triple deterministic) &&
    !(wins ⟨1,0,6000⟩ pk issued (triple deterministic.dropLast))

#guard freshnessAndCost

-- An invalid context still burns a reservation, the sealed wallet routes to the
-- stateless oracle, and a padded 56-byte direct SHA query costs two compressions.
private def oracleBudgets : Bool := Id.run do
  let .ok k := StatefulSecretKey.parse secretKey | return false
  let candidate := triple []
  let bad : Request := ⟨List.replicate 256 0,[],true,none⟩
  let a := Program.sign bad fun _ => .hash (List.replicate 56 0) fun _ => .finish candidate
  let lim : Budget := ⟨1,0,2⟩
  let some (t,_) := run k lim 3 {} a | return false
  let sealed : Transcript := {wallet := .sealed}
  let some (u,_) := run k ⟨0,1,2⟩ 3 sealed a | return false
  return t.issued.isEmpty && t.stateful == 1 && t.stateless == 0 &&
    t.wallet == .ready 1 && t.direct == 2 &&
    u.issued.isEmpty && u.stateful == 0 && u.stateless == 1 && u.wallet == .sealed &&
    (run k ⟨0,1,2⟩ 3 {} a).isNone && (run k lim 3 sealed a).isNone &&
    (run k ⟨1,0,1⟩ 3 {} a).isNone

#guard oracleBudgets

-- Both Python fixtures reconstruct the public commitment and original wire bytes.
private def opens (sig : Bytes) : Bool := Id.run do
  let some pk := StatefulPublicKey.parse publicKey | return false
  let some o := checked pk (triple sig) | return false
  return o.header.prefix o.tree.leaves == sig

#guard opens stateful
#guard opens deterministic

example (l : Layout) (b : Budget) (A : Adversary coins) (H : HashBounds)
    (h : HashAssumptions l b A H) :
    winsCount l b A * H.scale ≤ samples coins * totalLoss H b :=
  mixed_forgery_bound l b A H h

-- Enumerate two searches with two possible outputs per counter. The second
-- search reuses the first counter output observed in the preceding search.
private def twoRoundCounts : Nat × Nat := Id.run do
  let rejected := List.replicate 32 0
  let accepted := List.replicate 16 15 ++ List.replicate 16 0
  let rounds := Grinding.draws (Grinding.draws [rejected,accepted] 2) 2
  let adaptive := Grinding.anyExhausted Option.toList (fun _ tape => tape.head?) none
  let worst := Grinding.anyExhausted (fun _ : Unit => [rejected]) (fun _ _ => ()) ()
  return (rounds.countP adaptive, rounds.countP worst)

#guard twoRoundCounts == (6,12)

run_elab
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  for decl in [``sample_count, ``Block.bytes_injective, ``WotsKey.address_inj, ``checked_of_verify,
      ``opening_bytes, ``opening_shape, ``opening_targets, ``tree_binding, ``tree_registered,
      ``extract_witness, ``book_budget, ``mixed_reduction, ``mixed_forgery_bound,
      ``indexed_forgery_bound, ``stateful_only_bound, ``stateless_only_bound,
      ``Grinding.count_accept, ``Grinding.bytes_outcome, ``Grinding.bip_word, ``Grinding.grind_observations,
      ``Grinding.distinct_grind_inputs, ``Grinding.failure_count, ``Grinding.ideal_grind_failure,
      ``Grinding.bip_counter_partition, ``Grinding.grind_partition, ``Grinding.conditioned_failure_count,
      ``Grinding.adaptive_failure_bound, ``Grinding.adaptive_union_bound, ``Grinding.bip_adaptive_example] do
    for axiomName in ← Lean.collectAxioms decl do
      unless allowed.contains axiomName do
        throwError "{decl} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase6
