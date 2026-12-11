import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Statements.Security
import Tests.StatelessVectors

namespace Shrincs.Tests.Phase7
open Security Shared StatelessVectors

private def draw (byte : UInt8) : Digest := ⟨List.replicate 32 byte,by simp⟩

-- The signer asks for an input that was queried before its signing request.
-- A different verification input uses the second draw. Repetitions still pay.
private def prequery : Query Bool := do
  let a ← query .direct [0]
  let b ← query .signing [0]
  let c ← query .verification [1]
  return a == b && b != c

private def cache : Bool := Id.run do
  let some (ok,tr,table) := prequery.sample ⟨[],[draw 1,draw 2]⟩ | return false
  let late := fun (_ : Trace) (r : Phase) (_ : Bytes) =>
    if r = .signing then [truncate16 (draw 1)] else []
  return ok && tr.length == 3 && table.answers.length == 2 && table.fresh.isEmpty &&
    charge .direct tr == 1 && charge .signing tr == 1 && charge .verification tr == 1 &&
    !freshHit late [] [] tr && (prequery.sample ⟨[],[draw 1]⟩).isNone

#guard cache

private def sampledHits : Nat := Id.run do
  let tapes := Grinding.draws [draw 1,draw 2] 2
  return tapes.countP fun tape => (prequery.sample ⟨[],tape⟩).any fun (_,tr,_) =>
    freshHit (fun _ _ _ => [truncate16 (draw 1)]) [] [] tr

#guard sampledHits == 3

private def compareWire (msg sig ctx key : Bytes) : Bool :=
  let (ok,tr) := (Oracle.verify (query .verification) msg sig ctx key).audit sha256
  let (result,cold) := Cost.verify .cold msg sig ctx key
  ok == result && charge .verification tr == cold && chargeAll tr == cold

#guard compareWire message stateful context publicKey
#guard compareWire message deterministic context publicKey
#guard compareWire message randomized context publicKey
#guard compareWire message [255] context publicKey
#guard compareWire message stateful (List.replicate 256 0) publicKey

-- A repeated disclosure in a row counts once. Two rows can be covered by
-- disclosures from different signatures at the same site.
#guard (Grinding.draws [0,1] 2).countP
  (ForestCoverage.accepts [fun x => [0,1].contains x,fun x => [1,1].contains x]) == 2

private def guesses : Concrete.Guesser := .ask (truncate16 (draw 1)) fun _ => .stop
#guard (Grinding.draws [draw 1,draw 2] 2).countP (fun tape =>
  Concrete.guessHit (tape.map truncate16) 1 guesses) == 3

private def machineChecks : Bool := Id.run do
  let code : List Machine.Op := [.hash .a .key,.finish .b .coins .a]
  let run := fun (advice fuel : Nat) => Machine.adversary code ⟨advice,fuel,48⟩ (0 : Fin 1) publicKey
  let .hash bytes next := run (Machine.codeSize code) 2 | return false
  let .finish x := next (draw 3) | return false
  let .finish noFuel := run (Machine.codeSize code) 0 | return false
  let .finish noAdvice := run (Machine.codeSize code - 1) 2 | return false
  let .finish loopEnd := Machine.adversary [.branchEq .a .b 0 0] ⟨5,4,48⟩ (0 : Fin 1) publicKey | return false
  return bytes == publicKey && x.signature == (draw 3).val && x.message == [0] &&
    noFuel.signature.isEmpty && noAdvice.signature.isEmpty && loopEnd.signature.isEmpty

#guard machineChecks

example (l b c) (A : Adversary n) (e : Concrete.Excess) (h : Concrete.PrimitiveAssumptions l b c A e) :
    winsCount l b A * 2^128 ≤ Concrete.count l b c A .overflow * 2^128 + samples n *
      (Concrete.numerator (Concrete.drawBudget b c) (Concrete.targetCount b) + e.preimage+e.prefixPair+e.selectorPair) :=
  Concrete.mixed_bound l b c A e h

run_elab
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  for name in [``Oracle.generateKey_sha256,``Oracle.sign_sha256,``Oracle.verify_sha256,
      ``Machine.adversary_bounded,``Concrete.machine_bound,``experiment_result,``verifier_cost,``repeated_inputs,``charge_partition,``winning_budget,
      ``sampled_fresh_targets,``sampled_collision_bound,``target_budget,``tw_antichain,
      ``chain_witness,``observed_endpoints,``Binding.digest_reuse,``stateful_digest_collision,
      ``ForestCoverage.covered_rows,``ForestCoverage.coverage_collision,``DigestSpace.prefix_fiber,
      ``DigestSpace.address_fiber,``DigestSpace.selection_uniform,``DigestSpace.fixed_history_digests,``DigestSpace.fixed_public_history,
      ``primitive_reduction,``replay_budget,``Concrete.archive_budget,``Concrete.hidden_guesses,
      ``Concrete.mixed_counts,``Concrete.mixed_bound,``Concrete.mixed_example,``Concrete.mixed_example_bound] do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase7
