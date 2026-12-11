import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Statements.VerificationCost
import Statements.Binding
import Proofs.SeedMidstate
import Tests.StatelessVectors

namespace Shrincs.Tests.Phase5

-- A single WOTS-TW chain vector attains each endpoint of the per-layer bound.
example : Cost.twSteps ⟨List.replicate 16 255, by simp⟩ = 45 := by decide
example : Cost.twSteps ⟨List.replicate 16 0, by simp⟩ = 510 := by decide

-- The next inner message block is charged when padding no longer fits.
#guard Cost.sfMsg (18+44) == 4 && Cost.sfMsg (18+45) == 5
#guard Cost.slMsg (18+53) == 4 && Cost.slMsg (18+54) == 5

open StatelessVectors
#guard Cost.verify .cached message stateful context publicKey == (true,255)
#guard Cost.verify .cold message stateful context publicKey == (true,498)
#guard Cost.verify .cached message (deterministic.dropLast) context publicKey == (false,0)
#guard Cost.verify .cached message deterministic context [] == (false,0)

-- Changes to theorem types or the dependencies of imported proofs fail the default build.
example (mode msg sig ctx pk) : (Cost.verify mode msg sig ctx pk).1 = verify msg sig ctx pk :=
  Cost.erase_cost mode msg sig ctx pk

example (msg sig ctx pk : Bytes) (hm : msg.length = 32) (hc : ctx.length = 0)
    (ok : (Cost.verify .cached msg sig ctx pk).1 = true) :
    let count := (Cost.verify .cached msg sig ctx pk).2
    let sl := sig.head? == some 255
    (if sl then 467 else 255) ≤ count ∧ count ≤ (if sl then 2792 else 509) :=
  ⟨(Cost.bip_ranges hm hc).2 ok, (Cost.bip_ranges hm hc).1⟩

example (seed p m m' c c' vs ws leaf)
    (a : WotsC.recover sha256 seed p m c vs = some leaf)
    (b : WotsC.recover sha256 seed p m' c' ws = some leaf) (diff : (m,c) ≠ (m',c')) :
    Binding.Collision (grindInput seed p m c) (grindInput seed p m' c') ∨
    (∃ xs ys, Binding.Collision (Binding.tipsInput seed p xs) (Binding.tipsInput seed p ys)) ∨
    Binding.ChainCollision seed p ∨ ∃ ds, WotsC.digitsAt seed p m c = some ds ∧ Binding.Preimage seed p 0 ds vs :=
  Binding.wots_binding _ _ _ _ _ _ _ _ _ a b diff

run_elab
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  for decl in [``Cost.verify_cost, ``Cost.bip_ranges, ``Cost.cold_ranges, ``Cost.resume_seed,
      ``Cost.stateful_run, ``Cost.stateless_run, ``Cost.blocks_eq_compressions, ``Cost.twSteps_bounds,
      ``Binding.chainInput_injective, ``Binding.addressed_domains_disjoint, ``Binding.fxmss_binding,
      ``Binding.xmss_binding, ``Binding.fors_binding, ``Binding.wots_binding,
      ``Binding.same_input_binding, ``Binding.grind_binding, ``Binding.stateful_opening,
      ``Binding.stateless_opening, ``Binding.frame_injective, ``Binding.message_binding] do
    for axiomName in ← Lean.collectAxioms decl do
      unless allowed.contains axiomName do
        throwError "{decl} depends on unexpected axiom {axiomName}"

end Shrincs.Tests.Phase5
