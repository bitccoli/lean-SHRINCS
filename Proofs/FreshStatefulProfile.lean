import Proofs.FreshStatefulOnly
import Statements.ZeroSeedProfile

namespace Shrincs.Security.ROM.FirstHidden
open Shared DigestSpace
set_option exponentiation.threshold 512

/-- At depth eight, every no-stateless-quota fresh residual requires the
    all-zero public seed. This is pointwise over the actual sampled game. -/
theorem stateful_only_fresh_requires_zero
    (l : Layout) (b : Budget) (A : Adversary n) (w : Trial n)
    (depth : l.depth = 8) (noSl : b.stateless = 0)
    (fresh : freshResidual l b A w = true) :
    beBytes 16 w.1.val = List.replicate 16 0 := by
  classical
  have sampled : ((game l b A w.1 w.2.1).sample ⟨[],w.2.2⟩).any
      (fun (out,tr,last) => match out.2 with
        | some (t,x,true) => decide (FreshPrequery out.1 t x tr last)
        | _ => false) = true := by
    simp only [freshResidual,Bool.and_eq_true] at fresh
    exact fresh.2
  cases run : (game l b A w.1 w.2.1).sample ⟨[],w.2.2⟩ with
  | none => simp only [run,Option.any_none] at sampled; cases sampled
  | some result =>
      obtain ⟨out,tr,last⟩ := result
      obtain ⟨pk,result⟩ := out
      cases result with
      | none => simp only [run,Option.any_some] at sampled; cases sampled
      | some tx =>
          obtain ⟨t,x,ok⟩ := tx
          cases ok with
          | false => simp only [run,Option.any_some] at sampled; cases sampled
          | true =>
              have freshWitness : FreshPrequery pk t x tr last := by
                simpa only [run,Option.any_some,decide_eq_true_eq] using sampled
              have runEq : (game l b A w.1 w.2.1).sample ⟨[],w.2.2⟩ =
                some ((pk,some (t,x,true)),tr,last) := run
              by_cases zero : pk.seed.val = List.replicate 16 0
              · letI : HashSemantics := world last
                have pkEq : pk = (keyFromTape l w.1).publicKey :=
                  sampled_game_public_key runEq
                have seedEq := (keyFromTape_fields l w.1).2.2.2
                rw [pkEq,seedEq] at zero
                exact zero
              · cases shape : l.shape with
                | ux =>
                    exact (ux_stateful_only_no_fresh_prequery runEq shape depth noSl zero freshWitness).elim
                | bx =>
                    exact (bx_stateful_only_no_fresh_prequery runEq shape noSl zero freshWitness).elim

/-- The complete fresh-prequery allowance for either depth-eight stateful-only
    Bitcoin layout is the existing zero-public-seed probability, 2^-128. -/
theorem depth8_stateful_only_fresh_bound [HashSemantics]
    (l : Layout) (b : Budget) (A : Adversary n) (q : Nat)
    (depth : l.depth = 8) (noSl : b.stateless = 0) :
    (jointWorlds n q).countP (freshResidual l b A) * domain.length ≤
      total n q * 2^128 := by
  apply event_residual_of_zero_seed l n q (freshResidual l b A)
  intro w member residual
  have word := stateful_only_fresh_requires_zero l b A w depth noSl residual
  have seedEq := (keyFromTape_fields l w.1).2.2.2
  rw [seedEq]
  exact word

theorem bitcoin_stateful_only_fresh_bound [HashSemantics]
    (shape : TreeShape) (A : Adversary n) (q : Nat) :
    (jointWorlds n q).countP
      (freshResidual (Profiles.layout shape) (Profiles.budget .statefulOnly) A) *
        domain.length ≤ total n q * 2^128 := by
  have depth : (Profiles.layout shape).depth = 8 := by
    cases shape <;> decide
  have noSl : (Profiles.budget .statefulOnly).stateless = 0 := by decide
  exact depth8_stateful_only_fresh_bound
    (Profiles.layout shape) (Profiles.budget .statefulOnly) A q depth noSl

end Shrincs.Security.ROM.FirstHidden
