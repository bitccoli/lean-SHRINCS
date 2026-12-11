import Proofs.BookStatelessSite

namespace Shrincs.Security.ROM.FirstHidden
open Shrincs.Security

set_option exponentiation.threshold 512

/-- Every logged WOTS call at a shared key in the actual sampled Bitcoin
    game has the same word and chain values, across both signing paths. -/
theorem sampled_book_site_deterministic
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Shared.Trace} {last : Shared.Table}
    (run : (ROM.game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last)) :
    letI : HashSemantics := ROM.world last
    BookSiteDeterministic pk t := by
  letI : HashSemantics := ROM.world last
  intro key w vs w' vs' first second
  cases key with
  | sf p =>
      exact sampled_book_stateful_site_deterministic run first second
  | sl p keypair =>
      exact sampled_book_stateless_site_deterministic run first second

/-- The released no-hit operand residual can occur only when the 128-bit
    public seed is zero. -/
theorem released_operand_zero_seed
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Shared.Trace} {last : Shared.Table}
    (run : (ROM.game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (residual : letI : HashSemantics := ROM.world last
      ReleasedOperand pk t x tr last
        (released pk (bitcoinSchedule l b A e r))) :
    pk.seed.val = List.replicate 16 0 := by
  by_cases zero : pk.seed.val = List.replicate 16 0
  · exact zero
  · exact False.elim (released_operand_impossible_of_site_deterministic
      run residual zero (sampled_book_site_deterministic run))

end Shrincs.Security.ROM.FirstHidden
