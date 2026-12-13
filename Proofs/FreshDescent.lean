import Proofs.FreshStatelessPrefix
import Proofs.SampledFreshIndex
import Proofs.InspectAllOmit

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512
attribute [local irreducible] game keyProgram keyFromTape

/-- The three remaining components of the actual stateless signer after
    HMAC and selection have been ruled out as eligible operands. -/
def StatelessSignerTail [HashSemantics]
    (k : StatefulSecretKey) (f : Bytes) (rand : Option Node)
    (a : Bytes) : Prop :=
  let r := (Oracle.hmac (query .signing)
    (k.skPrf.val ++ List.replicate 48 0)
    ((rand.getD k.publicKey.seed).val ++ f)).read evalHash
  let sel := (Oracle.selection (query .signing) k.publicKey r f).read evalHash
  let fsQuery := sel.indices.mapM
    (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed sel.bottom)
  let fs := fsQuery.read evalHash
  let root := (Oracle.recoverForest (query .signing)
    k.publicKey.seed sel fs.flatten).read evalHash
  a ∈ inputs evalHash fsQuery ∨
    a ∈ inputs evalHash
      (Oracle.recoverForest (query .signing)
        k.publicKey.seed sel fs.flatten) ∨
    a ∈ inputs evalHash
      (Oracle.signLayers (query .signing)
        k.publicKey.seed k.skSeed root sel.sites)

/-- An actual accepted fresh operand at nonzero public seed must come from
    FORS opening/recovery or one of the five XMSS signing layers. -/
theorem fresh_prequery_stateless_tail
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (depth : l.depth = 8)
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    (fresh : FreshPrequery pk t x tr last) :
    letI : HashSemantics := world last
    ∃ o a y z f rand, opening pk x = some o ∧
      y ∈ exposedTargets pk t ∧ Eligible pk t o a y ∧
      a ∉ inputs evalHash (keyProgram l e) ∧ z ∈ t.issued ∧
      boundMessage z.context
        ((keyProgram l e).read evalHash).publicKey.sfRoot z.message = .ok f ∧
      z.signature =
        (Stateless.sign ((keyProgram l e).read evalHash) f rand).bytes ∧
      StatelessSignerTail ((keyProgram l e).read evalHash) f rand a ∧
      FirstOrdinaryOperand tr a := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,opened,target,eligible,notKeygen,
    ⟨z,issued,f,rand,framed,wireEq,member⟩,firstOrd⟩ :=
    fresh_prequery_slSign_origin run depth nonzero fresh
  have pkEq := sampled_game_public_key run
  have keyEq : ((keyProgram l e).read evalHash).publicKey = pk := by
    simpa only [keyProgram_read] using pkEq.symm
  have seedNonzero : ((keyProgram l e).read evalHash).publicKey.seed.val ≠
      List.replicate 16 0 := by
    rw [keyEq]
    exact nonzero
  have eligibleK : Eligible ((keyProgram l e).read evalHash).publicKey t o a y := by
    rw [keyEq]
    exact eligible
  exact ⟨o,a,y,z,f,rand,opened,target,eligible,notKeygen,issued,framed,wireEq,
    eligible_stateless_signer_tail _ f rand eligibleK seedNonzero member,firstOrd⟩

/-- The honest stateless donor also appears at an actual response clock in
    the game's disclosure schedule. -/
theorem fresh_prequery_stateless_tail_schedule
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (depth : l.depth = 8)
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    (fresh : FreshPrequery pk t x tr last) :
    letI : HashSemantics := world last
    ∃ o a y z f rand event, opening pk x = some o ∧
      y ∈ exposedTargets pk t ∧ Eligible pk t o a y ∧
      a ∉ inputs evalHash (keyProgram l e) ∧
      event ∈ bitcoinSchedule l b A e r ∧ signed event = some z ∧
      boundMessage z.context
        ((keyProgram l e).read evalHash).publicKey.sfRoot z.message = .ok f ∧
      z.signature =
        (Stateless.sign ((keyProgram l e).read evalHash) f rand).bytes ∧
      StatelessSignerTail ((keyProgram l e).read evalHash) f rand a ∧
      FirstOrdinaryOperand tr a := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,z,f,rand,opened,target,eligible,notKeygen,issued,
    framed,wireEq,tail,firstOrd⟩ :=
    fresh_prequery_stateless_tail run depth nonzero fresh
  obtain ⟨event,mem,signedZ⟩ := sampled_game_issued_in_schedule run issued
  exact ⟨o,a,y,z,f,rand,event,opened,target,eligible,notKeygen,mem,signedZ,
    framed,wireEq,tail,firstOrd⟩

end Shrincs.Security.ROM.FirstHidden
