import Proofs.SignatureCodec
import Proofs.FreshDescent

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512
attribute [local irreducible] game keyProgram keyFromTape

theorem stateless_hmac_read_randomizer [HashSemantics]
    (k : StatefulSecretKey) (framed : Bytes) (rand : Option Node) :
    (Oracle.hmac (query .signing) (k.skPrf.val ++ List.replicate 48 0)
      ((rand.getD k.publicKey.seed).val ++ framed)).read evalHash =
      Stateless.randomizer k.skPrf (rand.getD k.publicKey.seed) framed := by
  simp [Oracle.hmac,Stateless.randomizer,Shared.read_bind,Shared.read_map,Shared.read_query,
    List.append_assoc]

/-- The randomizer word is explicitly present in a stateless signature. -/
theorem stateless_randomizer_eq_of_bytes [HashSemantics]
    (k : StatefulSecretKey) (framed : Bytes)
    (randL randR : Option Node)
    (same : (Stateless.sign k framed randL).bytes =
      (Stateless.sign k framed randR).bytes) :
    Stateless.randomizer k.skPrf (randL.getD k.publicKey.seed) framed =
      Stateless.randomizer k.skPrf (randR.getD k.publicKey.seed) framed := by
  have parsedL := parse_stateless_written (Stateless.sign k framed randL)
  have parsedR := parse_stateless_written (Stateless.sign k framed randR)
  have bodyEq : (Stateless.sign k framed randL).r.val ++
      ((Stateless.sign k framed randL).fors.val.flatMap Subtype.val ++
        (Stateless.sign k framed randL).ht.val.flatMap Subtype.val) =
      (Stateless.sign k framed randR).r.val ++
      ((Stateless.sign k framed randR).fors.val.flatMap Subtype.val ++
        (Stateless.sign k framed randR).ht.val.flatMap Subtype.val) := by
    simpa [Stateless.Signature.bytes] using same
  rw [bodyEq] at parsedL
  have sigEq : Stateless.sign k framed randL = Stateless.sign k framed randR :=
    Option.some.inj (parsedL.symm.trans parsedR)
  exact congrArg Stateless.Signature.r sigEq

/-- Once the wire randomizer agrees, every FORS and XMSS signer-tail input
    agrees, even if the two signing requests used different randomness. -/
theorem stateless_signer_tail_eq_of_bytes [HashSemantics]
    (k : StatefulSecretKey) (framed : Bytes)
    (randL randR : Option Node)
    (same : (Stateless.sign k framed randL).bytes =
      (Stateless.sign k framed randR).bytes)
    (a : Bytes) :
    StatelessSignerTail k framed randL a ↔
      StatelessSignerTail k framed randR a := by
  have rEq := stateless_randomizer_eq_of_bytes k framed randL randR same
  simp only [StatelessSignerTail,stateless_hmac_read_randomizer,rEq]

/-- Any two honest witnesses for one stateless wire use the same FORS and
    XMSS tail inputs. This avoids relying on the existential signer witness
    being the particular call recorded in the adaptive trace. -/
theorem stateless_tail_same_issued_wire [HashSemantics]
    (k : StatefulSecretKey) (z : Triple)
    (framedL framedR : Bytes) (randL randR : Option Node)
    (a : Bytes)
    (frameL : boundMessage z.context k.publicKey.sfRoot z.message = .ok framedL)
    (frameR : boundMessage z.context k.publicKey.sfRoot z.message = .ok framedR)
    (wireL : z.signature = (Stateless.sign k framedL randL).bytes)
    (wireR : z.signature = (Stateless.sign k framedR randR).bytes)
    (tailL : StatelessSignerTail k framedL randL a) :
    StatelessSignerTail k framedR randR a := by
  have sameFrame : framedL = framedR := by
    rw [frameL] at frameR
    exact Except.ok.inj frameR
  subst framedR
  exact (stateless_signer_tail_eq_of_bytes k framedL randL randR
    (wireL.symm.trans wireR) a).mp tailL

/-- The actual-game fresh operand lies in the tail of every honest signer
    witness for its issued wire, so choosing a different existential witness
    cannot lose the operand during schedule reconstruction. -/
theorem fresh_prequery_tail_all_honest_witnesses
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
    ∃ z a event, event ∈ bitcoinSchedule l b A e r ∧
      signed event = some z ∧
      ∀ framed rand,
        boundMessage z.context
          ((keyProgram l e).read evalHash).publicKey.sfRoot z.message = .ok framed →
        z.signature =
          (Stateless.sign ((keyProgram l e).read evalHash) framed rand).bytes →
        StatelessSignerTail ((keyProgram l e).read evalHash) framed rand a := by
  letI : HashSemantics := world last
  obtain ⟨_,a,_,z,framed,rand,event,_,_,_,_,mem,signedZ,frame,wire,tail,_⟩ :=
    fresh_prequery_stateless_tail_schedule run depth nonzero fresh
  refine ⟨z,a,event,mem,signedZ,?_⟩
  intro framed' rand' frame' wire'
  exact stateless_tail_same_issued_wire
    ((keyProgram l e).read evalHash) z framed framed' rand rand' a
    frame frame' wire wire' tail

end Shrincs.Security.ROM.FirstHidden
