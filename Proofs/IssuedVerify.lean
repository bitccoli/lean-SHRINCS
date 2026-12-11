import Proofs.Hybrid
import Proofs.VerificationTree
import Proofs.SampledReduction
import Model.SufCma

namespace Shrincs.Security

variable [HashSemantics]
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

/-- An issued response was returned by the actual combined signer on this
    secret key, with a concrete reservation and randomness choice. -/
def IssuedFromSigner (k : StatefulSecretKey) (z : Triple) : Prop :=
  ∃ counter randomness,
    Shrincs.sign z.message z.context k.bytes counter randomness =
      .ok z.signature

theorem run_issued_signed (k : StatefulSecretKey) (b : Budget) :
    ∀ fuel (t : Transcript) (a : Program) (u : Transcript)
      (x : Triple),
      (∀ z ∈ t.issued, IssuedFromSigner k z) →
      run k b fuel t a = some (u,x) →
      ∀ z ∈ u.issued, IssuedFromSigner k z := by
  intro fuel
  induction fuel with
  | zero =>
      intro t a u x prior done
      cases done
  | succ fuel ih =>
      intro t a u x prior done
      cases a with
      | finish candidate =>
          cases done
          exact prior
      | hash bs next =>
          simp only [run] at done
          split at done
          · exact ih _ _ _ _ (by simpa using prior) done
          · cases done
      | sign req next =>
          simp only [run] at done
          generalize reservation :
            (if req.reserve then Wallet.reserve k.layout t.wallet
              else (t.wallet, none)) = res at done ⊢
          split at done
          · cases done
          · rename_i quota
            cases signed : Shrincs.sign req.message req.context k.bytes
                (res.2.map (·.counter)) req.randomness with
            | error err =>
                simp only [signed] at done
                exact ih _ _ _ _ (by simpa using prior) done
            | ok sig =>
                simp only [signed] at done
                apply ih _ _ _ _ ?_ done
                intro z hz
                change z ∈ (⟨req.context, req.message, sig⟩ : Triple) :: t.issued at hz
                rcases List.mem_cons.mp hz with rfl | old
                · exact ⟨res.2.map (·.counter),req.randomness,signed⟩
                · exact prior z old

omit [HashSemantics] in
/-- The sampled game's final issued list contains only actual signer outputs. -/
theorem sampled_game_issued_signed
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {ok : Bool}
    {tr : Shared.Trace} {last : Shared.Table}
    (run : (ROM.game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,ok)),tr,last)) :
    letI : HashSemantics := ROM.world last
    ∀ z ∈ t.issued, IssuedFromSigner (keyFromTape l e) z := by
  letI : HashSemantics := ROM.world last
  have audited := ROM.sampled_audit run
  have readEq : (ROM.game l b A e r).read evalHash =
      (pk,some (t,x,ok)) := by
    rw [← Shared.audit_read]
    exact congrArg Prod.fst audited
  rw [ROM.result l b A e r,Shared.experiment_result l b A e r] at readEq
  cases played : play l b A e r with
  | none => simp [played] at readEq
  | some result =>
      obtain ⟨final,candidate⟩ := result
      simp only [played, Option.map_some, Prod.mk.injEq,
        Option.some.injEq] at readEq
      rcases readEq with ⟨rfl,rfl,rfl,_⟩
      exact run_issued_signed (keyFromTape l e) b
        (b.stateful+b.stateless+b.hash+1) {}
        (A r (keyFromTape l e).publicKey.bytes) final candidate
        (by simp) played

/-- Every response recorded by the adaptive signing game verifies under the
    generated key, even after arbitrary hash queries and failed sign attempts. -/
theorem run_issued_verifies (k : StatefulSecretKey) (valid : k.Consistent)
    (b : Budget) : ∀ fuel (t : Transcript) (a : Program) (u : Transcript)
      (x : Triple),
      (∀ z ∈ t.issued,
        Shrincs.verify z.message z.signature z.context k.publicKey.bytes = true) →
      run k b fuel t a = some (u,x) →
      ∀ z ∈ u.issued,
        Shrincs.verify z.message z.signature z.context k.publicKey.bytes = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro t a u x prior done
      cases done
  | succ fuel ih =>
      intro t a u x prior done
      cases a with
      | finish candidate =>
          cases done
          exact prior
      | hash bs next =>
          simp only [run] at done
          split at done
          · exact ih _ _ _ _ (by simpa using prior) done
          · cases done
      | sign req next =>
          simp only [run] at done
          generalize reservation :
            (if req.reserve then Wallet.reserve k.layout t.wallet
              else (t.wallet, none)) = res at done ⊢
          split at done
          · cases done
          · rename_i quota
            cases signed : Shrincs.sign req.message req.context k.bytes
                (res.2.map (·.counter)) req.randomness with
            | error err =>
                simp only [signed] at done
                exact ih _ _ _ _ (by simpa using prior) done
            | ok sig =>
                simp only [signed] at done
                have verified : Shrincs.verify req.message sig req.context
                    k.publicKey.bytes = true :=
                  Shrincs.sign_verifies _ _ _ _ _ _ k
                    (Shrincs.parse_secretKey k) valid signed
                apply ih _ _ _ _ ?_ done
                intro z hz
                change z ∈ (⟨req.context, req.message, sig⟩ : Triple) :: t.issued at hz
                rcases List.mem_cons.mp hz with rfl | old
                · exact verified
                · exact prior z old

/-- The generated key makes every issued response an opened, checked record. -/
theorem play_issued_checked (l : Layout) (b : Budget)
    (A : Adversary n) (e : Fin (2^384)) (r : Fin n)
    {t : Transcript} {x : Triple}
    (played : play l b A e r = some (t,x)) :
    ∀ z ∈ t.issued,
      (checked (keyFromTape l e).publicKey z).isSome := by
  let k := keyFromTape l e
  have valid : k.Consistent := by
    change (Shrincs.generateKey
      (⟨beBytes 16 (e.val / 2^256), beBytes_length ..⟩ : Node)
      (⟨beBytes 16 (e.val / 2^128), beBytes_length ..⟩ : Node)
      (⟨beBytes 16 e.val, beBytes_length ..⟩ : Node) l).Consistent
    exact Shrincs.generateKey_consistent ..
  have verified := run_issued_verifies k valid b
    (b.stateful+b.stateless+b.hash+1) {} (A r k.publicKey.bytes)
    t x (by simp) played
  intro z hz
  exact checked_of_verify k.publicKey z (verified z hz)

omit [HashSemantics] in
/-- The issued-list verification fact in the sampled ideal-oracle world. -/
theorem sampled_game_issued_checked
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {ok : Bool}
    {tr : Shared.Trace} {last : Shared.Table}
    (run : (ROM.game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,ok)),tr,last)) :
    letI : HashSemantics := ROM.world last
    ∀ z ∈ t.issued, (checked pk z).isSome := by
  letI : HashSemantics := ROM.world last
  have audited := ROM.sampled_audit run
  have readEq : (ROM.game l b A e r).read evalHash =
      (pk,some (t,x,ok)) := by
    rw [← Shared.audit_read]
    exact congrArg Prod.fst audited
  rw [ROM.result l b A e r,Shared.experiment_result l b A e r] at readEq
  cases played : play l b A e r with
  | none => simp [played] at readEq
  | some result =>
      obtain ⟨final,candidate⟩ := result
      simp only [played, Option.map_some, Prod.mk.injEq,
        Option.some.injEq] at readEq
      rcases readEq with ⟨rfl,rfl,rfl,_⟩
      exact play_issued_checked l b A e r played

omit [HashSemantics] in
theorem sampled_game_issued_opened
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {ok : Bool}
    {tr : Shared.Trace} {last : Shared.Table}
    (run : (ROM.game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,ok)),tr,last)) :
    letI : HashSemantics := ROM.world last
    ∀ z ∈ t.issued, ∃ o, opening pk z = some o := by
  letI : HashSemantics := ROM.world last
  intro z hz
  obtain ⟨o,checkedZ⟩ := Option.isSome_iff_exists.mp
    (sampled_game_issued_checked run z hz)
  unfold checked at checkedZ
  cases h : opening pk z with
  | none => simp [h] at checkedZ
  | some opened => exact ⟨opened,rfl⟩

theorem issued_checked_call_book
    {pk : StatefulPublicKey} {t : Transcript}
    {z : Triple} (issued : z ∈ t.issued)
    {o : Opening} (checkedZ : (checked pk z) = some o)
    {c : Call} (call : c ∈ (o.tree.eval pk.seed).calls) :
    c ∈ book pk t := by
  unfold book records
  apply List.mem_flatMap.mpr
  refine ⟨⟨z,o⟩,?_,call⟩
  exact List.mem_filterMap.mpr ⟨z,issued,by simp [checkedZ]⟩

theorem checked_some_opening {pk : StatefulPublicKey} {z : Triple}
    {o : Opening} (checkedZ : checked pk z = some o) :
    opening pk z = some o :=
  (Option.filter_eq_some_iff.mp checkedZ).1

end Shrincs.Security
