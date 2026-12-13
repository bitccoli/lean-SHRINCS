import Proofs.FreshSignerDispatch
import Proofs.SigningQuota
import Proofs.OneSignSchedule

namespace Shrincs.Security.ROM.FirstHidden

/-- A checked issued wire with the stateless tag contributes one donor. -/
theorem checked_stateless_mem_donors [HashSemantics]
    (pk : StatefulPublicKey) (t : Transcript) (z : Triple)
    (issued : z ∈ t.issued)
    (checkedZ : (checked pk z).isSome = true)
    (tag : z.signature.head? = some 255) :
    ∃ r ∈ donors pk t, r.triple = z := by
  obtain ⟨o,co⟩ := Option.isSome_iff_exists.mp checkedZ
  have right : o.challenge.isRight = true := by
    have op : opening pk z = some o := (Option.filter_eq_some_iff.mp co).1
    cases wire : z.signature with
    | nil => simp [wire] at tag
    | cons head tail =>
        have hd : head = 255 := by simpa [wire] using tag
        subst head
        simp only [opening,wire,decodeSignature] at op
        cases dec : parseStatelessBody tail with
        | none => simp [dec] at op
        | some s =>
            simp only [dec,Option.map_some,Option.bind_some] at op
            cases fr : boundMessage z.context pk.sfRoot z.message with
            | error err => simp [fr,Except.toOption] at op
            | ok f =>
                simp only [fr,Except.toOption,Option.bind_some,Option.some.injEq] at op
                cases op
                rfl
  refine ⟨⟨z,o⟩,?_,rfl⟩
  simp [donors,records,issued,co,right]

/-- The actual budgeted game cannot issue a checked stateless-tag response
    when its completed transcript has used zero stateless signing attempts. -/
theorem play_zero_stateless_issued_tag [HashSemantics]
    (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n)
    {t : Transcript} {x z : Triple}
    (played : play l b A e r = some (t,x))
    (zero : t.stateless = 0)
    (issued : z ∈ t.issued)
    (checkedZ : (checked (keyFromTape l e).publicKey z).isSome = true) :
    z.signature.head? ≠ some 255 := by
  intro tag
  have member := checked_stateless_mem_donors
    (keyFromTape l e).publicKey t z issued checkedZ tag
  obtain ⟨record,mem,_⟩ := member
  have played' : run (keyFromTape l e) b
      (b.stateful+b.stateless+b.hash+1) {}
      (A r (keyFromTape l e).publicKey.bytes) = some (t,x) := played
  have bound : (donors (keyFromTape l e).publicKey t).length ≤ t.stateless :=
    run_donors played' (by simp [donors,records])
  have positive := List.length_pos_of_mem mem
  omega

/-- The same zero-stateless conclusion holds in the sampled ideal-oracle
    execution used by the first-hidden and residual bounds. -/
theorem sampled_zero_stateless_issued_tag
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Shared.Trace} {last : Shared.Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (zero : t.stateless = 0)
    {z : Triple} (issued : z ∈ t.issued) :
    z.signature.head? ≠ some 255 := by
  letI : HashSemantics := world last
  have audited := sampled_audit run
  have readEq : (game l b A e r).read evalHash =
      (pk,some (t,x,true)) := by
    rw [← Shared.audit_read]
    exact congrArg Prod.fst audited
  rw [ROM.result l b A e r,Shared.experiment_result l b A e r] at readEq
  cases played : play l b A e r with
  | none => simp [played] at readEq
  | some result =>
      obtain ⟨final,candidate⟩ := result
      simp only [played,Option.map_some,Prod.mk.injEq,
        Option.some.injEq] at readEq
      rcases readEq with ⟨rfl,rfl,rfl,_⟩
      exact play_zero_stateless_issued_tag l b A e r played zero issued
        (sampled_game_issued_checked run z issued)

theorem sampled_stateful_only_issued_tag
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Shared.Trace} {last : Shared.Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (noSl : b.stateless = 0)
    {z : Triple} (issued : z ∈ t.issued) :
    z.signature.head? ≠ some 255 := by
  letI : HashSemantics := world last
  have audited := sampled_audit run
  have readEq : (game l b A e r).read evalHash =
      (pk,some (t,x,true)) := by
    rw [← Shared.audit_read]
    exact congrArg Prod.fst audited
  rw [ROM.result l b A e r,Shared.experiment_result l b A e r] at readEq
  cases played : play l b A e r with
  | none => simp [played] at readEq
  | some result =>
      obtain ⟨final,candidate⟩ := result
      simp only [played,Option.map_some,Prod.mk.injEq,
        Option.some.injEq] at readEq
      rcases readEq with ⟨_,rfl,rfl,_⟩
      have cap := run_sign_counts_within
        (show Shrincs.Security.run (keyFromTape l e) b
          (b.stateful+b.stateless+b.hash+1) {}
          (A r (keyFromTape l e).publicKey.bytes) = some (final,candidate)
          from played) (by simp) (by simp)
      exact sampled_zero_stateless_issued_tag run (by omega) issued

end Shrincs.Security.ROM.FirstHidden
