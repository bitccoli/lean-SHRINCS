import Proofs.IssuedWallet

namespace Shrincs.Security

/-- All admitted stateful reservations, including attempts whose signer later
    returns an error. The game does not store this history in `issued`. -/
def AttemptHistoryInv (k : StatefulSecretKey)
    (state : Wallet.Durable) (positions : List Position) : Prop :=
  (∀ p ∈ positions, ∃ (q : UInt64) (loc : Location),
    k.layout.select q.toNat = some loc ∧ loc.position = p ∧
      belowDurable state q.toNat) ∧ positions.Nodup

theorem attemptHistoryInv_empty (k : StatefulSecretKey) :
    AttemptHistoryInv k (.ready 0) [] := by
  simp [AttemptHistoryInv]

/-- The result is independent of whether the attempted signature succeeds. -/
theorem attempt_history_reserve_step (k : StatefulSecretKey)
    {state next : Wallet.Durable} {slot : Option Wallet.Reservation}
    {positions : List Position}
    (reserved : Wallet.reserve k.layout state = (next,slot))
    (prior : AttemptHistoryInv k state positions) :
    AttemptHistoryInv k next
      (slot.toList.map (fun r => r.leaf.position) ++ positions) := by
  cases slot with
  | none =>
      simp only [Option.toList_none,List.map_nil,List.nil_append]
      exact ⟨(fun p mem => by
        obtain ⟨q,loc,selected,same,below⟩ := prior.1 p mem
        exact ⟨q,loc,selected,same,reserve_preserves_below reserved below⟩),
        prior.2⟩
  | some current =>
      have selected : k.layout.select current.counter.toNat = some current.leaf := by
        cases state with
        | sealed => simp [Wallet.reserve] at reserved
        | ready q =>
            cases hs : k.layout.select q.toNat with
            | none => simp [Wallet.reserve,hs] at reserved
            | some loc =>
                simp only [Wallet.reserve,hs,Prod.mk.injEq,
                  Option.some.injEq] at reserved
                rcases reserved with ⟨_,_,_⟩
                exact hs
      simp only [Option.toList_some,List.map_cons,List.map_nil,
        List.singleton_append]
      constructor
      · intro p mem
        rcases List.mem_cons.mp mem with same | old
        · subst p
          exact ⟨current.counter,current.leaf,selected,rfl,
            reserved_slot_below reserved⟩
        · obtain ⟨q,loc,oldSelected,same,below⟩ := prior.1 p old
          exact ⟨q,loc,oldSelected,same,
            reserve_preserves_below reserved below⟩
      · simp only [List.nodup_cons]
        constructor
        · intro old
          obtain ⟨q,loc,oldSelected,same,below⟩ :=
            prior.1 current.leaf.position old
          exact reserve_fresh_position reserved oldSelected below same
        · exact prior.2

/-- The concrete game burns a reserved leaf even when signing fails. The
    response list is unchanged, so it cannot serve as the attempt history. -/
theorem run_failed_stateful_burns [HashSemantics]
    (k : StatefulSecretKey) (limit : Budget) (fuel : Nat)
    (t : Transcript) (req : Request)
    (nextProgram : Except Error Bytes → Program)
    (nextWallet : Wallet.Durable) (slot : Wallet.Reservation) (err : Error)
    (wantsStateful : req.reserve = true)
    (reserved : Wallet.reserve k.layout t.wallet = (nextWallet,some slot))
    (sfAdmitted : t.stateful + 1 ≤ limit.stateful)
    (slAdmitted : t.stateless ≤ limit.stateless)
    (failed : Shrincs.sign req.message req.context k.bytes
      (some slot.counter) req.randomness = .error err) :
    run k limit (fuel+1) t (.sign req nextProgram) =
      run k limit fuel
        {t with wallet := nextWallet, stateful := t.stateful + 1}
        (nextProgram (.error err)) := by
  simp [run,wantsStateful,reserved,failed,
    Nat.not_lt.mpr sfAdmitted,Nat.not_lt.mpr slAdmitted]


end Shrincs.Security
