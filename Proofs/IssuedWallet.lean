import Proofs.IssuedSignerShape
import Proofs.Wallet

namespace Shrincs.Security
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

/-- A stateful response's counter lies below the next durable counter. A
    sealed wallet can issue no further stateful reservation. -/
def belowDurable : Wallet.Durable → Nat → Prop
  | .ready floor, q => q < floor.toNat
  | .sealed, _ => True

theorem belowDurable_advance (l : Layout) (q : UInt64) :
    belowDurable (Wallet.advance l q) q.toNat := by
  unfold Wallet.advance
  split
  · rename_i bounds
    change q.toNat < (q + 1).toNat
    simp [UInt64.toNat_add, Nat.mod_eq_of_lt bounds.2]
  · trivial

theorem belowDurable_advance_old (l : Layout) (q : UInt64)
    {old : Nat} (prior : old < q.toNat) :
    belowDurable (Wallet.advance l q) old := by
  unfold Wallet.advance
  split
  · rename_i bounds
    change old < (q + 1).toNat
    simp [UInt64.toNat_add, Nat.mod_eq_of_lt bounds.2]
    omega
  · trivial

/-- Every earlier selected stateful leaf is different from a newly reserved
    leaf, including after an unsuccessful earlier signing attempt. -/
theorem reserve_fresh_position
    {l : Layout} {state next : Wallet.Durable}
    {current : Wallet.Reservation}
    (reserved : Wallet.reserve l state = (next,some current))
    {oldCounter : UInt64} {oldLeaf : Location}
    (selected : l.select oldCounter.toNat = some oldLeaf)
    (prior : belowDurable state oldCounter.toNat) :
    oldLeaf.position ≠ current.leaf.position := by
  cases state with
  | sealed => simp [Wallet.reserve] at reserved
  | ready q =>
      cases hs : l.select q.toNat with
      | none => simp [Wallet.reserve,hs] at reserved
      | some loc =>
          simp only [Wallet.reserve,hs] at reserved
          cases reserved
          intro equal
          have counters := l.selected_position_unique selected hs equal
          exact Nat.lt_irrefl _ (counters ▸ prior)

theorem reserve_preserves_below
    {l : Layout} {state next : Wallet.Durable}
    {slot : Option Wallet.Reservation}
    (reserved : Wallet.reserve l state = (next,slot))
    {old : Nat} (prior : belowDurable state old) :
    belowDurable next old := by
  cases state with
  | sealed =>
      simp only [Wallet.reserve,Prod.mk.injEq] at reserved
      rcases reserved with ⟨rfl,_⟩
      trivial
  | ready q =>
      cases hs : l.select q.toNat with
      | none =>
          simp only [Wallet.reserve,hs,Prod.mk.injEq] at reserved
          rcases reserved with ⟨rfl,_⟩
          trivial
      | some leaf =>
          simp only [Wallet.reserve,hs,Prod.mk.injEq] at reserved
          rcases reserved with ⟨rfl,_⟩
          exact belowDurable_advance_old l q prior

theorem reserved_slot_below
    {l : Layout} {state next : Wallet.Durable}
    {slot : Wallet.Reservation}
    (reserved : Wallet.reserve l state = (next,some slot)) :
    belowDurable next slot.counter.toNat := by
  cases state with
  | sealed => simp [Wallet.reserve] at reserved
  | ready q =>
      cases hs : l.select q.toNat with
      | none => simp [Wallet.reserve,hs] at reserved
      | some leaf =>
          simp only [Wallet.reserve,hs,Prod.mk.injEq,
            Option.some.injEq] at reserved
          rcases reserved with ⟨rfl,_,_⟩
          exact belowDurable_advance l q

def IssuedWalletInv (k : StatefulSecretKey)
    (state : Wallet.Durable) (issued : List Triple) : Prop :=
  (∀ z ∈ issued, ∀ p, sfPosition? z = some p →
    ∃ (q : UInt64) (loc : Location),
      k.layout.select q.toNat = some loc ∧ loc.position = p ∧
        belowDurable state q.toNat) ∧
  (issued.filterMap sfPosition?).Nodup

theorem issuedWalletInv_empty (k : StatefulSecretKey) :
    IssuedWalletInv k (.ready 0) [] := by
  simp [IssuedWalletInv]

theorem issued_wallet_reserve_step [HashSemantics]
    (k : StatefulSecretKey) (state next : Wallet.Durable)
    (slot : Option Wallet.Reservation) (issued : List Triple)
    (request : Request) (sig : Bytes)
    (reserved : Wallet.reserve k.layout state = (next,slot))
    (prior : IssuedWalletInv k state issued)
    (signed : Shrincs.sign request.message request.context k.bytes
      (slot.map (·.counter)) request.randomness = .ok sig) :
    IssuedWalletInv k next
      (⟨request.context,request.message,sig⟩ :: issued) := by
  let z : Triple := ⟨request.context,request.message,sig⟩
  change IssuedWalletInv k next (z :: issued)
  cases slot with
  | none =>
      have noPosition : sfPosition? z = none :=
        signer_none_no_sf k z request.randomness signed
      constructor
      · intro response member p position
        rcases List.mem_cons.mp member with rfl | old
        · rw [noPosition] at position
          cases position
        · obtain ⟨q,loc,selected,eq,below⟩ := prior.1 response old p position
          exact ⟨q,loc,selected,eq,
            reserve_preserves_below reserved below⟩
      · simpa only [List.filterMap_cons,noPosition,Option.toList_none,
          List.nil_append] using prior.2
  | some slot =>
      obtain ⟨current,leaf⟩ := slot
      have selected : k.layout.select current.toNat = some leaf := by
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
      have position : sfPosition? z = some leaf.position :=
        signer_some_sf_position k z current request.randomness leaf
          selected signed
      constructor
      · intro response member p responsePosition
        rcases List.mem_cons.mp member with rfl | old
        · rw [position] at responsePosition
          cases Option.some.inj responsePosition
          exact ⟨current,leaf,selected,rfl,
            reserved_slot_below reserved⟩
        · obtain ⟨q,loc,oldSelected,eq,below⟩ :=
            prior.1 response old p responsePosition
          exact ⟨q,loc,oldSelected,eq,
            reserve_preserves_below reserved below⟩
      · simp only [List.filterMap_cons,position,List.nodup_cons]
        constructor
        · intro member
          obtain ⟨response,responseMem,responsePosition⟩ :=
            List.mem_filterMap.mp member
          obtain ⟨q,loc,oldSelected,eq,below⟩ :=
            prior.1 response responseMem leaf.position responsePosition
          exact reserve_fresh_position reserved oldSelected below eq
        · exact prior.2

theorem issued_wallet_burn_step (k : StatefulSecretKey)
    {state next : Wallet.Durable} {slot : Option Wallet.Reservation}
    {issued : List Triple}
    (reserved : Wallet.reserve k.layout state = (next,slot))
    (prior : IssuedWalletInv k state issued) :
    IssuedWalletInv k next issued := by
  constructor
  · intro z member p position
    obtain ⟨q,loc,selected,same,below⟩ := prior.1 z member p position
    exact ⟨q,loc,selected,same,reserve_preserves_below reserved below⟩
  · exact prior.2

theorem issued_wallet_stateless_step [HashSemantics]
    (k : StatefulSecretKey) (state : Wallet.Durable)
    (issued : List Triple) (request : Request) (sig : Bytes)
    (prior : IssuedWalletInv k state issued)
    (signed : Shrincs.sign request.message request.context k.bytes
      none request.randomness = .ok sig) :
    IssuedWalletInv k state
      (⟨request.context,request.message,sig⟩ :: issued) := by
  let z : Triple := ⟨request.context,request.message,sig⟩
  change IssuedWalletInv k state (z :: issued)
  have noPosition : sfPosition? z = none :=
    signer_none_no_sf k z request.randomness signed
  constructor
  · intro response member p position
    rcases List.mem_cons.mp member with rfl | old
    · rw [noPosition] at position
      cases position
    · exact prior.1 response old p position
  · simpa only [List.filterMap_cons,noPosition,Option.toList_none,
      List.nil_append] using prior.2

theorem run_issued_wallet_inv [HashSemantics]
    (k : StatefulSecretKey) (b : Budget) :
    ∀ fuel (t : Transcript) (a : Program) (u : Transcript)
      (x : Triple),
      IssuedWalletInv k t.wallet t.issued →
      run k b fuel t a = some (u,x) →
      IssuedWalletInv k u.wallet u.issued := by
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
              else (t.wallet,none)) = res at done ⊢
          split at done
          · cases done
          · rename_i quota
            cases signed : Shrincs.sign req.message req.context k.bytes
                (res.2.map (·.counter)) req.randomness with
            | error err =>
                simp only [signed] at done
                have step : IssuedWalletInv k res.1 t.issued := by
                  cases h : req.reserve
                  · simp only [h,Bool.false_eq_true,↓reduceIte] at reservation
                    cases reservation
                    exact prior
                  · have reserved : Wallet.reserve k.layout t.wallet = res := by
                      simpa [h] using reservation
                    exact issued_wallet_burn_step k reserved prior
                exact ih _ _ _ _ (by simpa using step) done
            | ok sig =>
                simp only [signed] at done
                have step : IssuedWalletInv k res.1
                    (⟨req.context,req.message,sig⟩ :: t.issued) := by
                  cases h : req.reserve
                  · simp only [h,Bool.false_eq_true,↓reduceIte] at reservation
                    cases reservation
                    exact issued_wallet_stateless_step k t.wallet t.issued
                      req sig prior (by simpa using signed)
                  · have reserved : Wallet.reserve k.layout t.wallet = res := by
                      simpa [h] using reservation
                    exact issued_wallet_reserve_step k t.wallet res.1 res.2
                      t.issued req sig reserved prior signed
                exact ih _ _ _ _ (by simpa using step) done

theorem play_issued_wallet_inv [HashSemantics]
    (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n)
    {t : Transcript} {x : Triple}
    (played : play l b A e r = some (t,x)) :
    IssuedWalletInv (keyFromTape l e) t.wallet t.issued := by
  exact run_issued_wallet_inv (keyFromTape l e) b
    (b.stateful+b.stateless+b.hash+1) {}
    (A r (keyFromTape l e).publicKey.bytes) t x
    (issuedWalletInv_empty _) played

theorem sampled_game_issued_wallet_inv
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {ok : Bool}
    {tr : Shared.Trace} {last : Shared.Table}
    (run : (ROM.game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,ok)),tr,last)) :
    letI : HashSemantics := ROM.world last
    IssuedWalletInv (keyFromTape l e) t.wallet t.issued := by
  letI : HashSemantics := ROM.world last
  have audited := ROM.sampled_audit run
  have readEq : (ROM.game l b A e r).read evalHash =
      (pk,some (t,x,ok)) := by
    rw [← Shared.audit_read]
    exact congrArg Prod.fst audited
  rw [ROM.result l b A e r,
    Shared.experiment_result l b A e r] at readEq
  cases played : play l b A e r with
  | none => simp [played] at readEq
  | some result =>
      obtain ⟨final,candidate⟩ := result
      simp only [played,Option.map_some,Prod.mk.injEq,
        Option.some.injEq] at readEq
      rcases readEq with ⟨rfl,rfl,rfl,_⟩
      exact play_issued_wallet_inv l b A e r played

attribute [local irreducible] keyFromTape
theorem sampled_game_public_key
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {ok : Bool}
    {tr : Shared.Trace} {last : Shared.Table}
    (run : (ROM.game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,ok)),tr,last)) :
    letI : HashSemantics := ROM.world last
    pk = (keyFromTape l e).publicKey := by
  letI : HashSemantics := ROM.world last
  have audited := ROM.sampled_audit run
  have readEq : (ROM.game l b A e r).read evalHash =
      (pk,some (t,x,ok)) := by
    rw [← Shared.audit_read]
    exact congrArg Prod.fst audited
  rw [ROM.result l b A e r] at readEq
  exact (Prod.mk.inj readEq).1.symm

theorem opening_sf_call_position [HashSemantics]
    {pk : StatefulPublicKey} {z : Triple} {o : Opening}
    {p : Position} {w : Node} {vs : List Node}
    (opened : opening pk z = some o)
    (call : Call.chains (.sf p) w vs ∈
      (o.tree.eval pk.seed).calls) :
    sfPosition? z = some p := by
  have source := opening_sources opened _ call
  have pos : o.header.sfPosition = some p := source.2.1
  cases dec : decodeSignature z.signature with
  | none => simp [opening,dec] at opened
  | some sig =>
      cases sig with
      | stateful s =>
          simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,
            Option.bind_eq_some_iff] at opened
          obtain ⟨_,_,_,_,_,_,eq⟩ := opened
          cases eq
          simpa [sfPosition?,dec,Header.sfPosition] using pos
      | stateless s =>
          simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,
            Option.bind_eq_some_iff] at opened
          obtain ⟨_,_,eq⟩ := opened
          cases eq
          simp [Header.sfPosition] at pos

/-- The noduplicated list of parsed stateful positions identifies at most
    one issued response at a given physical leaf. -/
theorem issued_position_unique (issued : List Triple)
    (nodup : (issued.filterMap sfPosition?).Nodup) :
    ∀ z ∈ issued, ∀ z' ∈ issued, ∀ p,
      sfPosition? z = some p → sfPosition? z' = some p → z = z' := by
  induction issued with
  | nil => simp
  | cons head tail ih =>
      cases headPosition : sfPosition? head with
      | none =>
          have tailNodup : (tail.filterMap sfPosition?).Nodup := by
            simpa [List.filterMap_cons,headPosition] using nodup
          intro z hz z' hz' p zp z'p
          rcases List.mem_cons.mp hz with rfl | hzTail
          · rw [headPosition] at zp
            cases zp
          rcases List.mem_cons.mp hz' with rfl | hzTail'
          · rw [headPosition] at z'p
            cases z'p
          exact ih tailNodup z hzTail z' hzTail' p zp z'p
      | some current =>
          have pair : current ∉ tail.filterMap sfPosition? ∧
              (tail.filterMap sfPosition?).Nodup := by
            simpa [List.filterMap_cons,headPosition] using nodup
          intro z hz z' hz' p zp z'p
          rcases List.mem_cons.mp hz with rfl | hzTail
          · rcases List.mem_cons.mp hz' with rfl | hzTail'
            · rfl
            · have currentEq : current = p := Option.some.inj
                (headPosition.symm.trans zp)
              subst p
              exact False.elim (pair.1
                (List.mem_filterMap.mpr ⟨z',hzTail',z'p⟩))
          rcases List.mem_cons.mp hz' with rfl | hzTail'
          · have currentEq : current = p := Option.some.inj
              (headPosition.symm.trans z'p)
            subst p
            exact False.elim (pair.1
              (List.mem_filterMap.mpr ⟨z,hzTail,zp⟩))
          exact ih pair.2 z hzTail z' hzTail' p zp z'p

end Shrincs.Security
