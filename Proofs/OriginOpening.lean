import Proofs.OriginSelectedTrace

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] sfTreeOriginQuery

/-- FXMSS authentication opening with source-selected sibling trees. -/
def sfOpeningOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (target loc : Location) :
    Nat → OriginQuery (Option (List Node))
  | 0 => .done (if loc = target then some [] else none)
  | n+1 =>
      if k.layout.shape = .ux ∧ loc.index = 1 then
        .done (if loc = target then some [] else none)
      else
        let bit := target.index.testBit (target.depth - (loc.depth+1))
        (sfOpeningOriginQuery r k past target (Fxmss.child loc bit.toNat) n).bindAt
          k past fun tail tr =>
            match tail with
            | none => .done none
            | some nodes =>
                (sfTreeOriginQuery r k tr (Fxmss.child loc (!bit).toNat) n).bindAt
                  k tr fun sibling _ => .done (some (nodes ++ [sibling.value]))

theorem sf_opening_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (target loc : Location) (height : Nat) :
    (sfOpeningOriginQuery r k past target loc height).SourceSound k past := by
  induction height generalizing past loc with
  | zero => trivial
  | succ n ih =>
      by_cases shortcut : k.layout.shape = .ux ∧ loc.index = 1
      · simp only [sfOpeningOriginQuery,shortcut]
        trivial
      · simp only [sfOpeningOriginQuery,shortcut,ite_false]
        let bit := target.index.testBit (target.depth - (loc.depth+1))
        let openingQ := sfOpeningOriginQuery r k past target
          (Fxmss.child loc bit.toNat) n
        apply OriginQuery.bindAt_sound_reachable k past openingQ _
          (ih past (Fxmss.child loc bit.toNat))
        apply OriginQuery.allDoneAt_mono k past openingQ
          (fun _ _ => True) _ (OriginQuery.allDoneAt_true k past openingQ)
        intro tail tr _
        cases tail with
        | none => trivial
        | some nodes =>
            let treeQ := sfTreeOriginQuery r k tr
              (Fxmss.child loc (!bit).toNat) n
            apply OriginQuery.bindAt_sound_reachable k tr treeQ _
              (sf_tree_origin_sound r k tr _ n)
            exact OriginQuery.allDoneAt_true k tr treeQ

theorem sf_opening_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (target loc : Location) (height : Nat) :
    (sfOpeningOriginQuery r k past target loc height).erase k past =
      Oracle.fxOpening (query r) k target loc height := by
  induction height generalizing past loc with
  | zero => rfl
  | succ n ih =>
      by_cases shortcut : k.layout.shape = .ux ∧ loc.index = 1
      · simp [sfOpeningOriginQuery,Oracle.fxOpening,shortcut,
          OriginQuery.erase]
        rfl
      · let bit := target.index.testBit (target.depth - (loc.depth+1))
        let openingQ := sfOpeningOriginQuery r k past target
          (Fxmss.child loc bit.toNat) n
        let ordinary : Option (List Node) → Query (Option (List Node)) :=
          fun tail => match tail with
            | none => pure none
            | some nodes =>
                Oracle.fxValue (query r) k
                  (Fxmss.child loc (!bit).toNat) n >>=
                  fun sibling => pure (some (nodes ++ [sibling]))
        let follow : Option (List Node) → Trace →
            OriginQuery (Option (List Node)) :=
          fun tail tr => match tail with
            | none => .done none
            | some nodes =>
                (sfTreeOriginQuery r k tr
                  (Fxmss.child loc (!bit).toNat) n).bindAt k tr
                    fun sibling _ => .done (some (nodes ++ [sibling.value]))
        have back : openingQ.AllDoneAt k past
            (fun tail tr =>
              ((follow tail tr).erase k tr >>=
                fun result => pure (id result)) = ordinary tail) := by
          apply OriginQuery.allDoneAt_mono k past openingQ
            (fun _ _ => True) _ (OriginQuery.allDoneAt_true k past openingQ)
          intro tail tr _
          cases tail with
          | none => rfl
          | some nodes =>
              let treeQ := sfTreeOriginQuery r k tr
                (Fxmss.child loc (!bit).toNat) n
              have finish : treeQ.AllDoneAt k tr
                  (fun sibling tr' =>
                    ((OriginQuery.done (some (nodes ++ [sibling.value]))).erase
                      k tr' >>= fun result => pure (id result)) =
                        pure (some (nodes ++ [sibling.value]))) := by
                apply OriginQuery.allDoneAt_mono k tr treeQ (fun _ _ => True) _
                  (OriginQuery.allDoneAt_true k tr treeQ)
                intro sibling tr' _
                rfl
              change ((treeQ.bindAt k tr (fun sibling _ =>
                .done (some (nodes ++ [sibling.value])))).erase k tr >>=
                  fun result => pure (id result)) = ordinary (some nodes)
              have mapped := OriginQuery.erase_bindAt_map_reachable k tr treeQ
                (fun sibling _ =>
                  .done (some (nodes ++ [sibling.value]))) id
                (fun sibling => pure (some (nodes ++ [sibling.value]))) finish
              rw [mapped]
              have mapBind :
                  (treeQ.erase k tr >>= fun sibling =>
                    pure (some (nodes ++ [sibling.value]))) =
                  ((treeQ.erase k tr >>= fun sibling => pure sibling.value) >>=
                    fun sibling => pure (some (nodes ++ [sibling]))) := by simp
              rw [mapBind,sf_tree_origin_erases]
        simp only [sfOpeningOriginQuery,shortcut,ite_false]
        have mapped := OriginQuery.erase_bindAt_map_reachable k past openingQ
          follow id ordinary back
        have mapped' :
            (openingQ.bindAt k past follow).erase k past =
              openingQ.erase k past >>= ordinary := by simpa using mapped
        rw [mapped',ih past (Fxmss.child loc bit.toNat)]
        simp [Oracle.fxOpening,shortcut,ordinary,bit]
        apply congrArg (fun f : Option (List Node) →
          Query (Option (List Node)) =>
            Oracle.fxOpening (query r) k target
              (Fxmss.child loc
                (target.index.testBit (target.depth - (loc.depth+1))).toNat) n
              >>= f)
        funext tail
        cases tail <;> rfl

end Shrincs.Security.ROM.FirstHidden
