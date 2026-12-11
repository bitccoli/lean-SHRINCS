import Proofs.OriginStatelessFors

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] forsResultOriginQuery

structure StatelessForsOriginResult where
  randomizer : Node
  selection : Stateless.Selection
  fors : ForsOriginResult

def StatelessForsOriginResult.Valid (k : StatefulSecretKey)
    (past : Trace) (result : StatelessForsOriginResult) : Prop :=
  result.fors.Valid k past ∧ result.selection.indices ≠ []

def StatelessForsOriginResult.erase (result : StatelessForsOriginResult) :
    Node × Stateless.Selection × List (List Node) × Node :=
  (result.randomizer,result.selection,result.fors.erase.1,result.fors.erase.2)

def slSignForsOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (framed : Bytes) (rand : Option Node) :
    OriginQuery StatelessForsOriginResult :=
  (slSignSelectionOriginQuery r k past framed rand).bindAt k past
    fun pair tr =>
      (forsResultOriginQuery r k tr pair.2).bindAt k tr
        fun fors _ => .done ⟨pair.1,pair.2,fors⟩

theorem sl_sign_fors_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (framed : Bytes) (rand : Option Node) :
    (slSignForsOriginQuery r k past framed rand).SourceSound k past := by
  let prefixQ := slSignSelectionOriginQuery r k past framed rand
  apply OriginQuery.bindAt_sound_reachable k past prefixQ _
    (sl_sign_selection_origin_sound r k past framed rand)
  apply OriginQuery.allDoneAt_mono k past prefixQ
    (fun pair tr => pair.2.indices ≠ []) _
    (sl_sign_selection_origin_indices_nonempty r k past framed rand)
  intro pair tr nonempty
  apply OriginQuery.bindAt_sound
    (fors_result_origin_sound r k tr pair.2 nonempty)
  intro fors tr'
  trivial

theorem sl_sign_fors_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (framed : Bytes) (rand : Option Node) :
    (slSignForsOriginQuery r k past framed rand).AllDoneAt k past
      (fun result tr => result.Valid k tr) := by
  let prefixQ := slSignSelectionOriginQuery r k past framed rand
  apply OriginQuery.bindAt_allDoneAt
  apply OriginQuery.allDoneAt_mono k past prefixQ
    (fun pair tr => pair.2.indices ≠ []) _
    (sl_sign_selection_origin_indices_nonempty r k past framed rand)
  intro pair tr nonempty
  let forsQ := forsResultOriginQuery r k tr pair.2
  apply OriginQuery.bindAt_allDoneAt
  apply OriginQuery.allDoneAt_mono k tr forsQ
    (fun fors tr' => fors.Valid k tr') _
    (fors_result_origin_allDone r k tr pair.2)
  intro fors tr' valid
  exact ⟨valid,nonempty⟩

def slSignForsOracle (r : Phase) (k : StatefulSecretKey)
    (framed : Bytes) (rand : Option Node) :
    Query (Node × Stateless.Selection × List (List Node) × Node) := do
  let randomizer ← Oracle.hmac (query r)
    (k.skPrf.val ++ List.replicate 48 0)
    ((rand.getD k.publicKey.seed).val ++ framed)
  let selection ← Oracle.selection (query r) k.publicKey randomizer framed
  let openings ← selection.indices.mapM (Oracle.forsOpen (query r)
    k.publicKey.seed k.skSeed selection.bottom)
  let root ← Oracle.recoverForest (query r) k.publicKey.seed selection
    openings.flatten
  return (randomizer,selection,openings,root)

theorem sl_sign_fors_origin_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace)
    (framed : Bytes) (rand : Option Node) :
    ((slSignForsOriginQuery r k past framed rand).erase k past >>=
      fun result => pure result.erase) =
      slSignForsOracle r k framed rand := by
  let prefixQ := slSignSelectionOriginQuery r k past framed rand
  let ordinary : (Node × Stateless.Selection) →
      Query (Node × Stateless.Selection × List (List Node) × Node) :=
    fun pair =>
      pair.2.indices.mapM (Oracle.forsOpen (query r)
        k.publicKey.seed k.skSeed pair.2.bottom) >>= fun openings =>
          Oracle.recoverForest (query r) k.publicKey.seed pair.2
            openings.flatten >>= fun root =>
              pure (pair.1,pair.2,openings,root)
  have back : prefixQ.AllDoneAt k past
      (fun pair tr =>
        (((forsResultOriginQuery r k tr pair.2).bindAt k tr
          (fun fors _ => .done (StatelessForsOriginResult.mk
            pair.1 pair.2 fors))).erase k tr >>=
              fun result => pure result.erase) = ordinary pair) := by
    apply OriginQuery.allDoneAt_mono k past prefixQ
      (fun pair tr => pair.2.indices ≠ []) _
      (sl_sign_selection_origin_indices_nonempty r k past framed rand)
    intro pair tr nonempty
    let forsQ := forsResultOriginQuery r k tr pair.2
    rw [OriginQuery.erase_bindAt_map k tr forsQ
      (fun fors _ => .done (StatelessForsOriginResult.mk
        pair.1 pair.2 fors))
      StatelessForsOriginResult.erase
      (fun fors => pure (pair.1,pair.2,fors.erase.1,fors.erase.2))
      (by intros; rfl)]
    have mapBind :
        (forsQ.erase k tr >>= fun fors =>
          pure (pair.1,pair.2,fors.erase.1,fors.erase.2)) =
        ((forsQ.erase k tr >>= fun fors => pure fors.erase) >>=
          fun result => pure (pair.1,pair.2,result.1,result.2)) := by simp
    rw [mapBind,fors_result_origin_erases r k tr pair.2 nonempty]
    simp [ordinary]
  change ((prefixQ.bindAt k past (fun pair tr =>
    (forsResultOriginQuery r k tr pair.2).bindAt k tr
      fun fors _ => .done (StatelessForsOriginResult.mk
        pair.1 pair.2 fors))).erase k past >>=
          fun result => pure result.erase) = _
  rw [OriginQuery.erase_bindAt_map_reachable k past prefixQ
    (fun pair tr =>
      (forsResultOriginQuery r k tr pair.2).bindAt k tr
        fun fors _ => .done (StatelessForsOriginResult.mk
          pair.1 pair.2 fors))
    StatelessForsOriginResult.erase ordinary back]
  rw [sl_sign_selection_origin_erases]
  simp [slSignForsOracle,ordinary,bind_assoc]

end Shrincs.Security.ROM.FirstHidden
