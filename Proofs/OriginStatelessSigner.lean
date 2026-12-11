import Proofs.OriginXmssLayers
import Proofs.OriginStatelessForsPrefix

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] slSignForsOriginQuery xmssLayersOriginQuery

private theorem origin_values_flatMap (nodes : List OriginNode) :
    (nodes.map OriginNode.value).flatMap Subtype.val =
      nodes.flatMap (fun node => node.value.val) := by
  induction nodes with
  | nil => rfl
  | cons node rest ih => simp [ih]

private theorem origin_paths_flatMap (paths : List (List OriginNode)) :
    ((paths.map (List.map OriginNode.value)).flatten).flatMap Subtype.val =
      paths.flatten.flatMap (fun node => node.value.val) := by
  induction paths with
  | nil => rfl
  | cons path rest ih =>
      simp only [List.map_cons,List.flatten_cons,List.flatMap_append,ih]
      rw [origin_values_flatMap path]

def statelessOriginSignature (pre : StatelessForsOriginResult)
    (ht : List OriginNode) : Bytes :=
  255 :: (pre.randomizer.val ++
    (pre.fors.openings.flatten.flatMap (fun node => node.value.val) ++
      ht.flatMap (fun node => node.value.val)))

/-- Full pinned stateless signer with selected private hash input origins. -/
def slSignOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (framed : Bytes) (rand : Option Node) :
    OriginQuery Bytes :=
  (slSignForsOriginQuery r k past framed rand).bindAt k past
    fun pre tr =>
      (xmssLayersOriginQuery r k tr pre.fors.root.value
        pre.selection.sites).bindAt k tr fun ht _ =>
          .done (statelessOriginSignature pre ht)

theorem sl_sign_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (framed : Bytes) (rand : Option Node) :
    (slSignOriginQuery r k past framed rand).SourceSound k past := by
  apply OriginQuery.bindAt_sound
    (sl_sign_fors_origin_sound r k past framed rand)
  intro pre tr
  apply OriginQuery.bindAt_sound
    (xmss_layers_origin_sound r k tr pre.fors.root.value
      pre.selection.sites)
  intro ht tr'
  trivial

theorem sl_sign_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (framed : Bytes) (rand : Option Node) :
    (slSignOriginQuery r k past framed rand).erase k past =
      Oracle.slSign (query r) k framed rand := by
  let preQ := slSignForsOriginQuery r k past framed rand
  let ordinary : StatelessForsOriginResult → Query Bytes := fun pre =>
    Oracle.signLayers (query r) k.publicKey.seed k.skSeed
      pre.fors.root.value pre.selection.sites >>= fun ht =>
        pure (255 :: (pre.randomizer.val ++
          (pre.fors.openings.flatten.flatMap
            (fun node => node.value.val) ++ ht.flatMap Subtype.val)))
  have back (pre : StatelessForsOriginResult) (tr : Trace) :
      ((xmssLayersOriginQuery r k tr pre.fors.root.value
        pre.selection.sites).bindAt k tr fun ht _ =>
          .done (statelessOriginSignature pre ht)).erase k tr =
        ordinary pre := by
    rw [OriginQuery.erase_bindAt k tr
      (xmssLayersOriginQuery r k tr pre.fors.root.value
        pre.selection.sites)
      (fun ht _ => .done (statelessOriginSignature pre ht))
      (fun ht => pure (statelessOriginSignature pre ht))
      (by intros; rfl)]
    have mapBind :
        ((xmssLayersOriginQuery r k tr pre.fors.root.value
          pre.selection.sites).erase k tr >>=
            fun ht => pure (statelessOriginSignature pre ht)) =
        (((xmssLayersOriginQuery r k tr pre.fors.root.value
          pre.selection.sites).erase k tr >>=
            fun ht => pure (ht.map OriginNode.value)) >>=
              fun ht => pure (255 :: (pre.randomizer.val ++
                (pre.fors.openings.flatten.flatMap
                  (fun node => node.value.val) ++ ht.flatMap Subtype.val)))) := by
      simp only [bind_assoc]
      congr 1
      funext ht
      simp only [statelessOriginSignature]
      simp only [LawfulMonad.pure_bind]
      rw [origin_values_flatMap ht]
    rw [mapBind,xmss_layers_origin_erases]
  change (preQ.bindAt k past (fun pre tr =>
    (xmssLayersOriginQuery r k tr pre.fors.root.value
      pre.selection.sites).bindAt k tr fun ht _ =>
        .done (statelessOriginSignature pre ht))).erase k past = _
  rw [OriginQuery.erase_bindAt k past preQ
    (fun pre tr =>
      (xmssLayersOriginQuery r k tr pre.fors.root.value
        pre.selection.sites).bindAt k tr fun ht _ =>
          .done (statelessOriginSignature pre ht)) ordinary back]
  have mapBind : (preQ.erase k past >>= ordinary) =
      ((preQ.erase k past >>= fun pre => pure pre.erase) >>=
        fun result =>
          Oracle.signLayers (query r) k.publicKey.seed k.skSeed
            result.2.2.2 result.2.1.sites >>= fun ht =>
              pure (255 :: (result.1.val ++
                (result.2.2.1.flatten.flatMap Subtype.val ++
                  ht.flatMap Subtype.val)))) := by
    simp only [bind_assoc]
    congr 1
    funext pre
    simp only [ordinary,StatelessForsOriginResult.erase,
      ForsOriginResult.erase]
    simp only [LawfulMonad.pure_bind]
    rw [origin_paths_flatMap pre.fors.openings]
  rw [mapBind,sl_sign_fors_origin_erases]
  simp [slSignForsOracle,Oracle.slSign,bind_assoc]

end Shrincs.Security.ROM.FirstHidden
