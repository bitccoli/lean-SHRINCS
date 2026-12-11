import Proofs.OriginXmssLayer

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] xmssLayerOriginQuery

/-- Selected origins through every recursive hypertree signing layer. -/
def xmssLayersOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (msg : Node) :
    List Stateless.Site → OriginQuery (List OriginNode)
  | [] => .done []
  | site::sites =>
      (xmssLayerOriginQuery r k past site msg).bindAt k past
        fun layer tr =>
          (xmssLayersOriginQuery r k tr layer.root.value sites).bindAt k tr
            fun tail _ => .done (layer.signature ++ tail)

theorem xmss_layers_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (msg : Node) (sites : List Stateless.Site) :
    (xmssLayersOriginQuery r k past msg sites).SourceSound k past := by
  induction sites generalizing past msg with
  | nil => trivial
  | cons site sites ih =>
      apply OriginQuery.bindAt_sound
        (xmss_layer_origin_sound r k past site msg)
      intro layer tr
      apply OriginQuery.bindAt_sound (ih tr layer.root.value)
      intro tail tr'
      trivial

theorem xmss_layers_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (msg : Node) (sites : List Stateless.Site) :
    (xmssLayersOriginQuery r k past msg sites).AllDoneAt k past
      (fun nodes tr => AllValidOriginNodes k tr nodes ∧
        nodes.length = sites.length * (35 + Params.xmssHeight)) := by
  induction sites generalizing past msg with
  | nil => exact ⟨by intro node mem; simp at mem,by simp⟩
  | cons site sites ih =>
      let layerQ := xmssLayerOriginQuery r k past site msg
      apply OriginQuery.bindAt_allDoneAt
      apply OriginQuery.allDoneAt_mono k past layerQ
        (fun layer tr => layer.Valid k tr) _
        (xmss_layer_origin_allDone r k past site msg)
      intro layer tr layerValid
      let tailQ := xmssLayersOriginQuery r k tr layer.root.value sites
      apply OriginQuery.bindAt_allDoneAt
      have both := OriginQuery.allDoneAt_and k tr tailQ
        (fun nodes tr' => AllValidOriginNodes k tr' nodes ∧
          nodes.length = sites.length * (35 + Params.xmssHeight))
        (fun _ tr' => ∃ suffix, tr' = tr ++ suffix)
        (ih tr layer.root.value)
        (OriginQuery.allDoneAt_extends k tr tailQ)
      apply OriginQuery.allDoneAt_mono k tr tailQ _ _ both
      intro nodes tr' ⟨⟨nodesValid,nodesLen⟩,⟨suffix,eq⟩⟩
      subst tr'
      constructor
      · exact allValidOriginNodes_join k (tr ++ suffix)
          layer.signature nodes
          (allValidOriginNodes_append k tr suffix layer.signature layerValid.1)
          nodesValid
      · simp only [List.length_append,layerValid.2.2,nodesLen,
          List.length_cons,Nat.succ_mul]
        omega

theorem xmss_layers_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (msg : Node) (sites : List Stateless.Site) :
    ((xmssLayersOriginQuery r k past msg sites).erase k past >>=
      fun nodes => pure (nodes.map OriginNode.value)) =
    Oracle.signLayers (query r) k.publicKey.seed k.skSeed msg sites := by
  induction sites generalizing past msg with
  | nil => rfl
  | cons site sites ih =>
      let layerQ := xmssLayerOriginQuery r k past site msg
      let ordinary : XmssLayerOriginResult → Query (List Node) := fun layer =>
        Oracle.signLayers (query r) k.publicKey.seed k.skSeed
          layer.root.value sites >>= fun nodes =>
            pure (layer.signature.map OriginNode.value ++ nodes)
      have back (layer : XmssLayerOriginResult) (tr : Trace) :
          (((xmssLayersOriginQuery r k tr layer.root.value sites).bindAt
            k tr (fun nodes _ => .done (layer.signature ++ nodes))).erase
              k tr >>= fun nodes => pure (nodes.map OriginNode.value)) =
            ordinary layer := by
        rw [OriginQuery.erase_bindAt_map k tr
          (xmssLayersOriginQuery r k tr layer.root.value sites)
          (fun nodes _ => .done (layer.signature ++ nodes))
          (fun nodes => nodes.map OriginNode.value)
          (fun nodes => pure (layer.signature.map OriginNode.value ++
            nodes.map OriginNode.value))
          (by
            intro nodes tr'
            change Query.done ((layer.signature ++ nodes).map OriginNode.value) =
              Query.done (layer.signature.map OriginNode.value ++
                nodes.map OriginNode.value)
            simp)]
        have mapBind :
            ((xmssLayersOriginQuery r k tr layer.root.value sites).erase
              k tr >>= fun nodes =>
                pure (layer.signature.map OriginNode.value ++
                  nodes.map OriginNode.value)) =
            (((xmssLayersOriginQuery r k tr layer.root.value sites).erase
              k tr >>= fun nodes => pure (nodes.map OriginNode.value)) >>=
                fun nodes => pure (layer.signature.map OriginNode.value ++
                  nodes)) := by simp
        rw [mapBind,ih tr layer.root.value]
      change ((layerQ.bindAt k past (fun layer tr =>
        (xmssLayersOriginQuery r k tr layer.root.value sites).bindAt k tr
          fun nodes _ => .done (layer.signature ++ nodes))).erase k past >>=
            fun nodes => pure (nodes.map OriginNode.value)) = _
      rw [OriginQuery.erase_bindAt_map k past layerQ
        (fun layer tr =>
          (xmssLayersOriginQuery r k tr layer.root.value sites).bindAt k tr
            fun nodes _ => .done (layer.signature ++ nodes))
        (fun nodes => nodes.map OriginNode.value) ordinary back]
      have mapBind : (layerQ.erase k past >>= ordinary) =
          ((layerQ.erase k past >>= fun layer => pure layer.erase) >>=
            fun pair =>
              Oracle.signLayers (query r) k.publicKey.seed k.skSeed
                pair.2 sites >>= fun nodes => pure (pair.1 ++ nodes)) := by
        simp [ordinary,XmssLayerOriginResult.erase]
      rw [mapBind,xmss_layer_origin_erases]
      simp only [Oracle.signLayers,bind_assoc]
      congr 1

end Shrincs.Security.ROM.FirstHidden
