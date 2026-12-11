import Proofs.OriginStatelessNodeChains

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] sfNodeChainsQuery slNodeChainsQuery

/-- The original stateful leaf shape, with every tip origin selected by the
    chain constructor before the final WOTS public-key hash. -/
def sfLeafOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) : OriginQuery OriginNode :=
  (sfNodeChainsQuery r k past loc.position 0 (List.replicate 32 15)).bindAt k past
    fun tips tr => sfLeafFromOriginsQuery r tr loc.position tips

theorem sf_leaf_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) :
    (sfLeafOriginQuery r k past loc).SourceSound k past := by
  let tipsQ := sfNodeChainsQuery r k past loc.position 0 (List.replicate 32 15)
  apply OriginQuery.bindAt_sound_reachable k past tipsQ
    (fun tips tr => sfLeafFromOriginsQuery r tr loc.position tips)
    (sf_node_chains_sound r k past loc.position 0 _)
  apply OriginQuery.allDoneAt_mono k past tipsQ
    (fun tips tr => AllValidOriginNodes k tr tips ∧
      tips.length = (List.replicate 32 15).length)
    (fun tips tr =>
      (sfLeafFromOriginsQuery r tr loc.position tips).SourceSound k tr)
    (sf_node_chains_allDone r k past loc.position 0 _)
  intro tips tr valid
  cases tips with
  | nil => simp at valid
  | cons tip rest =>
      exact sf_leaf_from_origins_query_sound r k tr loc.position
        tip rest valid.1

/-- Erasure up to the original stateful chain-list constructor. -/
theorem sf_leaf_origin_erases_to_chains (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (loc : Location) :
    ((sfLeafOriginQuery r k past loc).erase k past >>=
      fun result => pure result.value) =
      (Oracle.chains (Oracle.sfSecret (query r) k loc.position)
        (Oracle.sfStep (query r) k.publicKey.seed loc.position) 0
        (List.replicate 32 15) >>= fun tips =>
          truncate16 <$> query r
            (paddedSeed k.publicKey.seed ++
              addressBytes loc.position .wotsPk ++ tips.flatMap Subtype.val)) := by
  let tipsQ := sfNodeChainsQuery r k past loc.position 0 (List.replicate 32 15)
  let ordinary : List OriginNode → Query Node := fun tips =>
    truncate16 <$> query r
      (paddedSeed k.publicKey.seed ++ addressBytes loc.position .wotsPk ++
        (tips.map OriginNode.value).flatMap Subtype.val)
  have back : tipsQ.AllDoneAt k past
      (fun tips tr =>
        ((sfLeafFromOriginsQuery r tr loc.position tips).erase k tr >>=
          fun result => pure result.value) = ordinary tips) := by
    apply OriginQuery.allDoneAt_mono k past tipsQ
      (fun tips tr => AllValidOriginNodes k tr tips ∧
        tips.length = (List.replicate 32 15).length)
      _ (sf_node_chains_allDone r k past loc.position 0 _)
    intro tips tr valid
    cases tips with
    | nil => simp at valid
    | cons tip rest =>
        simpa [ordinary,List.flatMap_map] using
          sf_leaf_from_origins_query_erases r k tr loc.position
            tip rest valid.1
  change ((tipsQ.bindAt k past
      (fun tips tr => sfLeafFromOriginsQuery r tr loc.position tips)).erase k past >>=
        fun result => pure result.value) = _
  rw [OriginQuery.erase_bindAt_map_reachable k past tipsQ
    (fun tips tr => sfLeafFromOriginsQuery r tr loc.position tips)
    OriginNode.value ordinary back]
  change (tipsQ.erase k past >>= ordinary) = _
  have mapBind : (tipsQ.erase k past >>= ordinary) =
      ((tipsQ.erase k past >>= fun tips => pure (tips.map OriginNode.value)) >>=
        fun tips => truncate16 <$> query r
          (paddedSeed k.publicKey.seed ++ addressBytes loc.position .wotsPk ++
            tips.flatMap Subtype.val)) := by
    simp [ordinary]
  rw [mapBind,sf_node_chains_erases]

private theorem chains_replicate_eq_mapM
    (secret : Nat → Query Node) (step : Nat → Nat → Node → Query Node)
    (chain n : Nat) :
    Oracle.chains secret step chain (List.replicate n 15) =
      (List.range' chain n).mapM (fun c =>
        secret c >>= fun value => WotsC.walk (step c) 0 value 15) := by
  induction n generalizing chain with
  | zero => rfl
  | succ n ih =>
      simp only [Oracle.chains,List.replicate_succ,List.range'_succ,
        List.mapM_cons]
      rw [ih (chain+1)]
      simp [bind_assoc]

theorem sf_leaf_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) :
    ((sfLeafOriginQuery r k past loc).erase k past >>=
      fun result => pure result.value) =
      Oracle.sfLeaf (query r) k loc := by
  rw [sf_leaf_origin_erases_to_chains]
  rw [chains_replicate_eq_mapM]
  have range : List.range' 0 32 = List.range 32 := by decide
  rw [range]
  rfl

theorem sf_leaf_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) :
    (sfLeafOriginQuery r k past loc).AllDoneAt k past
      (fun node tr => node.Valid k tr) := by
  let tipsQ := sfNodeChainsQuery r k past loc.position 0 (List.replicate 32 15)
  apply OriginQuery.bindAt_allDoneAt k past tipsQ
    (fun tips tr => sfLeafFromOriginsQuery r tr loc.position tips)
  apply OriginQuery.allDoneAt_mono k past tipsQ
    (fun _ _ => True)
    (fun tips tr =>
      (sfLeafFromOriginsQuery r tr loc.position tips).AllDoneAt k tr
        (fun node tr' => node.Valid k tr'))
    (OriginQuery.allDoneAt_true k past tipsQ)
  intro tips tr _
  intro d
  exact OriginNode.fromReply_valid k tr r
    ((sfLeafFromOriginsExpr loc.position tips).eval k tr) d

/-- The pinned stateless WOTS-TW leaf with 35 selected tip origins. -/
def slLeafOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (keypair : Nat) : OriginQuery OriginNode :=
  let site : Stateless.Site := ⟨p,keypair⟩
  (slNodeChainsQuery r k past site 0 (List.replicate 35 15)).bindAt k past
    fun tips tr => slLeafFromOriginsQuery r tr p keypair tips

theorem sl_leaf_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (keypair : Nat) :
    (slLeafOriginQuery r k past p keypair).SourceSound k past := by
  let site : Stateless.Site := ⟨p,keypair⟩
  let tipsQ := slNodeChainsQuery r k past site 0 (List.replicate 35 15)
  apply OriginQuery.bindAt_sound_reachable k past tipsQ
    (fun tips tr => slLeafFromOriginsQuery r tr p keypair tips)
    (sl_node_chains_sound r k past site 0 _)
  apply OriginQuery.allDoneAt_mono k past tipsQ
    (fun tips tr => AllValidOriginNodes k tr tips ∧
      tips.length = (List.replicate 35 15).length)
    (fun tips tr =>
      (slLeafFromOriginsQuery r tr p keypair tips).SourceSound k tr)
    (sl_node_chains_allDone r k past site 0 _)
  intro tips tr valid
  cases tips with
  | nil => simp at valid
  | cons tip rest =>
      exact sl_leaf_from_origins_query_sound r k tr p keypair
        tip rest valid.1

theorem sl_leaf_origin_erases_to_chains (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (p : Position)
    (keypair : Nat) :
    ((slLeafOriginQuery r k past p keypair).erase k past >>=
      fun result => pure result.value) =
      (Oracle.chains
        (Oracle.slSecret (query r) k.publicKey.seed k.skSeed ⟨p,keypair⟩)
        (Oracle.slStep (query r) k.publicKey.seed ⟨p,keypair⟩) 0
        (List.replicate 35 15) >>= fun tips =>
          Oracle.tweak (query r) k.publicKey.seed p
            (.wotsPk keypair.toUInt32) (tips.flatMap Subtype.val)) := by
  let site : Stateless.Site := ⟨p,keypair⟩
  let tipsQ := slNodeChainsQuery r k past site 0 (List.replicate 35 15)
  let ordinary : List OriginNode → Query Node := fun tips =>
    Oracle.tweak (query r) k.publicKey.seed p
      (.wotsPk keypair.toUInt32)
      ((tips.map OriginNode.value).flatMap Subtype.val)
  have back : tipsQ.AllDoneAt k past
      (fun tips tr =>
        ((slLeafFromOriginsQuery r tr p keypair tips).erase k tr >>=
          fun result => pure result.value) = ordinary tips) := by
    apply OriginQuery.allDoneAt_mono k past tipsQ
      (fun tips tr => AllValidOriginNodes k tr tips ∧
        tips.length = (List.replicate 35 15).length)
      _ (sl_node_chains_allDone r k past site 0 _)
    intro tips tr valid
    cases tips with
    | nil => simp at valid
    | cons tip rest =>
        simpa [ordinary,List.flatMap_map] using
          sl_leaf_from_origins_query_erases r k tr p keypair
            tip rest valid.1
  change ((tipsQ.bindAt k past
      (fun tips tr => slLeafFromOriginsQuery r tr p keypair tips)).erase k past >>=
        fun result => pure result.value) = _
  rw [OriginQuery.erase_bindAt_map_reachable k past tipsQ
    (fun tips tr => slLeafFromOriginsQuery r tr p keypair tips)
    OriginNode.value ordinary back]
  change (tipsQ.erase k past >>= ordinary) = _
  have mapBind : (tipsQ.erase k past >>= ordinary) =
      ((tipsQ.erase k past >>= fun tips => pure (tips.map OriginNode.value)) >>=
        fun tips => Oracle.tweak (query r) k.publicKey.seed p
          (.wotsPk keypair.toUInt32) (tips.flatMap Subtype.val)) := by
    simp [ordinary]
  rw [mapBind,sl_node_chains_erases]

theorem sl_leaf_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (keypair : Nat) :
    ((slLeafOriginQuery r k past p keypair).erase k past >>=
      fun result => pure result.value) =
      Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p keypair := by
  rw [sl_leaf_origin_erases_to_chains]
  rw [chains_replicate_eq_mapM]
  have range : List.range' 0 35 = List.range 35 := by decide
  rw [range]
  rfl

theorem sl_leaf_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (keypair : Nat) :
    (slLeafOriginQuery r k past p keypair).AllDoneAt k past
      (fun node tr => node.Valid k tr) := by
  let site : Stateless.Site := ⟨p,keypair⟩
  let tipsQ := slNodeChainsQuery r k past site 0 (List.replicate 35 15)
  apply OriginQuery.bindAt_allDoneAt k past tipsQ
    (fun tips tr => slLeafFromOriginsQuery r tr p keypair tips)
  apply OriginQuery.allDoneAt_mono k past tipsQ
    (fun _ _ => True)
    (fun tips tr =>
      (slLeafFromOriginsQuery r tr p keypair tips).AllDoneAt k tr
        (fun node tr' => node.Valid k tr'))
    (OriginQuery.allDoneAt_true k past tipsQ)
  intro tips tr _
  intro d
  exact OriginNode.fromReply_valid k tr r
    ((slLeafFromOriginsExpr p keypair tips).eval k tr) d

end Shrincs.Security.ROM.FirstHidden
