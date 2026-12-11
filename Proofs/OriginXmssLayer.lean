import Proofs.OriginXmssRecover

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] slNodeChainsQuery xmssPathOriginQuery xmssOriginQuery

theorem allValidOriginNodes_join (k : StatefulSecretKey)
    (past : Trace) (left right : List OriginNode)
    (hl : AllValidOriginNodes k past left)
    (hr : AllValidOriginNodes k past right) :
    AllValidOriginNodes k past (left ++ right) := by
  intro node mem
  rcases List.mem_append.mp mem with h | h
  · exact hl node h
  · exact hr node h

structure XmssLayerOriginResult where
  signature : List OriginNode
  root : OriginNode

def XmssLayerOriginResult.Valid (k : StatefulSecretKey)
    (past : Trace) (result : XmssLayerOriginResult) : Prop :=
  AllValidOriginNodes k past result.signature ∧
    result.root.Valid k past ∧ result.signature.length = 35 + Params.xmssHeight

def XmssLayerOriginResult.erase (result : XmssLayerOriginResult) :
    List Node × Node :=
  (result.signature.map OriginNode.value,result.root.value)

/-- One signer layer, including signature chains, path and pinned recomputation. -/
def xmssLayerOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (msg : Node) :
    OriginQuery XmssLayerOriginResult :=
  (slNodeChainsQuery r k past s 0 (Stateless.twDigits msg)).bindAt k past
    fun vs trV =>
      (xmssPathOriginQuery r k trV s.position 0 s.keypair
        Params.xmssHeight).bindAt k trV fun auth trA =>
          (xmssOriginQuery r k trA s msg (vs ++ auth)).bindAt k trA
            fun root _ => .done ⟨vs ++ auth,root⟩

theorem xmss_layer_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (msg : Node) :
    (xmssLayerOriginQuery r k past s msg).AllDoneAt k past
      (fun result tr => result.Valid k tr) := by
  let chainsQ := slNodeChainsQuery r k past s 0 (Stateless.twDigits msg)
  apply OriginQuery.bindAt_allDoneAt
  have chainsBoth := OriginQuery.allDoneAt_and k past chainsQ
    (fun vs tr => AllValidOriginNodes k tr vs ∧
      vs.length = (Stateless.twDigits msg).length)
    (fun _ tr => ∃ suffix, tr = past ++ suffix)
    (sl_node_chains_allDone r k past s 0 (Stateless.twDigits msg))
    (OriginQuery.allDoneAt_extends k past chainsQ)
  apply OriginQuery.allDoneAt_mono k past chainsQ _ _ chainsBoth
  intro vs trV ⟨⟨vsValid,vsLen⟩,⟨suffixV,eqV⟩⟩
  subst trV
  let pathQ := xmssPathOriginQuery r k (past ++ suffixV)
    s.position 0 s.keypair Params.xmssHeight
  apply OriginQuery.bindAt_allDoneAt
  have pathBoth := OriginQuery.allDoneAt_and k (past ++ suffixV) pathQ
    (fun auth tr => AllValidOriginNodes k tr auth ∧
      auth.length = Params.xmssHeight)
    (fun _ tr => ∃ suffix, tr = (past ++ suffixV) ++ suffix)
    (xmss_path_origin_allDone r k (past ++ suffixV) s.position
      0 s.keypair Params.xmssHeight)
    (OriginQuery.allDoneAt_extends k (past ++ suffixV) pathQ)
  apply OriginQuery.allDoneAt_mono k (past ++ suffixV) pathQ _ _ pathBoth
  intro auth trA ⟨⟨authValid,authLen⟩,⟨suffixA,eqA⟩⟩
  subst trA
  have vsValidA : AllValidOriginNodes k
      ((past ++ suffixV) ++ suffixA) vs :=
    allValidOriginNodes_append k (past ++ suffixV) suffixA vs vsValid
  have sigValid := allValidOriginNodes_join k
    ((past ++ suffixV) ++ suffixA) vs auth vsValidA authValid
  let xmssQ := xmssOriginQuery r k ((past ++ suffixV) ++ suffixA)
    s msg (vs ++ auth)
  have xmssBoth := OriginQuery.allDoneAt_and k
    ((past ++ suffixV) ++ suffixA) xmssQ
    (fun root tr => root.Valid k tr)
    (fun _ tr => ∃ suffix, tr = ((past ++ suffixV) ++ suffixA) ++ suffix)
    (xmss_origin_allDone r k ((past ++ suffixV) ++ suffixA) s msg
      (vs ++ auth) sigValid)
    (OriginQuery.allDoneAt_extends k ((past ++ suffixV) ++ suffixA) xmssQ)
  apply OriginQuery.bindAt_allDoneAt
  apply OriginQuery.allDoneAt_mono k ((past ++ suffixV) ++ suffixA)
    xmssQ _ _ xmssBoth
  intro root trR ⟨rootValid,⟨suffixR,eqR⟩⟩
  subst trR
  refine ⟨?_,rootValid,?_⟩
  · exact allValidOriginNodes_append k
      ((past ++ suffixV) ++ suffixA) suffixR (vs ++ auth) sigValid
  · simp [vsLen,Stateless.twDigits_length,authLen]

theorem xmss_layer_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (msg : Node) :
    (xmssLayerOriginQuery r k past s msg).SourceSound k past := by
  let chainsQ := slNodeChainsQuery r k past s 0 (Stateless.twDigits msg)
  apply OriginQuery.bindAt_sound_reachable k past chainsQ _
    (sl_node_chains_sound r k past s 0 (Stateless.twDigits msg))
  have chainsBoth := OriginQuery.allDoneAt_and k past chainsQ
    (fun vs tr => AllValidOriginNodes k tr vs ∧
      vs.length = (Stateless.twDigits msg).length)
    (fun _ tr => ∃ suffix, tr = past ++ suffix)
    (sl_node_chains_allDone r k past s 0 (Stateless.twDigits msg))
    (OriginQuery.allDoneAt_extends k past chainsQ)
  apply OriginQuery.allDoneAt_mono k past chainsQ _ _ chainsBoth
  intro vs trV ⟨⟨vsValid,vsLen⟩,⟨suffixV,eqV⟩⟩
  subst trV
  let pathQ := xmssPathOriginQuery r k (past ++ suffixV)
    s.position 0 s.keypair Params.xmssHeight
  apply OriginQuery.bindAt_sound_reachable k (past ++ suffixV) pathQ _
    (xmss_path_origin_sound r k (past ++ suffixV) s.position
      0 s.keypair Params.xmssHeight)
  have pathBoth := OriginQuery.allDoneAt_and k (past ++ suffixV) pathQ
    (fun auth tr => AllValidOriginNodes k tr auth ∧
      auth.length = Params.xmssHeight)
    (fun _ tr => ∃ suffix, tr = (past ++ suffixV) ++ suffix)
    (xmss_path_origin_allDone r k (past ++ suffixV) s.position
      0 s.keypair Params.xmssHeight)
    (OriginQuery.allDoneAt_extends k (past ++ suffixV) pathQ)
  apply OriginQuery.allDoneAt_mono k (past ++ suffixV) pathQ _ _ pathBoth
  intro auth trA ⟨⟨authValid,_⟩,⟨suffixA,eqA⟩⟩
  subst trA
  have sigValid : AllValidOriginNodes k
      ((past ++ suffixV) ++ suffixA) (vs ++ auth) :=
    allValidOriginNodes_join k ((past ++ suffixV) ++ suffixA) vs auth
      (allValidOriginNodes_append k (past ++ suffixV) suffixA vs vsValid)
      authValid
  let xmssQ := xmssOriginQuery r k ((past ++ suffixV) ++ suffixA)
    s msg (vs ++ auth)
  apply OriginQuery.bindAt_sound_reachable k
    ((past ++ suffixV) ++ suffixA) xmssQ _
    (xmss_origin_sound r k ((past ++ suffixV) ++ suffixA)
      s msg (vs ++ auth) sigValid (by simp [vsLen,Stateless.twDigits_length]))
  exact OriginQuery.allDoneAt_true k ((past ++ suffixV) ++ suffixA) xmssQ

private theorem xmss_layer_root_tail_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (s : Stateless.Site)
    (msg : Node) (vs auth : List OriginNode)
    (valid : AllValidOriginNodes k past (vs ++ auth))
    (size : 35 ≤ vs.length) :
    (((xmssOriginQuery r k past s msg (vs ++ auth)).bindAt k past
      (fun root _ => .done (XmssLayerOriginResult.mk (vs ++ auth) root))).erase
        k past >>= fun result => pure result.erase) =
    (Oracle.xmss (query r) k.publicKey.seed s msg
      ((vs ++ auth).map OriginNode.value) >>= fun root =>
        pure ((vs ++ auth).map OriginNode.value,root)) := by
  let xmssQ := xmssOriginQuery r k past s msg (vs ++ auth)
  rw [OriginQuery.erase_bindAt_map k past xmssQ
    (fun root _ => .done (XmssLayerOriginResult.mk (vs ++ auth) root))
    XmssLayerOriginResult.erase
    (fun root => pure ((vs ++ auth).map OriginNode.value,root.value))
    (by intros; rfl)]
  have mapBind :
      (xmssQ.erase k past >>= fun root =>
        pure ((vs ++ auth).map OriginNode.value,root.value)) =
      ((xmssQ.erase k past >>= fun root => pure root.value) >>=
        fun root => pure ((vs ++ auth).map OriginNode.value,root)) := by simp
  rw [mapBind,xmss_origin_erases r k past s msg (vs ++ auth)
    valid (by simp only [List.length_append]; omega)]

private theorem xmss_layer_path_tail_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (s : Stateless.Site)
    (msg : Node) (vs : List OriginNode)
    (valid : AllValidOriginNodes k past vs)
    (size : vs.length = 35) :
    (((xmssPathOriginQuery r k past s.position 0 s.keypair
      Params.xmssHeight).bindAt k past fun auth trA =>
        (xmssOriginQuery r k trA s msg (vs ++ auth)).bindAt k trA
          fun root _ => .done (XmssLayerOriginResult.mk (vs ++ auth) root)).erase
            k past >>= fun result => pure result.erase) =
    (Oracle.path (xmssLeafOracle r k s.position)
      (Oracle.slParent (query r) k.publicKey.seed s.position)
        0 s.keypair Params.xmssHeight >>= fun auth =>
          Oracle.xmss (query r) k.publicKey.seed s msg
            (vs.map OriginNode.value ++ auth) >>= fun root =>
              pure (vs.map OriginNode.value ++ auth,root)) := by
  let pathQ := xmssPathOriginQuery r k past s.position 0 s.keypair
    Params.xmssHeight
  let pathOracle := Oracle.path (xmssLeafOracle r k s.position)
    (Oracle.slParent (query r) k.publicKey.seed s.position)
    0 s.keypair Params.xmssHeight
  let ordinary : List OriginNode → Query (List Node × Node) := fun auth =>
    Oracle.xmss (query r) k.publicKey.seed s msg
      (vs.map OriginNode.value ++ auth.map OriginNode.value) >>= fun root =>
        pure (vs.map OriginNode.value ++ auth.map OriginNode.value,root)
  have both := OriginQuery.allDoneAt_and k past pathQ
    (fun auth tr => AllValidOriginNodes k tr auth ∧
      auth.length = Params.xmssHeight)
    (fun _ tr => ∃ suffix, tr = past ++ suffix)
    (xmss_path_origin_allDone r k past s.position 0 s.keypair
      Params.xmssHeight)
    (OriginQuery.allDoneAt_extends k past pathQ)
  have back : pathQ.AllDoneAt k past
      (fun auth tr =>
        (((xmssOriginQuery r k tr s msg (vs ++ auth)).bindAt k tr
          (fun root _ => .done (XmssLayerOriginResult.mk (vs ++ auth) root))).erase
            k tr >>= fun result => pure result.erase) = ordinary auth) := by
    apply OriginQuery.allDoneAt_mono k past pathQ _ _ both
    intro auth tr ⟨⟨authValid,_⟩,⟨suffix,eq⟩⟩
    subst tr
    have sigValid : AllValidOriginNodes k (past ++ suffix)
        (vs ++ auth) :=
      allValidOriginNodes_join k (past ++ suffix) vs auth
        (allValidOriginNodes_append k past suffix vs valid) authValid
    rw [xmss_layer_root_tail_erases r k (past ++ suffix)
      s msg vs auth sigValid (by omega)]
    simp [ordinary]
  change ((pathQ.bindAt k past (fun auth trA =>
    (xmssOriginQuery r k trA s msg (vs ++ auth)).bindAt k trA
      fun root _ => .done (XmssLayerOriginResult.mk (vs ++ auth) root))).erase
        k past >>= fun result => pure result.erase) = _
  rw [OriginQuery.erase_bindAt_map_reachable k past pathQ
    (fun auth trA =>
      (xmssOriginQuery r k trA s msg (vs ++ auth)).bindAt k trA
        fun root _ => .done (XmssLayerOriginResult.mk (vs ++ auth) root))
    XmssLayerOriginResult.erase ordinary back]
  have mapBind : (pathQ.erase k past >>= ordinary) =
      ((pathQ.erase k past >>= fun auth =>
        pure (auth.map OriginNode.value)) >>= fun auth =>
          Oracle.xmss (query r) k.publicKey.seed s msg
            (vs.map OriginNode.value ++ auth) >>= fun root =>
              pure (vs.map OriginNode.value ++ auth,root)) := by
    simp [ordinary]
  rw [mapBind,xmss_path_origin_erases]

theorem xmss_layer_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (msg : Node) :
    ((xmssLayerOriginQuery r k past s msg).erase k past >>=
      fun result => pure result.erase) =
    (Oracle.chains (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s)
      (Oracle.slStep (query r) k.publicKey.seed s) 0
      (Stateless.twDigits msg) >>= fun vs =>
        Oracle.path (xmssLeafOracle r k s.position)
          (Oracle.slParent (query r) k.publicKey.seed s.position)
          0 s.keypair Params.xmssHeight >>= fun auth =>
            Oracle.xmss (query r) k.publicKey.seed s msg
              (vs ++ auth) >>= fun root => pure (vs ++ auth,root)) := by
  let chainsQ := slNodeChainsQuery r k past s 0 (Stateless.twDigits msg)
  let pathOracle := Oracle.path (xmssLeafOracle r k s.position)
    (Oracle.slParent (query r) k.publicKey.seed s.position)
    0 s.keypair Params.xmssHeight
  let ordinary : List OriginNode → Query (List Node × Node) := fun vs =>
    pathOracle >>= fun auth =>
      Oracle.xmss (query r) k.publicKey.seed s msg
        (vs.map OriginNode.value ++ auth) >>= fun root =>
          pure (vs.map OriginNode.value ++ auth,root)
  have back : chainsQ.AllDoneAt k past
      (fun vs tr =>
        (((xmssPathOriginQuery r k tr s.position 0 s.keypair
          Params.xmssHeight).bindAt k tr fun auth trA =>
            (xmssOriginQuery r k trA s msg (vs ++ auth)).bindAt k trA
              fun root _ => .done (XmssLayerOriginResult.mk (vs ++ auth) root)).erase
                k tr >>= fun result => pure result.erase) = ordinary vs) := by
    apply OriginQuery.allDoneAt_mono k past chainsQ
      (fun vs tr => AllValidOriginNodes k tr vs ∧
        vs.length = (Stateless.twDigits msg).length) _
      (sl_node_chains_allDone r k past s 0 (Stateless.twDigits msg))
    intro vs tr ⟨valid,length⟩
    exact xmss_layer_path_tail_erases r k tr s msg vs valid
      (by simpa [Stateless.twDigits_length] using length)
  change ((chainsQ.bindAt k past (fun vs tr =>
    (xmssPathOriginQuery r k tr s.position 0 s.keypair
      Params.xmssHeight).bindAt k tr fun auth trA =>
        (xmssOriginQuery r k trA s msg (vs ++ auth)).bindAt k trA
          fun root _ => .done (XmssLayerOriginResult.mk (vs ++ auth) root))).erase
            k past >>= fun result => pure result.erase) = _
  rw [OriginQuery.erase_bindAt_map_reachable k past chainsQ
    (fun vs tr =>
      (xmssPathOriginQuery r k tr s.position 0 s.keypair
        Params.xmssHeight).bindAt k tr fun auth trA =>
          (xmssOriginQuery r k trA s msg (vs ++ auth)).bindAt k trA
            fun root _ => .done (XmssLayerOriginResult.mk (vs ++ auth) root))
    XmssLayerOriginResult.erase ordinary back]
  have mapBind : (chainsQ.erase k past >>= ordinary) =
      ((chainsQ.erase k past >>= fun vs =>
        pure (vs.map OriginNode.value)) >>= fun vs =>
          pathOracle >>= fun auth =>
            Oracle.xmss (query r) k.publicKey.seed s msg
              (vs ++ auth) >>= fun root => pure (vs ++ auth,root)) := by
    simp [ordinary]
  rw [mapBind,sl_node_chains_erases]

end Shrincs.Security.ROM.FirstHidden
