import Proofs.OriginForsPath

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] forsPathOriginQuery

def forsOpenAtHeightOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (index height : Nat) :
    OriginQuery (List OriginNode) :=
  (forsSecretNodeQuery r k past site index).bindAt k past
    fun secret tr =>
      (forsPathOriginQuery r k tr site 0 index height).bindAt k tr
        fun auth _ => .done (secret::auth)

theorem fors_open_at_height_origin_sound (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (index height : Nat) :
    (forsOpenAtHeightOriginQuery r k past site index height).SourceSound
      k past := by
  apply OriginQuery.bindAt_sound
    (fors_secret_node_sound r k past site index)
  intro secret tr
  apply OriginQuery.bindAt_sound
    (fors_path_origin_sound r k tr site 0 index height)
  intro auth tr'
  trivial

theorem fors_open_at_height_origin_allDone (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (index height : Nat) :
    (forsOpenAtHeightOriginQuery r k past site index height).AllDoneAt
      k past (fun path tr =>
        AllValidOriginNodes k tr path ∧ path.length = height+1) := by
  let secretQ := forsSecretNodeQuery r k past site index
  apply OriginQuery.bindAt_allDoneAt
  apply OriginQuery.allDoneAt_mono k past secretQ
    (fun secret tr => secret.Valid k tr) _
    (fors_secret_node_allDone r k past site index)
  intro secret tr secretValid
  let pathQ := forsPathOriginQuery r k tr site 0 index height
  apply OriginQuery.bindAt_allDoneAt
  have both := OriginQuery.allDoneAt_and k tr pathQ
    (fun path tr' => AllValidOriginNodes k tr' path ∧
      path.length = height)
    (fun _ tr' => ∃ suffix, tr' = tr ++ suffix)
    (fors_path_origin_allDone r k tr site 0 index height)
    (OriginQuery.allDoneAt_extends k tr pathQ)
  apply OriginQuery.allDoneAt_mono k tr pathQ _ _ both
  intro path tr' ⟨⟨pathValid,length⟩,⟨suffix,eq⟩⟩
  subst tr'
  refine ⟨?_,by simp [length]⟩
  intro value mem
  rcases List.mem_cons.mp mem with rfl | later
  · exact value.valid_append k tr suffix secretValid
  · exact pathValid value later

theorem fors_open_at_height_origin_erases (r : Phase)
    (k : StatefulSecretKey) (past : Trace) (site : Stateless.Site)
    (index height : Nat) :
    ((forsOpenAtHeightOriginQuery r k past site index height).erase k past >>=
      fun path => pure (path.map OriginNode.value)) =
      (Oracle.tweak (query r) k.publicKey.seed site.position
        (.forsPrf site.keypair.toUInt32 index.toUInt32) k.skSeed.val >>=
          fun secret =>
            Oracle.path (forsLeafOracle r k site)
              (Oracle.forsParent (query r) k.publicKey.seed site)
              0 index height >>= fun auth => pure (secret::auth)) := by
  let secretQ := forsSecretNodeQuery r k past site index
  let pathOracle := Oracle.path (forsLeafOracle r k site)
    (Oracle.forsParent (query r) k.publicKey.seed site) 0 index height
  let ordinary : OriginNode → Query (List Node) := fun secret =>
    pathOracle >>= fun auth => pure (secret.value::auth)
  have back (secret : OriginNode) (tr : Trace) :
      (((forsPathOriginQuery r k tr site 0 index height).bindAt k tr
        (fun auth _ => .done (secret::auth))).erase k tr >>=
          fun path => pure (path.map OriginNode.value)) = ordinary secret := by
    rw [OriginQuery.erase_bindAt_map k tr
      (forsPathOriginQuery r k tr site 0 index height)
      (fun auth _ => .done (secret::auth))
      (fun path => path.map OriginNode.value)
      (fun auth => pure (secret.value::auth.map OriginNode.value))
      (by intros; rfl)]
    have mapBind :
        ((forsPathOriginQuery r k tr site 0 index height).erase k tr >>=
          fun auth => pure (secret.value::auth.map OriginNode.value)) =
        (((forsPathOriginQuery r k tr site 0 index height).erase k tr >>=
          fun auth => pure (auth.map OriginNode.value)) >>=
            fun auth => pure (secret.value::auth)) := by simp
    rw [mapBind,fors_path_origin_erases]
  change ((secretQ.bindAt k past (fun secret tr =>
    (forsPathOriginQuery r k tr site 0 index height).bindAt k tr
      fun auth _ => .done (secret::auth))).erase k past >>=
        fun path => pure (path.map OriginNode.value)) = _
  rw [OriginQuery.erase_bindAt_map k past secretQ
    (fun secret tr =>
      (forsPathOriginQuery r k tr site 0 index height).bindAt k tr
        fun auth _ => .done (secret::auth))
    (fun path => path.map OriginNode.value) ordinary back]
  have mapBind : (secretQ.erase k past >>= ordinary) =
      ((secretQ.erase k past >>= fun secret => pure secret.value) >>=
        fun secret => pathOracle >>= fun auth => pure (secret::auth)) := by
    simp [ordinary]
  rw [mapBind,fors_secret_node_erases]

def forsOpenOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (index : Nat) :
    OriginQuery (List OriginNode) :=
  forsOpenAtHeightOriginQuery r k past site index Params.forsHeight

theorem fors_open_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (index : Nat) :
    (forsOpenOriginQuery r k past site index).SourceSound k past :=
  fors_open_at_height_origin_sound r k past site index Params.forsHeight

theorem fors_open_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (index : Nat) :
    (forsOpenOriginQuery r k past site index).AllDoneAt k past
      (fun path tr => AllValidOriginNodes k tr path ∧
        path.length = Params.forsHeight+1) :=
  fors_open_at_height_origin_allDone r k past site index Params.forsHeight

theorem fors_open_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (index : Nat) :
    ((forsOpenOriginQuery r k past site index).erase k past >>=
      fun path => pure (path.map OriginNode.value)) =
      Oracle.forsOpen (query r) k.publicKey.seed k.skSeed site index := by
  change ((forsOpenAtHeightOriginQuery r k past site index
      Params.forsHeight).erase k past >>=
        fun path => pure (path.map OriginNode.value)) =
    (Oracle.tweak (query r) k.publicKey.seed site.position
      (.forsPrf site.keypair.toUInt32 index.toUInt32) k.skSeed.val >>=
        fun secret => Oracle.path (forsLeafOracle r k site)
          (Oracle.forsParent (query r) k.publicKey.seed site)
          0 index Params.forsHeight >>=
            fun auth => pure (secret::auth))
  exact fors_open_at_height_origin_erases r k past site index
    Params.forsHeight

end Shrincs.Security.ROM.FirstHidden
