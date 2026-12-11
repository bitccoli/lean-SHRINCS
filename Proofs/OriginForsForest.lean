import Proofs.OriginForsClimb

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] forsClimbOriginQuery

theorem allValidOriginNodes_take (k : StatefulSecretKey)
    (past : Trace) (nodes : List OriginNode) (count : Nat)
    (valid : AllValidOriginNodes k past nodes) :
    AllValidOriginNodes k past (nodes.take count) := by
  intro node mem
  exact valid node (List.mem_of_mem_take mem)

theorem allValidOriginNodes_drop (k : StatefulSecretKey)
    (past : Trace) (nodes : List OriginNode) (count : Nat)
    (valid : AllValidOriginNodes k past nodes) :
    AllValidOriginNodes k past (nodes.drop count) := by
  intro node mem
  exact valid node (List.mem_of_mem_drop mem)

def forsForestOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) :
    List Nat → List OriginNode → OriginQuery (List OriginNode)
  | index::indices, value::rest =>
      (forsHashFromOriginQuery r past site 0 index value).bindAt k past
        fun leaf trL =>
          (forsClimbOriginQuery r k trL site 0 index leaf
            (rest.take Params.forsHeight)).bindAt k trL
              fun root trR =>
                (forsForestOriginQuery r k trR site indices
                  (rest.drop Params.forsHeight)).bindAt k trR
                    fun roots _ => .done (root::roots)
  | _,_ => .done []

theorem fors_forest_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site)
    (indices : List Nat) (nodes : List OriginNode)
    (valid : AllValidOriginNodes k past nodes) :
    (forsForestOriginQuery r k past site indices nodes).AllDoneAt k past
      (fun roots tr => AllValidOriginNodes k tr roots ∧
        roots.length ≤ indices.length) := by
  induction indices generalizing past nodes with
  | nil =>
      exact ⟨by intro node mem; simp at mem,by simp⟩
  | cons index indices ih =>
      cases nodes with
      | nil =>
          exact ⟨by intro node mem; simp at mem,by simp⟩
      | cons value rest =>
          let leafQ := forsHashFromOriginQuery r past site 0 index value
          let auth := rest.take Params.forsHeight
          let remaining := rest.drop Params.forsHeight
          change (leafQ.bindAt k past (fun leaf trL =>
            (forsClimbOriginQuery r k trL site 0 index leaf auth).bindAt k trL
              fun root trR =>
                (forsForestOriginQuery r k trR site indices remaining).bindAt
                  k trR fun roots _ => .done (root::roots))).AllDoneAt k past _
          apply OriginQuery.bindAt_allDoneAt
          have leafBoth := OriginQuery.allDoneAt_and k past leafQ
            (fun leaf tr => leaf.Valid k tr)
            (fun _ tr => ∃ suffix, tr = past ++ suffix)
            (fors_hash_from_origin_query_allDone r k past site 0 index value)
            (OriginQuery.allDoneAt_extends k past leafQ)
          apply OriginQuery.allDoneAt_mono k past leafQ _ _ leafBoth
          intro leaf trL ⟨leafValid,⟨suffixL,eqL⟩⟩
          subst trL
          let climbQ := forsClimbOriginQuery r k (past ++ suffixL)
            site 0 index leaf auth
          have restValid : AllValidOriginNodes k (past ++ suffixL) rest :=
            allValidOriginNodes_append k past suffixL rest
              (by intro node mem; exact valid node (List.mem_cons_of_mem _ mem))
          have authValid := allValidOriginNodes_take k (past ++ suffixL)
            rest Params.forsHeight restValid
          apply OriginQuery.bindAt_allDoneAt
          have climbBoth := OriginQuery.allDoneAt_and k (past ++ suffixL)
            climbQ (fun root tr => root.Valid k tr)
            (fun _ tr => ∃ suffix, tr = (past ++ suffixL) ++ suffix)
            (fors_climb_origin_allDone r k (past ++ suffixL) site 0 index
              leaf auth leafValid authValid)
            (OriginQuery.allDoneAt_extends k (past ++ suffixL) climbQ)
          apply OriginQuery.allDoneAt_mono k (past ++ suffixL) climbQ
            _ _ climbBoth
          intro root trR ⟨rootValid,⟨suffixR,eqR⟩⟩
          subst trR
          let forestQ := forsForestOriginQuery r k
            ((past ++ suffixL) ++ suffixR) site indices remaining
          have remainingValid : AllValidOriginNodes k
              ((past ++ suffixL) ++ suffixR) remaining :=
            allValidOriginNodes_append k (past ++ suffixL) suffixR remaining
              (allValidOriginNodes_drop k (past ++ suffixL) rest
                Params.forsHeight restValid)
          apply OriginQuery.bindAt_allDoneAt
          have forestBoth := OriginQuery.allDoneAt_and k
            ((past ++ suffixL) ++ suffixR) forestQ
            (fun roots tr => AllValidOriginNodes k tr roots ∧
              roots.length ≤ indices.length)
            (fun _ tr => ∃ suffix, tr =
              ((past ++ suffixL) ++ suffixR) ++ suffix)
            (ih ((past ++ suffixL) ++ suffixR) remaining remainingValid)
            (OriginQuery.allDoneAt_extends k
              ((past ++ suffixL) ++ suffixR) forestQ)
          apply OriginQuery.allDoneAt_mono k
            ((past ++ suffixL) ++ suffixR) forestQ _ _ forestBoth
          intro roots trF ⟨⟨rootsValid,rootsLen⟩,⟨suffixF,eqF⟩⟩
          subst trF
          refine ⟨?_,by simp; omega⟩
          intro node mem
          rcases List.mem_cons.mp mem with rfl | later
          · exact node.valid_append k
              ((past ++ suffixL) ++ suffixR) suffixF rootValid
          · exact rootsValid node later

theorem fors_forest_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site)
    (indices : List Nat) (nodes : List OriginNode)
    (valid : AllValidOriginNodes k past nodes) :
    (forsForestOriginQuery r k past site indices nodes).SourceSound k past := by
  induction indices generalizing past nodes with
  | nil => trivial
  | cons index indices ih =>
      cases nodes with
      | nil => trivial
      | cons value rest =>
          let leafQ := forsHashFromOriginQuery r past site 0 index value
          let auth := rest.take Params.forsHeight
          let remaining := rest.drop Params.forsHeight
          change (leafQ.bindAt k past (fun leaf trL =>
            (forsClimbOriginQuery r k trL site 0 index leaf auth).bindAt k trL
              fun root trR =>
                (forsForestOriginQuery r k trR site indices remaining).bindAt
                  k trR fun roots _ => .done (root::roots))).SourceSound k past
          apply OriginQuery.bindAt_sound_reachable k past leafQ _
            (fors_hash_from_origin_query_sound r k past site 0 index value
              (valid value (List.mem_cons_self ..)))
          have leafBoth := OriginQuery.allDoneAt_and k past leafQ
            (fun leaf tr => leaf.Valid k tr)
            (fun _ tr => ∃ suffix, tr = past ++ suffix)
            (fors_hash_from_origin_query_allDone r k past site 0 index value)
            (OriginQuery.allDoneAt_extends k past leafQ)
          apply OriginQuery.allDoneAt_mono k past leafQ _ _ leafBoth
          intro leaf trL ⟨leafValid,⟨suffixL,eqL⟩⟩
          subst trL
          let climbQ := forsClimbOriginQuery r k (past ++ suffixL)
            site 0 index leaf auth
          have restValid : AllValidOriginNodes k (past ++ suffixL) rest :=
            allValidOriginNodes_append k past suffixL rest
              (by intro node mem; exact valid node (List.mem_cons_of_mem _ mem))
          have authValid := allValidOriginNodes_take k (past ++ suffixL)
            rest Params.forsHeight restValid
          apply OriginQuery.bindAt_sound_reachable k (past ++ suffixL)
            climbQ _
            (fors_climb_origin_sound r k (past ++ suffixL) site 0 index
              leaf auth leafValid authValid)
          have climbBoth := OriginQuery.allDoneAt_and k (past ++ suffixL)
            climbQ (fun root tr => root.Valid k tr)
            (fun _ tr => ∃ suffix, tr = (past ++ suffixL) ++ suffix)
            (fors_climb_origin_allDone r k (past ++ suffixL) site 0 index
              leaf auth leafValid authValid)
            (OriginQuery.allDoneAt_extends k (past ++ suffixL) climbQ)
          apply OriginQuery.allDoneAt_mono k (past ++ suffixL) climbQ
            _ _ climbBoth
          intro root trR ⟨_,⟨suffixR,eqR⟩⟩
          subst trR
          have remainingValid : AllValidOriginNodes k
              ((past ++ suffixL) ++ suffixR) remaining :=
            allValidOriginNodes_append k (past ++ suffixL) suffixR remaining
              (allValidOriginNodes_drop k (past ++ suffixL) rest
                Params.forsHeight restValid)
          apply OriginQuery.bindAt_sound
            (ih ((past ++ suffixL) ++ suffixR) remaining remainingValid)
          intro roots trF
          trivial

theorem fors_forest_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site)
    (indices : List Nat) (nodes : List OriginNode)
    (valid : AllValidOriginNodes k past nodes) :
    ((forsForestOriginQuery r k past site indices nodes).erase k past >>=
      fun roots => pure (roots.map OriginNode.value)) =
      Oracle.forest (query r) k.publicKey.seed site indices
        (nodes.map OriginNode.value) := by
  induction indices generalizing past nodes with
  | nil => rfl
  | cons index indices ih =>
      cases nodes with
      | nil => rfl
      | cons value rest =>
          let leafQ := forsHashFromOriginQuery r past site 0 index value
          let auth := rest.take Params.forsHeight
          let remaining := rest.drop Params.forsHeight
          let parent := Oracle.forsParent (query r) k.publicKey.seed site
          let tailOracle := Oracle.forest (query r) k.publicKey.seed site
            indices (remaining.map OriginNode.value)
          let ordinaryRoot : OriginNode → Query (List Node) := fun root =>
            tailOracle >>= fun roots => pure (root.value::roots)
          let ordinaryLeaf : OriginNode → Query (List Node) := fun leaf =>
            Oracle.climb parent 0 index leaf.value
              (auth.map OriginNode.value) >>= fun root =>
                tailOracle >>= fun roots => pure (root::roots)
          have leafBoth := OriginQuery.allDoneAt_and k past leafQ
            (fun leaf tr => leaf.Valid k tr)
            (fun _ tr => ∃ suffix, tr = past ++ suffix)
            (fors_hash_from_origin_query_allDone r k past site 0 index value)
            (OriginQuery.allDoneAt_extends k past leafQ)
          have backLeaf : leafQ.AllDoneAt k past
              (fun leaf trL =>
                (((forsClimbOriginQuery r k trL site 0 index leaf auth).bindAt
                  k trL (fun root trR =>
                    (forsForestOriginQuery r k trR site indices remaining).bindAt
                      k trR (fun roots _ => .done (root::roots)))).erase
                        k trL >>= fun roots => pure (roots.map OriginNode.value)) =
                  ordinaryLeaf leaf) := by
            apply OriginQuery.allDoneAt_mono k past leafQ _ _ leafBoth
            intro leaf trL ⟨leafValid,⟨suffixL,eqL⟩⟩
            subst trL
            let climbQ := forsClimbOriginQuery r k (past ++ suffixL)
              site 0 index leaf auth
            have restValid : AllValidOriginNodes k (past ++ suffixL) rest :=
              allValidOriginNodes_append k past suffixL rest
                (by intro node mem; exact valid node (List.mem_cons_of_mem _ mem))
            have authValid := allValidOriginNodes_take k (past ++ suffixL)
              rest Params.forsHeight restValid
            have backClimb : climbQ.AllDoneAt k (past ++ suffixL)
                (fun root trR =>
                  (((forsForestOriginQuery r k trR site indices remaining).bindAt
                    k trR (fun roots _ => .done (root::roots))).erase
                      k trR >>= fun roots => pure (roots.map OriginNode.value)) =
                    ordinaryRoot root) := by
              apply OriginQuery.allDoneAt_mono k (past ++ suffixL) climbQ
                (fun _ trR => ∃ suffix, trR = (past ++ suffixL) ++ suffix)
                _ (OriginQuery.allDoneAt_extends k (past ++ suffixL) climbQ)
              intro root trR ⟨suffixR,eqR⟩
              subst trR
              have remainingValid : AllValidOriginNodes k
                  ((past ++ suffixL) ++ suffixR) remaining :=
                allValidOriginNodes_append k (past ++ suffixL) suffixR remaining
                  (allValidOriginNodes_drop k (past ++ suffixL) rest
                    Params.forsHeight restValid)
              let forestQ := forsForestOriginQuery r k
                ((past ++ suffixL) ++ suffixR) site indices remaining
              rw [OriginQuery.erase_bindAt_map k
                ((past ++ suffixL) ++ suffixR) forestQ
                (fun roots _ => .done (root::roots))
                (fun roots => roots.map OriginNode.value)
                (fun roots => pure (root.value::roots.map OriginNode.value))
                (by intros; rfl)]
              have mapBind :
                  (forestQ.erase k ((past ++ suffixL) ++ suffixR) >>=
                    fun roots => pure (root.value::roots.map OriginNode.value)) =
                  ((forestQ.erase k ((past ++ suffixL) ++ suffixR) >>=
                    fun roots => pure (roots.map OriginNode.value)) >>=
                      fun roots => pure (root.value::roots)) := by simp
              rw [mapBind,ih ((past ++ suffixL) ++ suffixR) remaining
                remainingValid]
            rw [OriginQuery.erase_bindAt_map_reachable k (past ++ suffixL)
              climbQ
              (fun root trR =>
                (forsForestOriginQuery r k trR site indices remaining).bindAt
                  k trR fun roots _ => .done (root::roots))
              (fun roots => roots.map OriginNode.value)
              ordinaryRoot backClimb]
            have mapBind : (climbQ.erase k (past ++ suffixL) >>= ordinaryRoot) =
                ((climbQ.erase k (past ++ suffixL) >>=
                  fun root => pure root.value) >>=
                    fun root => tailOracle >>= fun roots =>
                      pure (root::roots)) := by simp [ordinaryRoot]
            rw [mapBind,fors_climb_origin_erases r k (past ++ suffixL)
              site 0 index leaf auth leafValid authValid]
          change ((leafQ.bindAt k past (fun leaf trL =>
            (forsClimbOriginQuery r k trL site 0 index leaf auth).bindAt k trL
              fun root trR =>
                (forsForestOriginQuery r k trR site indices remaining).bindAt
                  k trR fun roots _ => .done (root::roots))).erase k past >>=
                    fun roots => pure (roots.map OriginNode.value)) = _
          rw [OriginQuery.erase_bindAt_map_reachable k past leafQ
            (fun leaf trL =>
              (forsClimbOriginQuery r k trL site 0 index leaf auth).bindAt k trL
                fun root trR =>
                  (forsForestOriginQuery r k trR site indices remaining).bindAt
                    k trR fun roots _ => .done (root::roots))
            (fun roots => roots.map OriginNode.value)
            ordinaryLeaf backLeaf]
          have mapBind : (leafQ.erase k past >>= ordinaryLeaf) =
              ((leafQ.erase k past >>= fun leaf => pure leaf.value) >>=
                fun leaf => Oracle.climb parent 0 index leaf
                  (auth.map OriginNode.value) >>= fun root =>
                    tailOracle >>= fun roots => pure (root::roots)) := by
            simp [ordinaryLeaf]
          rw [mapBind,fors_hash_from_origin_query_erases r k past site 0
            index value (valid value (List.mem_cons_self ..))]
          simp only [Oracle.forest,List.map_cons]
          simp [auth,remaining,parent,tailOracle,List.map_take,List.map_drop]

end Shrincs.Security.ROM.FirstHidden
