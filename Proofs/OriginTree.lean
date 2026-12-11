import Proofs.OriginFullLeaf

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] sfLeafOriginQuery slLeafOriginQuery

/-- The source-selected FXMSS value tree, including the UXMSS leaf shortcut. -/
def sfTreeOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) : Nat → OriginQuery OriginNode
  | 0 => sfLeafOriginQuery r k past loc
  | n+1 =>
      if k.layout.shape = .ux ∧ loc.index = 1 then
        sfLeafOriginQuery r k past loc
      else
        (sfTreeOriginQuery r k past (Fxmss.child loc 0) n).bindAt k past
          fun left trL =>
            (sfTreeOriginQuery r k trL (Fxmss.child loc 1) n).bindAt k trL
              fun right trR =>
                sfParentFromOriginQuery r trR loc.position left right

theorem sf_tree_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) (height : Nat) :
    (sfTreeOriginQuery r k past loc height).AllDoneAt k past
      (fun node tr => node.Valid k tr) := by
  induction height generalizing past loc with
  | zero => exact sf_leaf_origin_allDone r k past loc
  | succ n ih =>
      by_cases shortcut : k.layout.shape = .ux ∧ loc.index = 1
      · simp only [sfTreeOriginQuery,shortcut]
        exact sf_leaf_origin_allDone r k past loc
      · simp only [sfTreeOriginQuery,shortcut,ite_false]
        apply OriginQuery.bindAt_allDoneAt
        apply OriginQuery.allDoneAt_mono k past
          (sfTreeOriginQuery r k past (Fxmss.child loc 0) n)
          (fun _ _ => True) _
          (OriginQuery.allDoneAt_true k past _)
        intro left trL _
        apply OriginQuery.bindAt_allDoneAt
        apply OriginQuery.allDoneAt_mono k trL
          (sfTreeOriginQuery r k trL (Fxmss.child loc 1) n)
          (fun _ _ => True) _
          (OriginQuery.allDoneAt_true k trL _)
        intro right trR _
        exact sf_parent_from_origin_query_allDone r k trR loc.position left right

theorem sf_tree_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) (height : Nat) :
    (sfTreeOriginQuery r k past loc height).SourceSound k past := by
  induction height generalizing past loc with
  | zero => exact sf_leaf_origin_sound r k past loc
  | succ n ih =>
      by_cases shortcut : k.layout.shape = .ux ∧ loc.index = 1
      · simp only [sfTreeOriginQuery,shortcut]
        exact sf_leaf_origin_sound r k past loc
      · simp only [sfTreeOriginQuery,shortcut,ite_false]
        let leftQ := sfTreeOriginQuery r k past (Fxmss.child loc 0) n
        apply OriginQuery.bindAt_sound_reachable k past leftQ
          (fun left trL =>
            (sfTreeOriginQuery r k trL (Fxmss.child loc 1) n).bindAt k trL
              fun right trR =>
                sfParentFromOriginQuery r trR loc.position left right)
          (ih past (Fxmss.child loc 0))
        apply OriginQuery.allDoneAt_mono k past leftQ
          (fun left trL => left.Valid k trL) _
          (sf_tree_origin_allDone r k past (Fxmss.child loc 0) n)
        intro left trL leftValid
        let rightQ := sfTreeOriginQuery r k trL (Fxmss.child loc 1) n
        apply OriginQuery.bindAt_sound_reachable k trL rightQ
          (fun right trR =>
            sfParentFromOriginQuery r trR loc.position left right)
          (ih trL (Fxmss.child loc 1))
        have both := OriginQuery.allDoneAt_and k trL rightQ
          (fun right trR => right.Valid k trR)
          (fun _ trR => ∃ suffix, trR = trL ++ suffix)
          (sf_tree_origin_allDone r k trL (Fxmss.child loc 1) n)
          (OriginQuery.allDoneAt_extends k trL rightQ)
        apply OriginQuery.allDoneAt_mono k trL rightQ _ _ both
        intro right trR ⟨rightValid,⟨suffix,eq⟩⟩
        subst trR
        exact sf_parent_from_origin_query_sound r k (trL ++ suffix)
          loc.position left right (left.valid_append k trL suffix leftValid)
          rightValid

theorem sf_tree_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (loc : Location) (height : Nat) :
    ((sfTreeOriginQuery r k past loc height).erase k past >>=
      fun result => pure result.value) =
      Oracle.fxValue (query r) k loc height := by
  induction height generalizing past loc with
  | zero => exact sf_leaf_origin_erases r k past loc
  | succ n ih =>
      by_cases shortcut : k.layout.shape = .ux ∧ loc.index = 1
      · simp only [sfTreeOriginQuery,shortcut]
        simpa [Oracle.fxValue,shortcut] using
          sf_leaf_origin_erases r k past loc
      · let leftQ := sfTreeOriginQuery r k past (Fxmss.child loc 0) n
        let ordinaryRight : OriginNode → Query Node := fun left =>
          Oracle.fxValue (query r) k (Fxmss.child loc 1) n >>=
            fun right => parentHash (query r) k.publicKey.seed
              loc.position left.value right
        have backLeft : leftQ.AllDoneAt k past
            (fun left trL =>
              (((sfTreeOriginQuery r k trL (Fxmss.child loc 1) n).bindAt
                k trL (fun right trR =>
                  sfParentFromOriginQuery r trR loc.position left right)).erase
                    k trL >>= fun node => pure node.value) =
                ordinaryRight left) := by
          apply OriginQuery.allDoneAt_mono k past leftQ
            (fun left trL => left.Valid k trL) _
            (sf_tree_origin_allDone r k past (Fxmss.child loc 0) n)
          intro left trL leftValid
          let rightQ := sfTreeOriginQuery r k trL (Fxmss.child loc 1) n
          let ordinaryParent : OriginNode → Query Node := fun right =>
            parentHash (query r) k.publicKey.seed loc.position
              left.value right.value
          have both := OriginQuery.allDoneAt_and k trL rightQ
            (fun right trR => right.Valid k trR)
            (fun _ trR => ∃ suffix, trR = trL ++ suffix)
            (sf_tree_origin_allDone r k trL (Fxmss.child loc 1) n)
            (OriginQuery.allDoneAt_extends k trL rightQ)
          have backRight : rightQ.AllDoneAt k trL
              (fun right trR =>
                ((sfParentFromOriginQuery r trR loc.position left right).erase
                  k trR >>= fun node => pure node.value) =
                  ordinaryParent right) := by
            apply OriginQuery.allDoneAt_mono k trL rightQ _ _ both
            intro right trR ⟨rightValid,⟨suffix,eq⟩⟩
            subst trR
            exact sf_parent_from_origin_query_erases r k
              (trL ++ suffix) loc.position left right
              (left.valid_append k trL suffix leftValid) rightValid
          rw [OriginQuery.erase_bindAt_map_reachable k trL rightQ
            (fun right trR =>
              sfParentFromOriginQuery r trR loc.position left right)
            OriginNode.value ordinaryParent backRight]
          change (rightQ.erase k trL >>= ordinaryParent) = ordinaryRight left
          have mapBind : (rightQ.erase k trL >>= ordinaryParent) =
              ((rightQ.erase k trL >>= fun right => pure right.value) >>=
                fun right => parentHash (query r) k.publicKey.seed
                  loc.position left.value right) := by simp [ordinaryParent]
          rw [mapBind,ih trL (Fxmss.child loc 1)]
        simp only [sfTreeOriginQuery,shortcut,ite_false]
        rw [OriginQuery.erase_bindAt_map_reachable k past leftQ
          (fun left trL =>
            (sfTreeOriginQuery r k trL (Fxmss.child loc 1) n).bindAt k trL
              fun right trR =>
                sfParentFromOriginQuery r trR loc.position left right)
          OriginNode.value ordinaryRight backLeft]
        have mapBind : (leftQ.erase k past >>= ordinaryRight) =
            ((leftQ.erase k past >>= fun left => pure left.value) >>=
              fun left => Oracle.fxValue (query r) k
                (Fxmss.child loc 1) n >>= fun right =>
                  parentHash (query r) k.publicKey.seed
                    loc.position left right) := by simp [ordinaryRight]
        rw [mapBind,ih past (Fxmss.child loc 0)]
        simp only [Oracle.fxValue,shortcut,ite_false]

/-- The source-selected stateless XMSS value tree. -/
def slTreeOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) : Nat → Nat → OriginQuery OriginNode
  | 0, index => slLeafOriginQuery r k past p index
  | height+1, index =>
      (slTreeOriginQuery r k past p height (2*index)).bindAt k past
        fun left trL =>
          (slTreeOriginQuery r k trL p height (2*index+1)).bindAt k trL
            fun right trR =>
              slParentFromOriginQuery r trR p (height+1) index left right

theorem sl_tree_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (height index : Nat) :
    (slTreeOriginQuery r k past p height index).AllDoneAt k past
      (fun node tr => node.Valid k tr) := by
  induction height generalizing past index with
  | zero => exact sl_leaf_origin_allDone r k past p index
  | succ n ih =>
      simp only [slTreeOriginQuery]
      apply OriginQuery.bindAt_allDoneAt
      apply OriginQuery.allDoneAt_mono k past
        (slTreeOriginQuery r k past p n (2*index))
        (fun _ _ => True) _ (OriginQuery.allDoneAt_true k past _)
      intro left trL _
      apply OriginQuery.bindAt_allDoneAt
      apply OriginQuery.allDoneAt_mono k trL
        (slTreeOriginQuery r k trL p n (2*index+1))
        (fun _ _ => True) _ (OriginQuery.allDoneAt_true k trL _)
      intro right trR _
      exact sl_parent_from_origin_query_allDone r k trR p
        (n+1) index left right

theorem sl_tree_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (height index : Nat) :
    (slTreeOriginQuery r k past p height index).SourceSound k past := by
  induction height generalizing past index with
  | zero => exact sl_leaf_origin_sound r k past p index
  | succ n ih =>
      simp only [slTreeOriginQuery]
      let leftQ := slTreeOriginQuery r k past p n (2*index)
      apply OriginQuery.bindAt_sound_reachable k past leftQ
        (fun left trL =>
          (slTreeOriginQuery r k trL p n (2*index+1)).bindAt k trL
            fun right trR =>
              slParentFromOriginQuery r trR p (n+1) index left right)
        (ih past (2*index))
      apply OriginQuery.allDoneAt_mono k past leftQ
        (fun left trL => left.Valid k trL) _
        (sl_tree_origin_allDone r k past p n (2*index))
      intro left trL leftValid
      let rightQ := slTreeOriginQuery r k trL p n (2*index+1)
      apply OriginQuery.bindAt_sound_reachable k trL rightQ
        (fun right trR =>
          slParentFromOriginQuery r trR p (n+1) index left right)
        (ih trL (2*index+1))
      have both := OriginQuery.allDoneAt_and k trL rightQ
        (fun right trR => right.Valid k trR)
        (fun _ trR => ∃ suffix, trR = trL ++ suffix)
        (sl_tree_origin_allDone r k trL p n (2*index+1))
        (OriginQuery.allDoneAt_extends k trL rightQ)
      apply OriginQuery.allDoneAt_mono k trL rightQ _ _ both
      intro right trR ⟨rightValid,⟨suffix,eq⟩⟩
      subst trR
      exact sl_parent_from_origin_query_sound r k (trL ++ suffix)
        p (n+1) index left right
        (left.valid_append k trL suffix leftValid) rightValid

theorem sl_tree_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (height index : Nat) :
    ((slTreeOriginQuery r k past p height index).erase k past >>=
      fun result => pure result.value) =
      Oracle.tree
        (Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p)
        (Oracle.slParent (query r) k.publicKey.seed p) height index := by
  induction height generalizing past index with
  | zero => exact sl_leaf_origin_erases r k past p index
  | succ n ih =>
      let leftQ := slTreeOriginQuery r k past p n (2*index)
      let ordinaryRight : OriginNode → Query Node := fun left =>
        Oracle.tree
          (Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p)
          (Oracle.slParent (query r) k.publicKey.seed p) n (2*index+1) >>=
          fun right => Oracle.slParent (query r) k.publicKey.seed
            p (n+1) index left.value right
      have backLeft : leftQ.AllDoneAt k past
          (fun left trL =>
            (((slTreeOriginQuery r k trL p n (2*index+1)).bindAt
              k trL (fun right trR =>
                slParentFromOriginQuery r trR p (n+1) index left right)).erase
                  k trL >>= fun node => pure node.value) =
              ordinaryRight left) := by
        apply OriginQuery.allDoneAt_mono k past leftQ
          (fun left trL => left.Valid k trL) _
          (sl_tree_origin_allDone r k past p n (2*index))
        intro left trL leftValid
        let rightQ := slTreeOriginQuery r k trL p n (2*index+1)
        let ordinaryParent : OriginNode → Query Node := fun right =>
          Oracle.slParent (query r) k.publicKey.seed p (n+1) index
            left.value right.value
        have both := OriginQuery.allDoneAt_and k trL rightQ
          (fun right trR => right.Valid k trR)
          (fun _ trR => ∃ suffix, trR = trL ++ suffix)
          (sl_tree_origin_allDone r k trL p n (2*index+1))
          (OriginQuery.allDoneAt_extends k trL rightQ)
        have backRight : rightQ.AllDoneAt k trL
            (fun right trR =>
              ((slParentFromOriginQuery r trR p (n+1) index left right).erase
                k trR >>= fun node => pure node.value) =
                ordinaryParent right) := by
          apply OriginQuery.allDoneAt_mono k trL rightQ _ _ both
          intro right trR ⟨rightValid,⟨suffix,eq⟩⟩
          subst trR
          exact sl_parent_from_origin_query_erases r k
            (trL ++ suffix) p (n+1) index left right
            (left.valid_append k trL suffix leftValid) rightValid
        rw [OriginQuery.erase_bindAt_map_reachable k trL rightQ
          (fun right trR =>
            slParentFromOriginQuery r trR p (n+1) index left right)
          OriginNode.value ordinaryParent backRight]
        change (rightQ.erase k trL >>= ordinaryParent) = ordinaryRight left
        have mapBind : (rightQ.erase k trL >>= ordinaryParent) =
            ((rightQ.erase k trL >>= fun right => pure right.value) >>=
              fun right => Oracle.slParent (query r) k.publicKey.seed
                p (n+1) index left.value right) := by simp [ordinaryParent]
        rw [mapBind,ih trL (2*index+1)]
      simp only [slTreeOriginQuery]
      rw [OriginQuery.erase_bindAt_map_reachable k past leftQ
        (fun left trL =>
          (slTreeOriginQuery r k trL p n (2*index+1)).bindAt k trL
            fun right trR =>
              slParentFromOriginQuery r trR p (n+1) index left right)
        OriginNode.value ordinaryRight backLeft]
      have mapBind : (leftQ.erase k past >>= ordinaryRight) =
          ((leftQ.erase k past >>= fun left => pure left.value) >>=
            fun left => Oracle.tree
              (Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p)
              (Oracle.slParent (query r) k.publicKey.seed p) n (2*index+1) >>=
                fun right => Oracle.slParent (query r) k.publicKey.seed
                  p (n+1) index left right) := by simp [ordinaryRight]
      rw [mapBind,ih past (2*index)]
      rfl

end Shrincs.Security.ROM.FirstHidden
