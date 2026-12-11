import Proofs.OriginForsNode

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def forsLeafOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (index : Nat) :
    OriginQuery OriginNode :=
  (forsSecretNodeQuery r k past site index).bindAt k past
    fun secret tr => forsHashFromOriginQuery r tr site 0 index secret

theorem fors_leaf_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (index : Nat) :
    (forsLeafOriginQuery r k past site index).SourceSound k past := by
  let secretQ := forsSecretNodeQuery r k past site index
  apply OriginQuery.bindAt_sound_reachable k past secretQ _
    (fors_secret_node_sound r k past site index)
  apply OriginQuery.allDoneAt_mono k past secretQ
    (fun secret tr => secret.Valid k tr) _
    (fors_secret_node_allDone r k past site index)
  intro secret tr valid
  exact fors_hash_from_origin_query_sound r k tr site 0 index secret valid

theorem fors_leaf_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (index : Nat) :
    (forsLeafOriginQuery r k past site index).AllDoneAt k past
      (fun node tr => node.Valid k tr) := by
  let secretQ := forsSecretNodeQuery r k past site index
  apply OriginQuery.bindAt_allDoneAt k past secretQ
    (fun secret tr => forsHashFromOriginQuery r tr site 0 index secret)
  apply OriginQuery.allDoneAt_mono k past secretQ (fun _ _ => True) _
    (OriginQuery.allDoneAt_true k past secretQ)
  intro secret tr _
  exact fors_hash_from_origin_query_allDone r k tr site 0 index secret

theorem fors_leaf_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (index : Nat) :
    ((forsLeafOriginQuery r k past site index).erase k past >>=
      fun node => pure node.value) =
      (Oracle.tweak (query r) k.publicKey.seed site.position
        (.forsPrf site.keypair.toUInt32 index.toUInt32) k.skSeed.val >>=
          fun secret => Oracle.forsHash (query r) k.publicKey.seed site
            0 index secret.val) := by
  let secretQ := forsSecretNodeQuery r k past site index
  let ordinary : OriginNode → Query Node := fun secret =>
    Oracle.forsHash (query r) k.publicKey.seed site 0 index secret.value.val
  have back : secretQ.AllDoneAt k past
      (fun secret tr =>
        ((forsHashFromOriginQuery r tr site 0 index secret).erase k tr >>=
          fun node => pure node.value) = ordinary secret) := by
    apply OriginQuery.allDoneAt_mono k past secretQ
      (fun secret tr => secret.Valid k tr) _
      (fors_secret_node_allDone r k past site index)
    intro secret tr valid
    exact fors_hash_from_origin_query_erases r k tr site 0 index secret valid
  change ((secretQ.bindAt k past (fun secret tr =>
    forsHashFromOriginQuery r tr site 0 index secret)).erase k past >>=
      fun node => pure node.value) = _
  rw [OriginQuery.erase_bindAt_map_reachable k past secretQ
    (fun secret tr => forsHashFromOriginQuery r tr site 0 index secret)
    OriginNode.value ordinary back]
  have mapBind : (secretQ.erase k past >>= ordinary) =
      ((secretQ.erase k past >>= fun secret => pure secret.value) >>=
        fun secret => Oracle.forsHash (query r) k.publicKey.seed site
          0 index secret.val) := by simp [ordinary]
  rw [mapBind,fors_secret_node_erases]

/-- The FORS value tree with selected secret, leaf, and parent operands. -/
def forsTreeOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) :
    Nat → Nat → OriginQuery OriginNode
  | 0, index => forsLeafOriginQuery r k past site index
  | height+1, index =>
      (forsTreeOriginQuery r k past site height (2*index)).bindAt k past
        fun left trL =>
          (forsTreeOriginQuery r k trL site height (2*index+1)).bindAt k trL
            fun right trR =>
              forsParentFromOriginQuery r trR site (height+1) index left right

attribute [local irreducible] forsLeafOriginQuery

theorem fors_tree_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (height index : Nat) :
    (forsTreeOriginQuery r k past site height index).AllDoneAt k past
      (fun node tr => node.Valid k tr) := by
  induction height generalizing past index with
  | zero => exact fors_leaf_origin_allDone r k past site index
  | succ n ih =>
      simp only [forsTreeOriginQuery]
      apply OriginQuery.bindAt_allDoneAt
      apply OriginQuery.allDoneAt_mono k past
        (forsTreeOriginQuery r k past site n (2*index))
        (fun _ _ => True) _ (OriginQuery.allDoneAt_true k past _)
      intro left trL _
      apply OriginQuery.bindAt_allDoneAt
      apply OriginQuery.allDoneAt_mono k trL
        (forsTreeOriginQuery r k trL site n (2*index+1))
        (fun _ _ => True) _ (OriginQuery.allDoneAt_true k trL _)
      intro right trR _
      exact fors_parent_from_origin_query_allDone r k trR site
        (n+1) index left right

theorem fors_tree_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (height index : Nat) :
    (forsTreeOriginQuery r k past site height index).SourceSound k past := by
  induction height generalizing past index with
  | zero => exact fors_leaf_origin_sound r k past site index
  | succ n ih =>
      simp only [forsTreeOriginQuery]
      let leftQ := forsTreeOriginQuery r k past site n (2*index)
      apply OriginQuery.bindAt_sound_reachable k past leftQ
        (fun left trL =>
          (forsTreeOriginQuery r k trL site n (2*index+1)).bindAt k trL
            fun right trR =>
              forsParentFromOriginQuery r trR site (n+1) index left right)
        (ih past (2*index))
      apply OriginQuery.allDoneAt_mono k past leftQ
        (fun left trL => left.Valid k trL) _
        (fors_tree_origin_allDone r k past site n (2*index))
      intro left trL leftValid
      let rightQ := forsTreeOriginQuery r k trL site n (2*index+1)
      apply OriginQuery.bindAt_sound_reachable k trL rightQ
        (fun right trR =>
          forsParentFromOriginQuery r trR site (n+1) index left right)
        (ih trL (2*index+1))
      have both := OriginQuery.allDoneAt_and k trL rightQ
        (fun right trR => right.Valid k trR)
        (fun _ trR => ∃ suffix, trR = trL ++ suffix)
        (fors_tree_origin_allDone r k trL site n (2*index+1))
        (OriginQuery.allDoneAt_extends k trL rightQ)
      apply OriginQuery.allDoneAt_mono k trL rightQ _ _ both
      intro right trR ⟨rightValid,⟨suffix,eq⟩⟩
      subst trR
      exact fors_parent_from_origin_query_sound r k (trL ++ suffix)
        site (n+1) index left right
        (left.valid_append k trL suffix leftValid) rightValid

theorem fors_tree_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (site : Stateless.Site) (height index : Nat) :
    ((forsTreeOriginQuery r k past site height index).erase k past >>=
      fun node => pure node.value) =
      Oracle.tree
        (fun j => Oracle.tweak (query r) k.publicKey.seed site.position
          (.forsPrf site.keypair.toUInt32 j.toUInt32) k.skSeed.val >>=
            fun secret => Oracle.forsHash (query r) k.publicKey.seed site
              0 j secret.val)
        (Oracle.forsParent (query r) k.publicKey.seed site)
        height index := by
  induction height generalizing past index with
  | zero => exact fors_leaf_origin_erases r k past site index
  | succ n ih =>
      let leaf : Nat → Query Node := fun j =>
        Oracle.tweak (query r) k.publicKey.seed site.position
          (.forsPrf site.keypair.toUInt32 j.toUInt32) k.skSeed.val >>=
            fun secret => Oracle.forsHash (query r) k.publicKey.seed site
              0 j secret.val
      let parent := Oracle.forsParent (query r) k.publicKey.seed site
      let leftQ := forsTreeOriginQuery r k past site n (2*index)
      let ordinaryRight : OriginNode → Query Node := fun left =>
        Oracle.tree leaf parent n (2*index+1) >>=
          fun right => parent (n+1) index left.value right
      have backLeft : leftQ.AllDoneAt k past
          (fun left trL =>
            (((forsTreeOriginQuery r k trL site n (2*index+1)).bindAt
              k trL (fun right trR =>
                forsParentFromOriginQuery r trR site (n+1) index left right)).erase
                  k trL >>= fun node => pure node.value) =
              ordinaryRight left) := by
        apply OriginQuery.allDoneAt_mono k past leftQ
          (fun left trL => left.Valid k trL) _
          (fors_tree_origin_allDone r k past site n (2*index))
        intro left trL leftValid
        let rightQ := forsTreeOriginQuery r k trL site n (2*index+1)
        let ordinaryParent : OriginNode → Query Node := fun right =>
          parent (n+1) index left.value right.value
        have both := OriginQuery.allDoneAt_and k trL rightQ
          (fun right trR => right.Valid k trR)
          (fun _ trR => ∃ suffix, trR = trL ++ suffix)
          (fors_tree_origin_allDone r k trL site n (2*index+1))
          (OriginQuery.allDoneAt_extends k trL rightQ)
        have backRight : rightQ.AllDoneAt k trL
            (fun right trR =>
              ((forsParentFromOriginQuery r trR site (n+1) index left right).erase
                k trR >>= fun node => pure node.value) =
                ordinaryParent right) := by
          apply OriginQuery.allDoneAt_mono k trL rightQ _ _ both
          intro right trR ⟨rightValid,⟨suffix,eq⟩⟩
          subst trR
          exact fors_parent_from_origin_query_erases r k
            (trL ++ suffix) site (n+1) index left right
            (left.valid_append k trL suffix leftValid) rightValid
        rw [OriginQuery.erase_bindAt_map_reachable k trL rightQ
          (fun right trR =>
            forsParentFromOriginQuery r trR site (n+1) index left right)
          OriginNode.value ordinaryParent backRight]
        change (rightQ.erase k trL >>= ordinaryParent) = ordinaryRight left
        have mapBind : (rightQ.erase k trL >>= ordinaryParent) =
            ((rightQ.erase k trL >>= fun right => pure right.value) >>=
              fun right => parent (n+1) index left.value right) := by
          simp [ordinaryParent]
        rw [mapBind,ih trL (2*index+1)]
      simp only [forsTreeOriginQuery]
      rw [OriginQuery.erase_bindAt_map_reachable k past leftQ
        (fun left trL =>
          (forsTreeOriginQuery r k trL site n (2*index+1)).bindAt k trL
            fun right trR =>
              forsParentFromOriginQuery r trR site (n+1) index left right)
        OriginNode.value ordinaryRight backLeft]
      have mapBind : (leftQ.erase k past >>= ordinaryRight) =
          ((leftQ.erase k past >>= fun left => pure left.value) >>=
            fun left => Oracle.tree leaf parent n (2*index+1) >>=
              fun right => parent (n+1) index left right) := by
        simp [ordinaryRight]
      rw [mapBind,ih past (2*index)]
      rfl

end Shrincs.Security.ROM.FirstHidden
