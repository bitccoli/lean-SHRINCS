import Proofs.OriginTree

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] slTreeOriginQuery

def xmssLeafOracle (r : Phase) (k : StatefulSecretKey)
    (p : Position) (j : Nat) : Query Node :=
  Oracle.slLeaf (query r) k.publicKey.seed k.skSeed p j

/-- XMSS authentication path, retaining the source tag on every sibling. -/
def xmssPathOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (level index : Nat) :
    Nat → OriginQuery (List OriginNode)
  | 0 => .done []
  | n+1 =>
      let sibling := if index%2 = 0 then index+1 else index-1
      (slTreeOriginQuery r k past p level sibling).bindAt k past
        fun node tr =>
          (xmssPathOriginQuery r k tr p (level+1) (index/2) n).bindAt
            k tr fun tail _ => .done (node::tail)

theorem xmss_path_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (level index n : Nat) :
    (xmssPathOriginQuery r k past p level index n).SourceSound k past := by
  induction n generalizing past level index with
  | zero => trivial
  | succ n ih =>
      simp only [xmssPathOriginQuery]
      apply OriginQuery.bindAt_sound
        (sl_tree_origin_sound r k past p level _)
      intro node tr
      apply OriginQuery.bindAt_sound (ih tr (level+1) (index/2))
      intro tail tr'
      trivial

theorem xmss_path_origin_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (level index n : Nat) :
    (xmssPathOriginQuery r k past p level index n).AllDoneAt k past
      (fun path tr => AllValidOriginNodes k tr path ∧ path.length = n) := by
  induction n generalizing past level index with
  | zero =>
      exact ⟨by intro node mem; simp at mem,rfl⟩
  | succ n ih =>
      let sibling := if index%2 = 0 then index+1 else index-1
      let treeQ := slTreeOriginQuery r k past p level sibling
      change (treeQ.bindAt k past (fun node tr =>
        (xmssPathOriginQuery r k tr p (level+1) (index/2) n).bindAt
          k tr fun tail _ => .done (node::tail))).AllDoneAt k past
        (fun path tr => AllValidOriginNodes k tr path ∧ path.length = n+1)
      apply OriginQuery.bindAt_allDoneAt
      apply OriginQuery.allDoneAt_mono k past treeQ
        (fun node tr => node.Valid k tr) _
        (sl_tree_origin_allDone r k past p level sibling)
      intro node tr nodeValid
      let pathQ := xmssPathOriginQuery r k tr p (level+1) (index/2) n
      apply OriginQuery.bindAt_allDoneAt
      have both := OriginQuery.allDoneAt_and k tr pathQ
        (fun path tr' => AllValidOriginNodes k tr' path ∧ path.length = n)
        (fun _ tr' => ∃ suffix, tr' = tr ++ suffix)
        (ih tr (level+1) (index/2))
        (OriginQuery.allDoneAt_extends k tr pathQ)
      apply OriginQuery.allDoneAt_mono k tr pathQ _ _ both
      intro path tr' ⟨⟨pathValid,length⟩,⟨suffix,eq⟩⟩
      subst tr'
      refine ⟨?_,by simp [length]⟩
      intro value mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact value.valid_append k tr suffix nodeValid
      · exact pathValid value later

theorem xmss_path_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (level index n : Nat) :
    ((xmssPathOriginQuery r k past p level index n).erase k past >>=
      fun path => pure (path.map OriginNode.value)) =
      Oracle.path (xmssLeafOracle r k p)
        (Oracle.slParent (query r) k.publicKey.seed p)
        level index n := by
  induction n generalizing past level index with
  | zero => rfl
  | succ n ih =>
      let sibling := if index%2 = 0 then index+1 else index-1
      let treeQ := slTreeOriginQuery r k past p level sibling
      let tailQ : Trace → OriginQuery (List OriginNode) := fun tr =>
        xmssPathOriginQuery r k tr p (level+1) (index/2) n
      let tailOracle := Oracle.path (xmssLeafOracle r k p)
        (Oracle.slParent (query r) k.publicKey.seed p)
        (level+1) (index/2) n
      let ordinary : OriginNode → Query (List Node) := fun node =>
        tailOracle >>= fun tail => pure (node.value::tail)
      have back (node : OriginNode) (tr : Trace) :
          (((tailQ tr).bindAt k tr
            (fun tail _ => .done (node::tail))).erase k tr >>=
              fun path => pure (path.map OriginNode.value)) =
            ordinary node := by
        rw [OriginQuery.erase_bindAt_map k tr (tailQ tr)
          (fun tail _ => .done (node::tail))
          (fun path => path.map OriginNode.value)
          (fun tail => pure (node.value::tail.map OriginNode.value))
          (by intros; rfl)]
        have mapBind :
            ((tailQ tr).erase k tr >>= fun tail =>
              pure (node.value::tail.map OriginNode.value)) =
            (((tailQ tr).erase k tr >>= fun tail =>
              pure (tail.map OriginNode.value)) >>=
                fun tail => pure (node.value::tail)) := by simp
        rw [mapBind,ih tr (level+1) (index/2)]
      change ((treeQ.bindAt k past (fun node tr =>
        (tailQ tr).bindAt k tr
          (fun tail _ => .done (node::tail)))).erase k past >>=
            fun path => pure (path.map OriginNode.value)) = _
      rw [OriginQuery.erase_bindAt_map k past treeQ
        (fun node tr => (tailQ tr).bindAt k tr
          (fun tail _ => .done (node::tail)))
        (fun path => path.map OriginNode.value) ordinary back]
      have mapBind : (treeQ.erase k past >>= ordinary) =
          ((treeQ.erase k past >>= fun node => pure node.value) >>=
            fun node => tailOracle >>= fun tail => pure (node::tail)) := by
        simp [ordinary]
      rw [mapBind,sl_tree_origin_erases]
      rfl

end Shrincs.Security.ROM.FirstHidden
