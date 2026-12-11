import Proofs.OriginNode

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- A stateful secret PRF that returns the hash reply and its selected origin. -/
def sfSecretNodeQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain : Nat) : OriginQuery OriginNode :=
  .ask r (sfSecretOrigin k p chain)
    fun d => .done (OriginNode.fromReply past d)

theorem sf_secret_node_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain : Nat) :
    (sfSecretNodeQuery r k past p chain).SourceSound k past :=
  ⟨by simp [sfSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed],
    sf_secret_active k past p chain,fun _ => trivial⟩

theorem sf_secret_node_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain : Nat) :
    ((sfSecretNodeQuery r k past p chain).erase k past >>=
      fun result => pure result.value) =
      Oracle.sfSecret (query r) k p chain := by
  rfl

theorem sf_secret_node_valid (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain : Nat) (H : Bytes → Digest) :
    let result := (sfSecretNodeQuery r k past p chain).eraseState k past |>.read H
    result.1.Valid k result.2 := by
  change (OriginNode.fromReply past (H ((sfSecretOrigin k p chain).eval k past))).Valid k
    (past ++ [⟨r,(sfSecretOrigin k p chain).eval k past,
      H ((sfSecretOrigin k p chain).eval k past)⟩])
  exact OriginNode.fromReply_valid ..

theorem sf_secret_node_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain : Nat) :
    (sfSecretNodeQuery r k past p chain).AllDoneAt k past
      (fun node tr => node.Valid k tr) := by
  intro d
  exact OriginNode.fromReply_valid k past r
    ((sfSecretOrigin k p chain).eval k past) d

/-- The source expression for each step is built from the preceding tagged
    node; its new result is tagged with this step's reply index. -/
def sfWalkNodeQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain start : Nat)
    (node : OriginNode) : Nat → OriginQuery OriginNode
  | 0 => .done node
  | n+1 =>
      let expr := sfStepFromOriginExpr p chain start node
      .ask r expr fun d =>
        sfWalkNodeQuery r k (past ++ [⟨r,expr.eval k past,d⟩])
          p chain (start+1) (OriginNode.fromReply past d) n

theorem sf_walk_node_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain start n : Nat)
    (node : OriginNode) (valid : node.Valid k past) :
    (sfWalkNodeQuery r k past p chain start node n).SourceSound k past := by
  induction n generalizing past start node with
  | zero => trivial
  | succ n ih =>
      let expr := sfStepFromOriginExpr p chain start node
      obtain ⟨well,_,active⟩ :=
        sf_step_from_origin_sound k past p chain start node valid
      refine ⟨well,active,?_⟩
      intro d
      let input := expr.eval k past
      exact ih (past ++ [⟨r,input,d⟩]) (start+1)
        (OriginNode.fromReply past d)
        (OriginNode.fromReply_valid k past r input d)

theorem sf_walk_node_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain start n : Nat)
    (node : OriginNode) (valid : node.Valid k past) :
    ((sfWalkNodeQuery r k past p chain start node n).erase k past >>=
      fun result => pure result.value) =
      WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p chain)
        start node.value n := by
  induction n generalizing past start node with
  | zero => rfl
  | succ n ih =>
      let expr := sfStepFromOriginExpr p chain start node
      have inputEq :=
        (sf_step_from_origin_sound k past p chain start node valid).2.1
      change Query.ask r (expr.eval k past)
          (fun d => ((sfWalkNodeQuery r k
            (past ++ [⟨r,expr.eval k past,d⟩]) p chain (start+1)
            (OriginNode.fromReply past d) n).erase k
              (past ++ [⟨r,expr.eval k past,d⟩]) >>=
                fun result => pure result.value)) =
        Query.ask r
          (paddedSeed k.publicKey.seed ++
            addressBytes p (.chain chain.toUInt32 start.toUInt32) ++ node.value.val)
          (fun d => WotsC.walk
            (Oracle.sfStep (query r) k.publicKey.seed p chain)
            (start+1) (truncate16 d) n)
      rw [← inputEq]
      congr 1
      funext d
      let input := expr.eval k past
      have nextValid := OriginNode.fromReply_valid k past r input d
      simpa only [input,OriginNode.fromReply] using
        ih (past ++ [⟨r,input,d⟩]) (start+1)
          (OriginNode.fromReply past d) nextValid

theorem sf_walk_node_valid (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain start n : Nat)
    (node : OriginNode) (valid : node.Valid k past)
    (H : Bytes → Digest) :
    let result := (sfWalkNodeQuery r k past p chain start node n).eraseState k past |>.read H
    result.1.Valid k result.2 := by
  induction n generalizing past start node with
  | zero => exact valid
  | succ n ih =>
      let expr := sfStepFromOriginExpr p chain start node
      let input := expr.eval k past
      let row : Entry := ⟨r,input,H input⟩
      change (let result :=
        ((sfWalkNodeQuery r k (past ++ [row])
          p chain (start+1) (OriginNode.fromReply past (H input)) n).eraseState k
          (past ++ [row])).read H
        result.1.Valid k result.2)
      exact ih (past ++ [row]) (start+1)
        (OriginNode.fromReply past (H input))
        (OriginNode.fromReply_valid k past r input (H input))

theorem sf_walk_node_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain start n : Nat)
    (node : OriginNode) (valid : node.Valid k past) :
    (sfWalkNodeQuery r k past p chain start node n).AllDoneAt k past
      (fun result tr => result.Valid k tr) := by
  induction n generalizing past start node with
  | zero => exact valid
  | succ n ih =>
      intro d
      let expr := sfStepFromOriginExpr p chain start node
      let input := expr.eval k past
      exact ih (past ++ [⟨r,input,d⟩]) (start+1)
        (OriginNode.fromReply past d)
        (OriginNode.fromReply_valid k past r input d)

/-- A tagged stateful chain returns a node and a constructor-selected
    expression for its final value, including when the walk has zero steps. -/
def sfChainNodeQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain steps : Nat) :
    OriginQuery OriginNode :=
  (sfSecretNodeQuery r k past p chain).bindAt k past fun node tr =>
    sfWalkNodeQuery r k tr p chain 0 node steps

theorem sf_chain_node_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain steps : Nat) :
    (sfChainNodeQuery r k past p chain steps).SourceSound k past := by
  change (OriginQuery.ask r (sfSecretOrigin k p chain)
    (fun d => sfWalkNodeQuery r k
      (past ++ [⟨r,(sfSecretOrigin k p chain).eval k past,d⟩])
      p chain 0 (OriginNode.fromReply past d) steps)).SourceSound k past
  refine ⟨?_,sf_secret_active k past p chain,?_⟩
  · simp [sfSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed]
  · intro d
    let input := (sfSecretOrigin k p chain).eval k past
    exact sf_walk_node_sound r k (past ++ [⟨r,input,d⟩])
      p chain 0 steps (OriginNode.fromReply past d)
      (OriginNode.fromReply_valid k past r input d)

theorem sf_chain_node_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain steps : Nat) :
    ((sfChainNodeQuery r k past p chain steps).erase k past >>=
      fun result => pure result.value) =
      (Oracle.sfSecret (query r) k p chain >>= fun value =>
        WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p chain)
          0 value steps) := by
  let input := (sfSecretOrigin k p chain).eval k past
  change Query.ask r input (fun d =>
      (sfWalkNodeQuery r k (past ++ [⟨r,input,d⟩]) p chain 0
        (OriginNode.fromReply past d) steps).erase k
          (past ++ [⟨r,input,d⟩]) >>=
            fun result => pure result.value) =
    Query.ask r input (fun d =>
      WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p chain)
        0 (truncate16 d) steps)
  congr 1
  funext d
  exact sf_walk_node_erases r k (past ++ [⟨r,input,d⟩])
    p chain 0 steps (OriginNode.fromReply past d)
    (OriginNode.fromReply_valid k past r input d)

theorem sf_chain_node_valid (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain steps : Nat) (H : Bytes → Digest) :
    let result := (sfChainNodeQuery r k past p chain steps).eraseState k past |>.read H
    result.1.Valid k result.2 := by
  let input := (sfSecretOrigin k p chain).eval k past
  change (let result :=
    ((sfWalkNodeQuery r k (past ++ [⟨r,input,H input⟩]) p chain 0
      (OriginNode.fromReply past (H input)) steps).eraseState k
        (past ++ [⟨r,input,H input⟩])).read H
    result.1.Valid k result.2)
  exact sf_walk_node_valid r k (past ++ [⟨r,input,H input⟩])
    p chain 0 steps (OriginNode.fromReply past (H input))
    (OriginNode.fromReply_valid k past r input (H input)) H

theorem sf_chain_node_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain steps : Nat) :
    (sfChainNodeQuery r k past p chain steps).AllDoneAt k past
      (fun result tr => result.Valid k tr) := by
  apply OriginQuery.bindAt_allDoneAt k past
    (sfSecretNodeQuery r k past p chain)
    (fun node tr => sfWalkNodeQuery r k tr p chain 0 node steps)
  apply OriginQuery.allDoneAt_mono k past
    (sfSecretNodeQuery r k past p chain)
    (fun node tr => node.Valid k tr)
    (fun node tr =>
      (sfWalkNodeQuery r k tr p chain 0 node steps).AllDoneAt k tr
        (fun result tr' => result.Valid k tr'))
    (sf_secret_node_allDone r k past p chain)
  intro node tr valid
  exact sf_walk_node_allDone r k tr p chain 0 steps node valid

end Shrincs.Security.ROM.FirstHidden
