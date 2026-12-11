import Proofs.OriginNodeWalk

namespace Shrincs.Security.ROM.FirstHidden
open Shared

def slSecretNodeQuery (r : Phase) (_k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain : Nat) : OriginQuery OriginNode :=
  .ask r (slSecretOrigin s chain)
    fun d => .done (OriginNode.fromReply past d)

theorem sl_secret_node_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain : Nat) :
    (slSecretNodeQuery r k past s chain).SourceSound k past :=
  ⟨by simp [slSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed],
    sl_secret_active k past s chain,fun _ => trivial⟩

theorem sl_secret_node_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain : Nat) :
    ((slSecretNodeQuery r k past s chain).erase k past >>=
      fun result => pure result.value) =
      Oracle.slSecret (query r) k.publicKey.seed k.skSeed s chain := by
  rfl

theorem sl_secret_node_valid (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain : Nat) (H : Bytes → Digest) :
    let result := (slSecretNodeQuery r k past s chain).eraseState k past |>.read H
    result.1.Valid k result.2 := by
  change (OriginNode.fromReply past (H ((slSecretOrigin s chain).eval k past))).Valid k
    (past ++ [⟨r,(slSecretOrigin s chain).eval k past,
      H ((slSecretOrigin s chain).eval k past)⟩])
  exact OriginNode.fromReply_valid ..

theorem sl_secret_node_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain : Nat) :
    (slSecretNodeQuery r k past s chain).AllDoneAt k past
      (fun node tr => node.Valid k tr) := by
  intro d
  exact OriginNode.fromReply_valid k past r
    ((slSecretOrigin s chain).eval k past) d

def slWalkNodeQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain start : Nat)
    (node : OriginNode) : Nat → OriginQuery OriginNode
  | 0 => .done node
  | n+1 =>
      let expr := slStepFromOriginExpr s chain start node
      .ask r expr fun d =>
        slWalkNodeQuery r k (past ++ [⟨r,expr.eval k past,d⟩])
          s chain (start+1) (OriginNode.fromReply past d) n

theorem sl_walk_node_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain start n : Nat)
    (node : OriginNode) (valid : node.Valid k past) :
    (slWalkNodeQuery r k past s chain start node n).SourceSound k past := by
  induction n generalizing past start node with
  | zero => trivial
  | succ n ih =>
      let expr := slStepFromOriginExpr s chain start node
      obtain ⟨well,_,active⟩ :=
        sl_step_from_origin_sound k past s chain start node valid
      refine ⟨well,active,?_⟩
      intro d
      let input := expr.eval k past
      exact ih (past ++ [⟨r,input,d⟩]) (start+1)
        (OriginNode.fromReply past d)
        (OriginNode.fromReply_valid k past r input d)

theorem sl_walk_node_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain start n : Nat)
    (node : OriginNode) (valid : node.Valid k past) :
    ((slWalkNodeQuery r k past s chain start node n).erase k past >>=
      fun result => pure result.value) =
      WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s chain)
        start node.value n := by
  induction n generalizing past start node with
  | zero => rfl
  | succ n ih =>
      let expr := slStepFromOriginExpr s chain start node
      have inputEq :=
        (sl_step_from_origin_sound k past s chain start node valid).2.1
      change Query.ask r (expr.eval k past)
          (fun d => ((slWalkNodeQuery r k
            (past ++ [⟨r,expr.eval k past,d⟩]) s chain (start+1)
            (OriginNode.fromReply past d) n).erase k
              (past ++ [⟨r,expr.eval k past,d⟩]) >>=
                fun result => pure result.value)) =
        Query.ask r
          (paddedSeed k.publicKey.seed ++
            statelessAddressBytes s.position
              (.chain s.keypair.toUInt32 chain.toUInt32 start.toUInt32) ++
              node.value.val)
          (fun d => WotsC.walk
            (Oracle.slStep (query r) k.publicKey.seed s chain)
            (start+1) (truncate16 d) n)
      rw [← inputEq]
      congr 1
      funext d
      let input := expr.eval k past
      have nextValid := OriginNode.fromReply_valid k past r input d
      simpa only [input,OriginNode.fromReply] using
        ih (past ++ [⟨r,input,d⟩]) (start+1)
          (OriginNode.fromReply past d) nextValid

theorem sl_walk_node_valid (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain start n : Nat)
    (node : OriginNode) (valid : node.Valid k past)
    (H : Bytes → Digest) :
    let result := (slWalkNodeQuery r k past s chain start node n).eraseState k past |>.read H
    result.1.Valid k result.2 := by
  induction n generalizing past start node with
  | zero => exact valid
  | succ n ih =>
      let expr := slStepFromOriginExpr s chain start node
      let input := expr.eval k past
      let row : Entry := ⟨r,input,H input⟩
      change (let result :=
        ((slWalkNodeQuery r k (past ++ [row])
          s chain (start+1) (OriginNode.fromReply past (H input)) n).eraseState k
          (past ++ [row])).read H
        result.1.Valid k result.2)
      exact ih (past ++ [row]) (start+1)
        (OriginNode.fromReply past (H input))
        (OriginNode.fromReply_valid k past r input (H input))

theorem sl_walk_node_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain start n : Nat)
    (node : OriginNode) (valid : node.Valid k past) :
    (slWalkNodeQuery r k past s chain start node n).AllDoneAt k past
      (fun result tr => result.Valid k tr) := by
  induction n generalizing past start node with
  | zero => exact valid
  | succ n ih =>
      intro d
      let expr := slStepFromOriginExpr s chain start node
      let input := expr.eval k past
      exact ih (past ++ [⟨r,input,d⟩]) (start+1)
        (OriginNode.fromReply past d)
        (OriginNode.fromReply_valid k past r input d)

def slChainNodeQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain steps : Nat) :
    OriginQuery OriginNode :=
  (slSecretNodeQuery r k past s chain).bindAt k past fun node tr =>
    slWalkNodeQuery r k tr s chain 0 node steps

theorem sl_chain_node_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain steps : Nat) :
    (slChainNodeQuery r k past s chain steps).SourceSound k past := by
  change (OriginQuery.ask r (slSecretOrigin s chain)
    (fun d => slWalkNodeQuery r k
      (past ++ [⟨r,(slSecretOrigin s chain).eval k past,d⟩])
      s chain 0 (OriginNode.fromReply past d) steps)).SourceSound k past
  refine ⟨?_,sl_secret_active k past s chain,?_⟩
  · simp [slSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed]
  · intro d
    let input := (slSecretOrigin s chain).eval k past
    exact sl_walk_node_sound r k (past ++ [⟨r,input,d⟩])
      s chain 0 steps (OriginNode.fromReply past d)
      (OriginNode.fromReply_valid k past r input d)

theorem sl_chain_node_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain steps : Nat) :
    ((slChainNodeQuery r k past s chain steps).erase k past >>=
      fun result => pure result.value) =
      (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s chain >>= fun value =>
        WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s chain)
          0 value steps) := by
  let input := (slSecretOrigin s chain).eval k past
  change Query.ask r input (fun d =>
      (slWalkNodeQuery r k (past ++ [⟨r,input,d⟩]) s chain 0
        (OriginNode.fromReply past d) steps).erase k
          (past ++ [⟨r,input,d⟩]) >>=
            fun result => pure result.value) =
    Query.ask r input (fun d =>
      WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s chain)
        0 (truncate16 d) steps)
  congr 1
  funext d
  exact sl_walk_node_erases r k (past ++ [⟨r,input,d⟩])
    s chain 0 steps (OriginNode.fromReply past d)
    (OriginNode.fromReply_valid k past r input d)

theorem sl_chain_node_valid (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain steps : Nat) (H : Bytes → Digest) :
    let result := (slChainNodeQuery r k past s chain steps).eraseState k past |>.read H
    result.1.Valid k result.2 := by
  let input := (slSecretOrigin s chain).eval k past
  change (let result :=
    ((slWalkNodeQuery r k (past ++ [⟨r,input,H input⟩]) s chain 0
      (OriginNode.fromReply past (H input)) steps).eraseState k
        (past ++ [⟨r,input,H input⟩])).read H
    result.1.Valid k result.2)
  exact sl_walk_node_valid r k (past ++ [⟨r,input,H input⟩])
    s chain 0 steps (OriginNode.fromReply past (H input))
    (OriginNode.fromReply_valid k past r input (H input)) H

theorem sl_chain_node_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain steps : Nat) :
    (slChainNodeQuery r k past s chain steps).AllDoneAt k past
      (fun result tr => result.Valid k tr) := by
  apply OriginQuery.bindAt_allDoneAt k past
    (slSecretNodeQuery r k past s chain)
    (fun node tr => slWalkNodeQuery r k tr s chain 0 node steps)
  apply OriginQuery.allDoneAt_mono k past
    (slSecretNodeQuery r k past s chain)
    (fun node tr => node.Valid k tr)
    (fun node tr =>
      (slWalkNodeQuery r k tr s chain 0 node steps).AllDoneAt k tr
        (fun result tr' => result.Valid k tr'))
    (sl_secret_node_allDone r k past s chain)
  intro node tr valid
  exact sl_walk_node_allDone r k tr s chain 0 steps node valid

end Shrincs.Security.ROM.FirstHidden
