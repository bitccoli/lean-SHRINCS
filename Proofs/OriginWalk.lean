import Proofs.OriginQuery

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- A source-aware WOTS+C walk. Each step names the immediately preceding
    hash reply; the starting node is supplied by that reply. -/
def sfWalkOriginQuery (r : Phase) (p : Position) (chain : Nat)
    (producer : Nat) (value : Node) (start : Nat) : Nat → OriginQuery Node
  | 0 => .done value
  | n+1 =>
      .ask r (sfChainOrigin p chain.toUInt32 start.toUInt32 producer)
        fun d => sfWalkOriginQuery r p chain (producer+1)
          (truncate16 d) (start+1) n

theorem sf_walk_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain producer start n : Nat)
    (value : Node) (link : producer+1 = past.length) :
    (sfWalkOriginQuery r p chain producer value start n).SourceSound k past := by
  induction n generalizing past producer start value with
  | zero => trivial
  | succ n ih =>
      have early : producer < past.length := by omega
      refine ⟨sf_chain_well_formed past p chain.toUInt32 start.toUInt32
        producer past.length early early,
        sf_chain_active k past p chain.toUInt32 start.toUInt32 producer early,?_⟩
      intro d
      let row : Entry :=
        ⟨r,(sfChainOrigin p chain.toUInt32 start.toUInt32 producer).eval k past,d⟩
      have nextLink : producer+1+1 = (past ++ [row]).length := by
        simp [←link]
      exact ih (past ++ [row]) (producer+1) (start+1)
        (truncate16 d) nextLink

theorem sf_walk_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain producer start n : Nat)
    (value : Node) (link : producer+1 = past.length)
    (same : truncate16 past[producer].output = value) :
    (sfWalkOriginQuery r p chain producer value start n).erase k past =
      WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p chain)
        start value n := by
  induction n generalizing past producer start value with
  | zero => rfl
  | succ n ih =>
      have early : producer < past.length := by omega
      let expr := sfChainOrigin p chain.toUInt32 start.toUInt32 producer
      have inputEq : expr.eval k past =
          paddedSeed k.publicKey.seed ++
            addressBytes p (.chain chain.toUInt32 start.toUInt32) ++ value.val := by
        rw [sf_chain_exact k past p chain.toUInt32 start.toUInt32 producer early,same]
      change Query.ask r (expr.eval k past) (fun d =>
          (sfWalkOriginQuery r p chain (producer+1)
            (truncate16 d) (start+1) n).erase k
            (past ++ [⟨r,expr.eval k past,d⟩])) =
        Query.ask r
          (paddedSeed k.publicKey.seed ++
            addressBytes p (.chain chain.toUInt32 start.toUInt32) ++ value.val)
          (fun d => WotsC.walk
            (Oracle.sfStep (query r) k.publicKey.seed p chain)
            (start+1) (truncate16 d) n)
      rw [inputEq]
      congr 1
      funext d
      let row : Entry := ⟨r,expr.eval k past,d⟩
      have nextLink : producer+1+1 = (past ++ [row]).length := by
        simp [←link]
      have nextSame : truncate16 (past ++ [row])[producer+1].output =
          truncate16 d := by
        have atEnd : producer+1 = past.length := link
        simp [row,atEnd,List.getElem_append_right]
      simpa only [row,inputEq] using
        ih (past ++ [row]) (producer+1) (start+1)
          (truncate16 d) nextLink nextSame

/-- The corresponding source-aware WOTS-TW walk for the stateless path. -/
def slWalkOriginQuery (r : Phase) (s : Stateless.Site) (chain : Nat)
    (producer : Nat) (value : Node) (start : Nat) : Nat → OriginQuery Node
  | 0 => .done value
  | n+1 =>
      .ask r (slChainOrigin s chain start producer)
        fun d => slWalkOriginQuery r s chain (producer+1)
          (truncate16 d) (start+1) n

theorem sl_walk_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain producer start n : Nat)
    (value : Node) (link : producer+1 = past.length) :
    (slWalkOriginQuery r s chain producer value start n).SourceSound k past := by
  induction n generalizing past producer start value with
  | zero => trivial
  | succ n ih =>
      have early : producer < past.length := by omega
      refine ⟨?_,sl_chain_active k past s chain start producer early,?_⟩
      · simp [slChainOrigin,paddedPublicOrigin,OriginExpr.WellFormed,early]
      · intro d
        let row : Entry :=
          ⟨r,(slChainOrigin s chain start producer).eval k past,d⟩
        have nextLink : producer+1+1 = (past ++ [row]).length := by
          simp [←link]
        exact ih (past ++ [row]) (producer+1) (start+1)
          (truncate16 d) nextLink

theorem sl_walk_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain producer start n : Nat)
    (value : Node) (link : producer+1 = past.length)
    (same : truncate16 past[producer].output = value) :
    (slWalkOriginQuery r s chain producer value start n).erase k past =
      WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s chain)
        start value n := by
  induction n generalizing past producer start value with
  | zero => rfl
  | succ n ih =>
      have early : producer < past.length := by omega
      let expr := slChainOrigin s chain start producer
      have inputEq : expr.eval k past =
          paddedSeed k.publicKey.seed ++
            statelessAddressBytes s.position
              (.chain s.keypair.toUInt32 chain.toUInt32 start.toUInt32) ++ value.val := by
        rw [sl_chain_exact k past s chain start producer early,same]
      change Query.ask r (expr.eval k past) (fun d =>
          (slWalkOriginQuery r s chain (producer+1)
            (truncate16 d) (start+1) n).erase k
            (past ++ [⟨r,expr.eval k past,d⟩])) =
        Query.ask r
          (paddedSeed k.publicKey.seed ++
            statelessAddressBytes s.position
              (.chain s.keypair.toUInt32 chain.toUInt32 start.toUInt32) ++ value.val)
          (fun d => WotsC.walk
            (Oracle.slStep (query r) k.publicKey.seed s chain)
            (start+1) (truncate16 d) n)
      rw [inputEq]
      congr 1
      funext d
      let row : Entry := ⟨r,expr.eval k past,d⟩
      have nextLink : producer+1+1 = (past ++ [row]).length := by
        simp [←link]
      have nextSame : truncate16 (past ++ [row])[producer+1].output =
          truncate16 d := by
        have atEnd : producer+1 = past.length := link
        simp [row,atEnd,List.getElem_append_right]
      simpa only [row,inputEq] using
        ih (past ++ [row]) (producer+1) (start+1)
          (truncate16 d) nextLink nextSame

/-- One complete stateful WOTS+C chain: secret PRF and any number of steps. -/
def sfChainOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain steps : Nat) : OriginQuery Node :=
  (sfSecretOriginQuery r k p chain).bindAt k past fun value tr =>
    sfWalkOriginQuery r p chain (tr.length - 1) value 0 steps

theorem sf_chain_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain steps : Nat) :
    (sfChainOriginQuery r k past p chain steps).SourceSound k past := by
  change (OriginQuery.ask r (sfSecretOrigin k p chain)
    (fun d => sfWalkOriginQuery r p chain
      ((past ++ [(⟨r,(sfSecretOrigin k p chain).eval k past,d⟩ : Entry)]).length - 1)
      (truncate16 d) 0 steps)).SourceSound k past
  refine ⟨?_,sf_secret_active k past p chain,?_⟩
  · simp [sfSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed]
  · intro d
    let row : Entry := ⟨r,(sfSecretOrigin k p chain).eval k past,d⟩
    have link : past.length+1 = (past ++ [row]).length := by simp
    simpa using sf_walk_origin_sound r k (past ++ [row])
      p chain past.length 0 steps (truncate16 d) link

theorem sf_chain_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain steps : Nat) :
    (sfChainOriginQuery r k past p chain steps).erase k past =
      (Oracle.sfSecret (query r) k p chain >>= fun value =>
        WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p chain)
          0 value steps) := by
  let input := (sfSecretOrigin k p chain).eval k past
  simp only [sfChainOriginQuery,OriginQuery.bindAt,
    sfSecretOriginQuery,OriginQuery.erase]
  change Query.ask r input (fun d =>
      (sfWalkOriginQuery r p chain
        ((past ++ [(⟨r,input,d⟩ : Entry)]).length - 1)
        (truncate16 d) 0 steps).erase k
        (past ++ [⟨r,input,d⟩])) =
    Query.ask r input (fun d =>
      WotsC.walk (Oracle.sfStep (query r) k.publicKey.seed p chain)
        0 (truncate16 d) steps)
  congr 1
  funext d
  have length : (past ++ [(⟨r,input,d⟩ : Entry)]).length - 1 = past.length := by simp
  rw [length]
  have link : past.length+1 = (past ++ [(⟨r,input,d⟩ : Entry)]).length := by simp
  have same : truncate16 (past ++ [⟨r,input,d⟩])[past.length].output =
      truncate16 d := by simp [List.getElem_append_right]
  exact sf_walk_origin_erases r k (past ++ [⟨r,input,d⟩])
    p chain past.length 0 steps (truncate16 d) link same

/-- One complete stateless WOTS-TW chain: secret PRF and any number of steps. -/
def slChainOriginQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain steps : Nat) : OriginQuery Node :=
  (slSecretOriginQuery r s chain).bindAt k past fun value tr =>
    slWalkOriginQuery r s chain (tr.length - 1) value 0 steps

theorem sl_chain_origin_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain steps : Nat) :
    (slChainOriginQuery r k past s chain steps).SourceSound k past := by
  change (OriginQuery.ask r (slSecretOrigin s chain)
    (fun d => slWalkOriginQuery r s chain
      ((past ++ [(⟨r,(slSecretOrigin s chain).eval k past,d⟩ : Entry)]).length - 1)
      (truncate16 d) 0 steps)).SourceSound k past
  refine ⟨?_,sl_secret_active k past s chain,?_⟩
  · simp [slSecretOrigin,paddedPublicOrigin,OriginExpr.WellFormed]
  · intro d
    let row : Entry := ⟨r,(slSecretOrigin s chain).eval k past,d⟩
    have link : past.length+1 = (past ++ [row]).length := by simp
    simpa using sl_walk_origin_sound r k (past ++ [row])
      s chain past.length 0 steps (truncate16 d) link

theorem sl_chain_origin_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (s : Stateless.Site) (chain steps : Nat) :
    (slChainOriginQuery r k past s chain steps).erase k past =
      (Oracle.slSecret (query r) k.publicKey.seed k.skSeed s chain >>= fun value =>
        WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s chain)
          0 value steps) := by
  let input := (slSecretOrigin s chain).eval k past
  simp only [slChainOriginQuery,OriginQuery.bindAt,
    slSecretOriginQuery,OriginQuery.erase]
  change Query.ask r input (fun d =>
      (slWalkOriginQuery r s chain
        ((past ++ [(⟨r,input,d⟩ : Entry)]).length - 1)
        (truncate16 d) 0 steps).erase k
        (past ++ [⟨r,input,d⟩])) =
    Query.ask r input (fun d =>
      WotsC.walk (Oracle.slStep (query r) k.publicKey.seed s chain)
        0 (truncate16 d) steps)
  congr 1
  funext d
  have length : (past ++ [(⟨r,input,d⟩ : Entry)]).length - 1 = past.length := by simp
  rw [length]
  have link : past.length+1 = (past ++ [(⟨r,input,d⟩ : Entry)]).length := by simp
  have same : truncate16 (past ++ [⟨r,input,d⟩])[past.length].output =
      truncate16 d := by simp [List.getElem_append_right]
  exact sl_walk_origin_erases r k (past ++ [⟨r,input,d⟩])
    s chain past.length 0 steps (truncate16 d) link same

end Shrincs.Security.ROM.FirstHidden
