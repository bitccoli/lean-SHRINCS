import Proofs.IssuedWallet
import Proofs.OpeningBlockSeparation

namespace Shrincs.Security

variable [HashSemantics]
set_option exponentiation.threshold 512

private theorem sfPath_chains_only (seed : Node) (p : Position)
    (base : Tree Node) (auth : List Node)
    (k : WotsKey) (w : Node) (vs : List Node) :
    Call.chains k w vs ∈ ((sfPath p base auth).eval seed).calls ↔
      Call.chains k w vs ∈ (base.eval seed).calls := by
  induction auth generalizing p base with
  | nil => rfl
  | cons sibling rest ih =>
      rw [sfPath,ih]
      simp [packed,Tree.eval,Forest.ofList,Forest.eval,Op.call]

theorem chainTree_calls (seed : Node) (k : WotsKey)
    (m : Tree Node) (vs : List Node) :
    ((chainTree k m vs).eval seed).calls =
      Call.chains k (m.eval seed).value vs :: (m.eval seed).calls := by
  simp [chainTree,packed,Tree.eval,ofList_calls,ofList_eval,
    Op.call,Function.comp_def]
  intro x bytes length member eq
  cases eq
  rfl

private theorem chainTree_chains_unique (seed : Node) (k : WotsKey)
    (m : Tree Node) (vs : List Node)
    (key : WotsKey) (word : Node) (values : List Node)
    (member : Call.chains key word values ∈
      ((chainTree k m vs).eval seed).calls)
    (noChains : ∀ k w vs,
      Call.chains k w vs ∉ (m.eval seed).calls) :
    key = k ∧ word = (m.eval seed).value ∧ values = vs := by
  rw [chainTree_calls] at member
  rcases List.mem_cons.mp member with same | inside
  · cases same
    exact ⟨rfl,rfl,rfl⟩
  · exact False.elim (noChains key word values inside)

/-- A decoded stateful opening contains one WOTS chain call. In particular,
    two calls at its stateful site carry identical words and chain values. -/
theorem opening_sf_chains_unique
    {pk : StatefulPublicKey} {z : Triple} {o : Opening}
    {p : Position} {w w' : Node} {vs vs' : List Node}
    (opened : opening pk z = some o)
    (first : Call.chains (.sf p) w vs ∈ (o.tree.eval pk.seed).calls)
    (second : Call.chains (.sf p) w' vs' ∈ (o.tree.eval pk.seed).calls) :
    (w,vs) = (w',vs') := by
  cases dec : decodeSignature z.signature with
  | none => simp [opening,dec] at opened
  | some sig =>
      cases sig with
      | stateful s =>
          simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,
            Option.bind_eq_some_iff] at opened
          obtain ⟨framed,_,ds,_,_,_,eq⟩ := opened
          cases eq
          let word := grindHash evalHash pk.seed s.position
            (messageHash evalHash s.randomizer pk.seed pk.sfRoot
              s.position framed) s.counter
          have baseFirst : Call.chains (.sf p) w vs ∈
              ((chainTree (.sf s.position) (.input word) s.chains).eval pk.seed).calls :=
            (sfPath_chains_only pk.seed s.position
              (chainTree (.sf s.position) (.input word) s.chains)
              s.path (.sf p) w vs).mp first
          have baseSecond : Call.chains (.sf p) w' vs' ∈
              ((chainTree (.sf s.position) (.input word) s.chains).eval pk.seed).calls :=
            (sfPath_chains_only pk.seed s.position
              (chainTree (.sf s.position) (.input word) s.chains)
              s.path (.sf p) w' vs').mp second
          have noChains : ∀ k w vs,
              Call.chains k w vs ∉ ((Tree.input word).eval pk.seed).calls := by
            intro k w vs
            simp [Tree.eval]
          obtain ⟨_,wordEq,valuesEq⟩ := chainTree_chains_unique
            pk.seed (.sf s.position) (.input word) s.chains
            (.sf p) w vs baseFirst noChains
          obtain ⟨_,wordEq',valuesEq'⟩ := chainTree_chains_unique
            pk.seed (.sf s.position) (.input word) s.chains
            (.sf p) w' vs' baseSecond noChains
          exact Prod.ext (wordEq.trans wordEq'.symm)
            (valuesEq.trans valuesEq'.symm)
      | stateless s =>
          have position := opening_sf_call_position opened first
          have decoded : sfPosition? z = none := by
            simp [sfPosition?,dec]
          rw [decoded] at position
          cases position

omit [HashSemantics] in
/-- Stateful `book` calls at one physical WOTS leaf are identical in the
    actual sampled game. Distinct reservations cannot select that leaf twice. -/
theorem sampled_book_stateful_site_deterministic
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Shared.Trace} {last : Shared.Table}
    (run : (ROM.game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    {p : Position} {w w' : Node} {vs vs' : List Node}
    (first : letI : HashSemantics := ROM.world last
      Call.chains (.sf p) w vs ∈ book pk t)
    (second : letI : HashSemantics := ROM.world last
      Call.chains (.sf p) w' vs' ∈ book pk t) :
    (w,vs) = (w',vs') := by
  letI : HashSemantics := ROM.world last
  have wallet := sampled_game_issued_wallet_inv run
  obtain ⟨z₁,issued₁,_,o₁,checked₁,call₁⟩ :=
    ROM.FirstHidden.logged_chain_signer_origin run first
  obtain ⟨z₂,issued₂,_,o₂,checked₂,call₂⟩ :=
    ROM.FirstHidden.logged_chain_signer_origin run second
  have opened₁ := checked_some_opening checked₁
  have opened₂ := checked_some_opening checked₂
  have pos₁ := opening_sf_call_position opened₁ call₁
  have pos₂ := opening_sf_call_position opened₂ call₂
  have sameZ := issued_position_unique t.issued wallet.2
    z₁ issued₁ z₂ issued₂ p pos₁ pos₂
  subst z₂
  have sameO : o₁ = o₂ := Option.some.inj
    (checked₁.symm.trans checked₂)
  subst o₂
  exact opening_sf_chains_unique opened₁ call₁ call₂

end Shrincs.Security
