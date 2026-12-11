import Proofs.OriginLeafInput

namespace Shrincs.Security.ROM.FirstHidden
open Shared

def sfNodeChainsQuery (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain : Nat) :
    List Nat → OriginQuery (List OriginNode)
  | [] => .done []
  | digit :: rest =>
      (sfChainNodeQuery r k past p chain digit).bindAt k past
        (fun tip tr =>
          (sfNodeChainsQuery r k tr p (chain+1) rest).bindAt k tr
            (fun tips _ => .done (tip :: tips)))

theorem sf_node_chains_sound (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain : Nat) (digits : List Nat) :
    (sfNodeChainsQuery r k past p chain digits).SourceSound k past := by
  induction digits generalizing past chain with
  | nil => trivial
  | cons digit rest ih =>
      apply OriginQuery.bindAt_sound
        (sf_chain_node_sound r k past p chain digit)
      intro tip tr
      apply OriginQuery.bindAt_sound (ih tr (chain+1))
      intro tips tr'
      trivial

theorem sf_node_chains_erases (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain : Nat) (digits : List Nat) :
    ((sfNodeChainsQuery r k past p chain digits).erase k past >>=
      fun tips => pure (tips.map OriginNode.value)) =
    Oracle.chains (Oracle.sfSecret (query r) k p)
      (Oracle.sfStep (query r) k.publicKey.seed p) chain digits := by
  induction digits generalizing past chain with
  | nil => rfl
  | cons digit rest ih =>
      let tail : Query (List Node) :=
        Oracle.chains (Oracle.sfSecret (query r) k p)
          (Oracle.sfStep (query r) k.publicKey.seed p) (chain+1) rest
      let next : OriginNode → Query (List Node) := fun tip =>
        tail >>= fun tips => pure (tip.value :: tips)
      have back (tip : OriginNode) (tr : Trace) :
          ((((sfNodeChainsQuery r k tr p (chain+1) rest).bindAt k tr
            (fun tips _ => .done (tip :: tips))).erase k tr) >>=
              fun tips => pure (tips.map OriginNode.value)) = next tip := by
        rw [OriginQuery.erase_bindAt_map k tr
          (sfNodeChainsQuery r k tr p (chain+1) rest)
          (fun tips _ => .done (tip :: tips))
          (fun tips => tips.map OriginNode.value)
          (fun tips => pure (tip.value :: tips.map OriginNode.value))
          (by intros; rfl)]
        simpa [next,tail,bind_assoc] using
          congrArg (fun q : Query (List Node) =>
            q >>= fun tips => pure (tip.value :: tips)) (ih tr (chain+1))
      change ((((sfChainNodeQuery r k past p chain digit).bindAt k past
          (fun tip tr =>
            (sfNodeChainsQuery r k tr p (chain+1) rest).bindAt k tr
              (fun tips _ => .done (tip :: tips)))).erase k past) >>=
                fun tips => pure (tips.map OriginNode.value)) = _
      rw [OriginQuery.erase_bindAt_map k past
        (sfChainNodeQuery r k past p chain digit)
        (fun tip tr =>
          (sfNodeChainsQuery r k tr p (chain+1) rest).bindAt k tr
            (fun tips _ => .done (tip :: tips)))
        (fun tips => tips.map OriginNode.value) next back]
      calc
        _ = ((sfChainNodeQuery r k past p chain digit).erase k past >>=
              fun tip => pure tip.value) >>=
                fun value => tail >>= fun tips => pure (value :: tips) := by
                  simp [next]
        _ = _ := by
          rw [sf_chain_node_erases]
          rfl

theorem sf_node_chains_valid (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain : Nat)
    (digits : List Nat) (H : Bytes → Digest) :
    let result := (sfNodeChainsQuery r k past p chain digits).eraseState k past |>.read H
    AllValidOriginNodes k result.2 result.1 := by
  induction digits generalizing past chain with
  | nil =>
      simp [sfNodeChainsQuery,OriginQuery.eraseState,Query.read,
        AllValidOriginNodes]
  | cons digit rest ih =>
      let front := sfChainNodeQuery r k past p chain digit
      let first := (front.eraseState k past).read H
      let tail := sfNodeChainsQuery r k first.2 p (chain+1) rest
      let second := (tail.eraseState k first.2).read H
      have shape :
          ((sfNodeChainsQuery r k past p chain (digit::rest)).eraseState k past).read H =
            (first.1 :: second.1,second.2) := by
        change ((front.bindAt k past (fun tip tr =>
          (sfNodeChainsQuery r k tr p (chain+1) rest).bindAt k tr
            (fun tips _ => .done (tip :: tips)))).eraseState k past).read H = _
        rw [OriginQuery.eraseState_read_bindAt]
        rw [OriginQuery.eraseState_read_bindAt]
        rfl
      change AllValidOriginNodes k
        (((sfNodeChainsQuery r k past p chain (digit::rest)).eraseState k past).read H).2
        (((sfNodeChainsQuery r k past p chain (digit::rest)).eraseState k past).read H).1
      rw [shape]
      change AllValidOriginNodes k second.2 (first.1 :: second.1)
      unfold AllValidOriginNodes
      intro node mem
      rcases List.mem_cons.mp mem with rfl | later
      · have head : first.1.Valid k first.2 :=
          sf_chain_node_valid r k past p chain digit H
        have extended := first.1.valid_append k first.2
          ((tail.erase k first.2).audit H).2 head
        have terminal := tail.eraseState_trace k first.2 H
        simpa only [first,tail,second,← terminal] using extended
      · exact ih first.2 (chain+1) node later

/-- Valid tip origins and list length hold for every oracle-reply branch. -/
theorem sf_node_chains_allDone (r : Phase) (k : StatefulSecretKey)
    (past : Trace) (p : Position) (chain : Nat) (digits : List Nat) :
    (sfNodeChainsQuery r k past p chain digits).AllDoneAt k past
      (fun tips tr => AllValidOriginNodes k tr tips ∧
        tips.length = digits.length) := by
  induction digits generalizing past chain with
  | nil =>
      exact ⟨by intro node mem; simp at mem,rfl⟩
  | cons digit rest ih =>
      apply OriginQuery.bindAt_allDoneAt
      apply OriginQuery.allDoneAt_mono k past
        (sfChainNodeQuery r k past p chain digit)
        (fun tip tr => tip.Valid k tr)
        (fun tip tr =>
          ((sfNodeChainsQuery r k tr p (chain+1) rest).bindAt k tr
            (fun tips _ => .done (tip::tips))).AllDoneAt k tr
              (fun tips tr' => AllValidOriginNodes k tr' tips ∧
                tips.length = (digit::rest).length))
        (sf_chain_node_allDone r k past p chain digit)
      intro tip tr validTip
      apply OriginQuery.bindAt_allDoneAt
      let tail := sfNodeChainsQuery r k tr p (chain+1) rest
      have both := OriginQuery.allDoneAt_and k tr tail
        (fun tips tr' => AllValidOriginNodes k tr' tips ∧ tips.length = rest.length)
        (fun _ tr' => ∃ suffix, tr' = tr ++ suffix)
        (ih tr (chain+1)) (OriginQuery.allDoneAt_extends k tr tail)
      apply OriginQuery.allDoneAt_mono k tr tail
        (fun tips tr' =>
          (AllValidOriginNodes k tr' tips ∧ tips.length = rest.length) ∧
          ∃ suffix, tr' = tr ++ suffix)
        (fun tips tr' =>
          AllValidOriginNodes k tr' (tip::tips) ∧
          (tip::tips).length = (digit::rest).length)
        both
      intro tips tr' h
      rcases h with ⟨⟨validTail,lengthTail⟩,⟨suffix,eq⟩⟩
      constructor
      · intro node mem
        rcases List.mem_cons.mp mem with rfl | later
        · have extended := OriginNode.valid_append k tr suffix node validTip
          simpa [eq] using extended
        · exact validTail node later
      · simp [lengthTail]

end Shrincs.Security.ROM.FirstHidden
