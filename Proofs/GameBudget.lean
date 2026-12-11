import Proofs.Forgery

namespace Shrincs.Security

variable [HashSemantics]
open Stateless

private def gates (seed : Node) (tree : Tree Node) := (tree.eval seed).calls.length

private theorem packed_gates (seed op xs) :
    gates seed (packed op xs) = (xs.map (gates seed)).sum + 1 := by
  simp [gates,packed,Tree.eval,ofList_calls,List.length_flatMap]
  rfl

@[simp] private theorem input_gates (seed v) : gates seed (.input v) = 0 := rfl

private theorem chain_gates (seed k m vs) :
    gates seed (chainTree k m vs) = gates seed m + 1 := by
  simp [chainTree,packed_gates,List.map_map,Function.comp_def,List.map_const']

private theorem path_gates (seed a h i m vs) :
    gates seed (addPath a h i m vs) = gates seed m + vs.length := by
  induction vs generalizing h i m <;> simp [addPath, *,packed_gates] <;> omega

private theorem sf_gates (seed p m vs) :
    gates seed (sfPath p m vs) = gates seed m + vs.length := by
  induction vs generalizing p m <;> simp [sfPath, *,packed_gates] <;> omega

private theorem fors_gates (seed s is vs) :
    ((forestTrees s is vs).map (gates seed)).sum ≤ 14*is.length := by
  induction is generalizing vs with
  | nil => simp [forestTrees]
  | cons i is ih =>
    cases vs with
    | nil => simp [forestTrees]
    | cons x vs =>
      simp only [forestTrees,List.map_cons,List.sum_cons,List.length_cons,path_gates,packed_gates,
        List.map_nil,List.sum_nil,Nat.add_zero,List.length_take,Nat.mul_succ]
      have := ih (vs.drop Params.forsHeight)
      change 0 + 1 + min 13 vs.length + _ ≤ _
      omega

private theorem ht_gates (seed m vs ss) :
    gates seed (hypertree m vs ss) ≤ gates seed m + 10*ss.length := by
  induction ss generalizing m vs with
  | nil => simp [hypertree]
  | cons s ss ih =>
    unfold hypertree
    apply Nat.le_trans (ih _ _)
    simp only [path_gates,chain_gates,List.length_drop,List.length_take,List.length_cons,Nat.mul_succ]
    omega

theorem opening_gates {pk x o} (h : opening pk x = some o) :
    (o.tree.eval pk.seed).calls.length ≤ (match o.header with | .sf .. => 256 | .sl _ => 191) := by
  cases dec : decodeSignature x.signature with
  | none => simp [opening,dec] at h
  | some s =>
    obtain ⟨wf,_⟩ := encode_decode dec
    cases s with
    | stateful s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,_,_,_,_,eq⟩ := h
      cases eq
      change gates _ (sfPath ..) ≤ 256
      rw [sf_gates,chain_gates,wf.2.2.2]
      change 0+1+(255-_) ≤ 256
      omega
    | stateless s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
      obtain ⟨f,_,eq⟩ := h
      cases eq
      change gates _ (hypertree ..) ≤ 191
      apply Nat.le_trans (ht_gates ..)
      rw [packed_gates]
      have hfors := fors_gates pk.seed (select pk s.r f).bottom (select pk s.r f).indices s.fors.val
      have hn : (select pk s.r f).indices.length = 10 := by simp [select,selectDigest]
      rw [hn] at hfors
      simp [Selection.sites,Params.layers]
      omega

theorem run_issued {k b fuel t a final x}
    (h : run k b fuel t a = some (final,x)) (ht : t.issued.length ≤ t.stateful+t.stateless) :
    final.issued.length ≤ final.stateful+final.stateless := by
  induction fuel generalizing t a with
  | zero => cases h
  | succ n ih =>
    cases a with
    | finish y => cases h; exact ht
    | hash bs next =>
      simp only [run] at h
      split at h
      · exact ih h ht
      · cases h
    | sign req next =>
      simp only [run] at h
      generalize er : (if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)) = res at h
      obtain ⟨w,slot⟩ := res
      split at h
      · cases h
      · apply ih h
        cases slot <;> split <;> simp_all [Bool.toNat] <;> omega

theorem records_budget {l b A e r t x} (runEq : @play _ coins l b A e r = some (t,x))
    (charged : within b (keyFromTape l e).publicKey t x = true) :
    (records (keyFromTape l e).publicKey t).length ≤ b.stateful+b.stateless := by
  have issued := run_issued runEq (by decide)
  have limits := (Bool.and_eq_true_iff.mp charged).1
  simp only [Bool.and_eq_true,decide_eq_true_eq] at limits
  exact Nat.le_trans (List.length_filterMap_le ..) (by omega)

theorem book_budget {l b A e r t x} (runEq : @play _ coins l b A e r = some (t,x))
    (charged : within b (keyFromTape l e).publicKey t x = true) :
    (book (keyFromTape l e).publicKey t).length ≤ 256*(b.stateful+b.stateless) := by
  let pk := (keyFromTape l e).publicKey
  have issued := run_issued runEq (by decide)
  have limits := (Bool.and_eq_true_iff.mp charged).1
  simp only [Bool.and_eq_true,decide_eq_true_eq] at limits
  have nr : (records pk t).length ≤ t.issued.length := List.length_filterMap_le ..
  have sum_le (rs : List Record) (valid : ∀ y ∈ rs, (y.opening.tree.eval pk.seed).calls.length ≤ 256) :
      (rs.flatMap fun y => (y.opening.tree.eval pk.seed).calls).length ≤ 256*rs.length := by
    induction rs with
    | nil => simp
    | cons a rs ih =>
      have ha := valid a List.mem_cons_self
      have tail := ih (fun y hy => valid y (List.mem_cons_of_mem _ hy))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]; omega
  change (book pk t).length ≤ _
  apply Nat.le_trans (sum_le (records pk t) ?_)
  · exact Nat.mul_le_mul_left _ (by omega)
  · intro y hy
    obtain ⟨u,_,eq⟩ := List.mem_filterMap.mp hy
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp eq
    have hop : opening pk u = some o := (Option.filter_eq_some_iff.mp ho).1
    have count := opening_gates hop
    change (o.tree.eval pk.seed).calls.length ≤ 256
    split at count <;> omega

end Shrincs.Security
