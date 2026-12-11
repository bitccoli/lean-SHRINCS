import Proofs.ChainQueries
import Proofs.DigestSpace
import Proofs.ForgeryBound

namespace Shrincs.Security

variable [HashSemantics]

/-- Serialized SHA inputs from a public verifier gate, including every
    intermediate WOTS step that the compressed gate representation omits. -/
def Call.rawInputs (seed : Node) (c : Call) : List Bytes :=
  (c.block seed).bytes seed :: match c with
  | .raw _ => []
  | .chains k w vs => chainInputs seed k 0 (k.digits w) vs

def publicInputs (pk : StatefulPublicKey) (t : Transcript) (x : Triple) (o : Opening) :=
  descriptorInputs pk x o ++ ((records pk t).flatMap fun r => descriptorInputs pk r.triple r.opening) ++
    (((o.tree.eval pk.seed).calls ++ book pk t).flatMap (Call.rawInputs pk.seed))

def SelectorCollision (bs : List Bytes) :=
  ∃ a ∈ bs, ∃ b ∈ bs, a ≠ b ∧ ForestCoverage.firstAddress (evalHash a) = ForestCoverage.firstAddress (evalHash b)

/-- Candidate gate has a previously unlogged compressed input, or the candidate
    supplies the step immediately preceding a logged WOTS disclosure. -/
def Eligible (pk : StatefulPublicKey) (t : Transcript) (o : Opening) (input : Bytes) (target : Node) :=
  (∃ c ∈ (o.tree.eval pk.seed).calls, (c.block pk.seed).bytes pk.seed = input ∧
    ∀ r ∈ book pk t, input ≠ (r.block pk.seed).bytes pk.seed) ∨
  ∃ k w vs z ws, Call.chains k w vs ∈ book pk t ∧ Call.chains k z ws ∈ (o.tree.eval pk.seed).calls ∧
    (w,vs) ≠ (z,ws) ∧ input ∈ chainInputs pk.seed k 0 (k.digits z) ws ∧ Before pk.seed k 0 (k.digits w) vs input target

def OpeningPreimage (pk : StatefulPublicKey) (t : Transcript) (o : Opening) (inputs : List Bytes) :=
  ∃ input ∈ inputs, Binding.Hash16 input ∈ exposedTargets pk t ∧
    Eligible pk t o input (Binding.Hash16 input)

/-- All three alternatives are raw SHA input games. They inspect queries and
    public disclosures without testing the candidate's final root equality. -/
theorem primitive_reduction_by {F : Prop} {b pk t x} (h : wins b pk t x = true) {inputs : List Bytes}
    (capture : ∀ o, opening pk x = some o → publicInputs pk t x o ⊆ inputs)
    (forest : ∀ o, opening pk x = some o → witness pk t x o .forestCoverage → PrefixCollision inputs ∨ F) :
    PrefixCollision inputs ∨ F ∨
      ∃ o, opening pk x = some o ∧ OpeningPreimage pk t o inputs := by
  obtain ⟨o,op,risk,bad⟩ := extract_witness h
  have incl := capture o op
  have can {a} (ha : a ∈ descriptorInputs pk x o) : a ∈ inputs :=
    incl (List.mem_append_left _ (List.mem_append_left _ ha))
  have log {r a} (hr : r ∈ records pk t) (ha : a ∈ descriptorInputs pk r.triple r.opening) : a ∈ inputs :=
    incl (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,hr,ha⟩)))
  have gate {c} (hc : c ∈ (o.tree.eval pk.seed).calls ++ book pk t) : c.rawInputs pk.seed ⊆ inputs :=
    fun ⦃v⦄ hv => incl (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,hv⟩))
  cases risk with
  | target =>
    obtain ⟨c,hc,hit,hnew⟩ := bad
    exact Or.inr (Or.inr ⟨o,op,_,gate (List.mem_append_left _ hc) List.mem_cons_self,
      exposed_iff.mp hit,Or.inl ⟨c,hc,rfl,hnew⟩⟩)
  | collision =>
    obtain ⟨c,hc,r,hr,col⟩ := bad
    exact Or.inl ⟨_,gate (List.mem_append_left _ hc) List.mem_cons_self,_,
      gate (List.mem_append_right _ hr) List.mem_cons_self,col⟩
  | chains =>
    obtain ⟨k,z,ws,w,vs,hz,hw,ne,eq⟩ := bad
    obtain ⟨_,_,_,src⟩ := book_source hw
    rcases observed_endpoints src.1 (opening_sources op _ hz).1
      (List.Subset.trans (List.subset_cons_self _ _) (gate (List.mem_append_right _ hw)))
      (List.Subset.trans (List.subset_cons_self _ _) (gate (List.mem_append_left _ hz)))
      (Ne.symm ne) eq.symm with col | ⟨input,hi,pre⟩
    · exact Or.inl col
    · have cert := pre
      obtain ⟨i,j,v,_,value,_⟩ := pre
      have hit : Binding.Hash16 input ∈ (Call.chains k w vs).inputs :=
        List.mem_cons_of_mem _ (List.mem_of_getElem? value)
      exact Or.inr (Or.inr ⟨_,op,input,gate (List.mem_append_left _ hz) (List.mem_cons_of_mem _ hi),exposed_iff.mp (Or.inr ⟨_,hw,hit⟩),
        Or.inr ⟨k,w,vs,z,ws,hw,hz,Ne.symm ne,hi,cert⟩⟩)
  | statefulDigest =>
    obtain ⟨rec,hr,a,ha,b,hb,col⟩ := stateful_digest_collision op bad
    exact Or.inl ⟨a,can ha,b,log hr hb,col⟩
  | forestCoverage =>
    rcases forest o op bad with col | covered
    · exact Or.inl col
    · exact Or.inr (Or.inl covered)

theorem primitive_reduction {b pk t x} (h : wins b pk t x = true) {inputs : List Bytes}
    (capture : ∀ o, opening pk x = some o → publicInputs pk t x o ⊆ inputs) :
    PrefixCollision inputs ∨ SelectorCollision inputs ∨
      ∃ o, opening pk x = some o ∧ OpeningPreimage pk t o inputs := by
  apply primitive_reduction_by h capture
  intro o op bad
  obtain ⟨rec,hr,a,ha,b,hb,ne,same⟩ := ForestCoverage.coverage_collision op bad
  have ca := capture o op (List.mem_append_left _ (List.mem_append_left _ ha))
  have cb := capture o op (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨rec,hr,hb⟩)))
  exact same.elim (fun eq => Or.inl ⟨a,ca,b,cb,ne,eq⟩) (fun eq => Or.inr ⟨a,ca,b,cb,ne,eq⟩)

private theorem walk_inputs_length (seed k c j v n) :
    (walkInputs seed k c j v n).length = n := by
  induction n generalizing j v <;> simp [walkInputs, *]

private theorem chain_inputs_length (seed k c ds vs) :
    (chainInputs seed k c ds vs).length ≤ 15*vs.length := by
  induction ds generalizing vs c with
  | nil => simp [chainInputs]
  | cons d ds ih =>
    cases vs with
    | nil => simp [chainInputs]
    | cons v vs =>
      simp [chainInputs,walk_inputs_length, WotsC.remaining,Nat.mul_succ]
      have := ih (c+1) vs
      omega

theorem raw_width {ch pos c} (h : Source ch pos c) (seed) : (c.rawInputs seed).length ≤ 526 := by
  cases c with
  | raw => simp [Call.rawInputs]
  | chains k w vs =>
    have bound := chain_inputs_length seed k 0 (k.digits w) vs
    have len := h.1.1
    cases k with
    | sf p =>
      obtain ⟨ds,hd⟩ := Option.isSome_iff_exists.mp h.1.2
      simp [WotsKey.digits,hd,(WotsC.digit_facts hd).1] at len
      simp [Call.rawInputs]; omega
    | sl p i =>
      simp [WotsKey.digits] at len
      simp [Call.rawInputs]; omega

omit [HashSemantics] in
private theorem flat_bound {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ n) : (xs.flatMap f).length ≤ n*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x List.mem_cons_self
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]; omega

private theorem descriptor_width (pk x o) : (descriptorInputs pk x o).length ≤ 3 := by
  unfold descriptorInputs
  split <;> split <;> simp [Binding.digestInputs]

/-- Safe extra raw-call budget for independently replaying all public proofs. -/
theorem replay_budget {l b A e r t x o} (runEq : @play _ coins l b A e r = some (t,x))
    (charged : within b (keyFromTape l e).publicKey t x = true)
    (op : opening (keyFromTape l e).publicKey x = some o) :
    (publicInputs (keyFromTape l e).publicKey t x o).length ≤ 134659*(1+b.stateful+b.stateless) := by
  let pk := (keyFromTape l e).publicKey
  have nr := records_budget runEq charged
  have ds := descriptor_width pk x o
  have dr := flat_bound (records pk t) (fun r => descriptorInputs pk r.triple r.opening) 3
    (fun _ _ => descriptor_width ..)
  have log := book_budget runEq charged
  have sz := opening_gates op
  change (o.tree.eval pk.seed).calls.length ≤ _ at sz
  have candidate : (o.tree.eval pk.seed).calls.length ≤ 256 := by split at sz <;> omega
  have gates := flat_bound ((o.tree.eval pk.seed).calls ++ book pk t) (Call.rawInputs pk.seed) 526 (by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact raw_width (opening_sources op _ hc) _
    · obtain ⟨_,_,_,source⟩ := book_source hc; exact raw_width source _)
  change (publicInputs pk t x o).length ≤ _
  change (records pk t).length ≤ _ at nr
  change (book pk t).length ≤ _ at log
  simp only [publicInputs,List.length_append] at gates ⊢
  omega

end Shrincs.Security
