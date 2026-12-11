import Proofs.HonestOrigins

namespace Shrincs.Security.ROM
open Shared Replay

variable [HashSemantics]

private theorem children {xs : List Node} {op : Op} {P : Node → Prop} (ok : ∀ y ∈ xs, P y)
    (valid : ∀ k w vs, op.call xs = .chains k w vs → ValidChains k w vs) :
    ∀ y ∈ (op.call xs).inputs, P y := by
  cases op with
  | hash a rev => cases rev <;> simpa [Op.call,Call.inputs] using ok
  | wots k =>
    cases xs with
    | cons x xs => exact ok
    | nil =>
      have v := valid k zeroNode [] rfl
      obtain ⟨size,word⟩ := v
      cases k with
      | sf p =>
        obtain ⟨ds,hd⟩ := Option.isSome_iff_exists.mp word
        simp [WotsKey.digits,hd,(WotsC.digit_facts hd).1] at size
      | sl p i => simp [WotsKey.digits] at size

private def Valid (c : Call) := ∀ k w vs, c = .chains k w vs → ValidChains k w vs

mutual
  private theorem tree_origins (P : Node → Prop) (seed) : ∀ t : Tree Node,
      (∀ y ∈ t.leaves, P y) → (∀ c ∈ (t.eval seed).calls, P (c.output seed) ∧ Valid c) →
      P (t.eval seed).value ∧ ∀ c ∈ (t.eval seed).calls, ∀ y ∈ c.inputs, P y
    | .input x,leaf,_ => ⟨leaf x List.mem_cons_self,by simp [Tree.eval]⟩
    | .gate op xs,leaf,gates => by
      have head := gates _ List.mem_cons_self
      obtain ⟨vs,rest⟩ := forest_origins P seed xs leaf (fun c hc => gates c (List.mem_cons_of_mem _ hc))
      refine ⟨head.1,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | mem
      · exact children vs head.2
      · exact rest c mem
  private theorem forest_origins (P : Node → Prop) (seed) : ∀ xs : Forest Node,
      (∀ y ∈ xs.leaves, P y) → (∀ c ∈ (xs.eval seed).2, P (c.output seed) ∧ Valid c) →
      (∀ y ∈ (xs.eval seed).1, P y) ∧ ∀ c ∈ (xs.eval seed).2, ∀ y ∈ c.inputs, P y
    | .nil,_,_ => ⟨by simp [Forest.eval],by simp [Forest.eval]⟩
    | .cons t ts,leaf,gates => by
      have ⟨v,a⟩ := tree_origins P seed t (fun y hy => leaf y (List.mem_append_left _ hy))
        (fun c hc => gates c (List.mem_append_left _ hc))
      have ⟨vs,b⟩ := forest_origins P seed ts (fun y hy => leaf y (List.mem_append_right _ hy))
        (fun c hc => gates c (List.mem_append_right _ hc))
      exact ⟨List.forall_mem_cons.mpr ⟨v,vs⟩,fun c hc => (List.mem_append.mp hc).elim (a c) (b c)⟩
end

private theorem disclosure_leaf {pk x o} (op : opening pk x = some o) {y} (hy : y ∈ o.tree.leaves) :
    y ∈ fields x.signature ∨ ∃ a ∈ descriptorInputs pk x o, Binding.Hash16 a = y := by
  cases dec : decodeSignature x.signature with
  | none => simp [opening,dec] at op
  | some sig =>
    cases sig with
    | stateful s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at op
      obtain ⟨f,hf,_,_,_,_,eq⟩ := op
      cases eq
      have fr : boundMessage x.context pk.slRoot x.message = .ok f := by
        cases h : boundMessage x.context pk.slRoot x.message <;> simp_all [Except.toOption]
      simp only [sf_leaves,chain_leaves,Tree.leaves,List.append_assoc,List.singleton_append,List.mem_cons] at hy
      change y ∈ _ :: (s.chains ++ s.path) at hy
      rcases List.mem_cons.mp hy with rfl | mem
      · right
        refine ⟨grindInput pk.seed s.position (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f) s.counter,?_,rfl⟩
        simp only [descriptorInputs,fr,Binding.digestInputs,messageHash,shrincs_audit]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · left; simpa [fields,dec] using mem
    | stateless s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at op
      obtain ⟨_,_,eq⟩ := op
      cases eq
      left; simpa only [fields,dec,sl_leaves] using hy

/-- Only keygen, an actual signing computation for an issued response, or a
    public computation on an issued response may witness a source. -/
def HonestInput (gen : Query StatefulSecretKey) (t : Transcript) (a : Bytes) :=
  let k := gen.read evalHash
  a ∈ inputs evalHash gen ∨
    (∃ x ∈ t.issued, ∃ q rand,
      let p := Oracle.sign (query .signing) x.message x.context k q rand
      p.read evalHash = .ok x.signature ∧ a ∈ inputs evalHash p) ∨
    a ∈ inputs evalHash (inspectAll k.publicKey t.issued)

private theorem issued_inputs {k b fuel t a u x ok}
    (runEq : (interact k b fuel t a).read evalHash = some (u,x,ok)) {v} (mem : v ∈ u.issued) :
    v ∈ t.issued ∨ ∃ q rand,
      let p := Oracle.sign (query .signing) v.message v.context k q rand
      p.read evalHash = .ok v.signature ∧ inputs evalHash p ⊆ inputs evalHash (interact k b fuel t a) := by
  induction fuel generalizing t a with
  | zero => cases runEq
  | succ n ih =>
    cases a with
    | finish z =>
      simp only [interact,shrincs_audit,Option.some.injEq,Prod.mk.injEq] at runEq
      exact Or.inl (runEq.1 ▸ mem)
    | hash bs next =>
      simp only [interact] at runEq ⊢
      split at runEq
      · cases runEq
      · rename_i lim
        simp only [lim,ite_false,inputs_bind,shrincs_audit] at runEq ⊢
        rcases ih runEq with prev | ⟨q,rand,sig,cap⟩
        · exact Or.inl prev
        · exact Or.inr ⟨q,rand,sig,List.Subset.trans cap (List.subset_append_right ..)⟩
    | sign req next =>
      simp only [interact] at runEq ⊢
      generalize er : (if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)) = res at runEq ⊢
      split at runEq
      · cases runEq
      · rename_i lim
        simp only [lim,Bool.false_eq_true,ite_false,inputs_bind,shrincs_audit] at runEq ⊢
        rcases ih runEq with prev | ⟨q,rand,sig,cap⟩
        · split at prev
          · exact Or.inl prev
          · rename_i sig hs
            rcases List.mem_cons.mp prev with rfl | old
            · exact Or.inr ⟨_,_,hs,List.subset_append_left ..⟩
            · exact Or.inl old
        · exact Or.inr ⟨q,rand,sig,List.Subset.trans cap (List.subset_append_right ..)⟩

def keyProgram (l : Layout) (e : Fin (2^384)) :=
  let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
  Oracle.generateKey (query .keygen) (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l

theorem keyProgram_read (l e) : (keyProgram l e).read evalHash = keyFromTape l e := by
  simp only [keyProgram,keyFromTape,read_generateKey,Oracle.generateKey_sha256]

attribute [local irreducible] Oracle.generateKey Oracle.sign Query.audit Query.read keyFromTape

private theorem transcript_origins (gen : Query StatefulSecretKey) (act : Query α) (t : Transcript) (x : Triple)
    (roots : ∀ y ∈ [(gen.read evalHash).publicKey.sfRoot,(gen.read evalHash).publicKey.slRoot],
        ∃ e ∈ (gen.audit evalHash).2, truncate16 e.output = y)
    (issued : ∀ v ∈ t.issued, ∃ q rand,
        let p := Oracle.sign (query .signing) v.message v.context (gen.read evalHash) q rand
        p.read evalHash = .ok v.signature ∧ inputs evalHash p ⊆ inputs evalHash act) :
    let k := gen.read evalHash
    ∀ y ∈ exposedTargets k.publicKey t, ∃ a ∈ inputs evalHash gen ++
      (inputs evalHash act ++ inputs evalHash (inspectAll k.publicKey (x::t.issued))),
      HonestInput gen t a ∧ Binding.Hash16 a = y := by
  let k := gen.read evalHash
  let bs := inputs evalHash gen ++ (inputs evalHash act ++ inputs evalHash (inspectAll k.publicKey (x::t.issued)))
  let P := fun y => ∃ a ∈ bs, HonestInput gen t a ∧ Binding.Hash16 a = y
  dsimp only
  intro y hy
  rcases exposed_iff.mpr hy with root | ⟨c,hc,mem⟩
  · have g : y ∈ [(gen.read evalHash).publicKey.sfRoot,(gen.read evalHash).publicKey.slRoot] := by
      exact root
    obtain ⟨z,hz,eq⟩ := roots y g
    exact ⟨z.input,List.mem_append_left _ (List.mem_map_of_mem hz),Or.inl (List.mem_map_of_mem hz),by rwa [Binding.Hash16,← audit_consistent evalHash gen z hz]⟩
  · obtain ⟨rec,hr,contains⟩ := List.mem_flatMap.mp hc
    obtain ⟨v,hv,checkedV⟩ := List.mem_filterMap.mp hr
    obtain ⟨o,check,rfl⟩ := Option.map_eq_some_iff.mp checkedV
    have op := (Option.filter_eq_some_iff.mp check).1
    have pub {a} (ha : a ∈ inputs evalHash (inspect k.publicKey v)) : a ∈ bs ∧ HonestInput gen t a := by
      exact ⟨List.mem_append_right _ (List.mem_append_right _ (inspect_mem k.publicKey (List.mem_cons_of_mem _ hv) ha)),
        Or.inr (Or.inr (inspect_mem k.publicKey hv ha))⟩
    have leaf (z) (hz : z ∈ o.tree.leaves) : P z := by
      rcases disclosure_leaf op hz with field | ⟨a,ha,eq⟩
      · obtain ⟨q,rand,signed,cap⟩ := issued v hv
        let p := Oracle.sign (query .signing) v.message v.context k q rand
        obtain ⟨row,hm,eq⟩ := signing_origins _ _ _ _ _ _ _ signed _ field
        have input : row.input ∈ inputs evalHash p := List.mem_map_of_mem hm
        exact ⟨row.input,List.mem_append_right _ (List.mem_append_left _ (cap input)),
          Or.inr (Or.inl ⟨v,hv,q,rand,signed,input⟩),by rwa [Binding.Hash16,← audit_consistent evalHash p row hm]⟩
      · obtain ⟨mem,orig⟩ := pub ((inspect_capture op).1 ha)
        exact ⟨a,mem,orig,eq⟩
    have gates (call) (hm : call ∈ (o.tree.eval k.publicKey.seed).calls) : P (call.output k.publicKey.seed) ∧ Valid call := by
      obtain ⟨store,origin⟩ := pub ((inspect_capture op).2 _ hm List.mem_cons_self)
      refine ⟨⟨_,store,origin,rfl⟩,?_⟩
      intro key w vs eq; subst call
      exact (opening_sources op _ hm).1
    exact (tree_origins P k.publicKey.seed o.tree leaf gates).2 c contains y mem

private theorem origins_after_key (gen : Query StatefulSecretKey) (b : Budget) (fuel : Nat)
    (choose : Bytes → Program) (pk : StatefulPublicKey) (t : Transcript) (x : Triple)
    (roots : ∀ y ∈ [(gen.read evalHash).publicKey.sfRoot,(gen.read evalHash).publicKey.slRoot],
        ∃ entry ∈ (gen.audit evalHash).2, truncate16 entry.output = y) :
    let body := fun (k : StatefulSecretKey) => interact k b fuel {} (choose k.publicKey.bytes) >>= finish k.publicKey
    (gen >>= body).read evalHash = (pk,some (t,x,true)) →
    ∀ y ∈ exposedTargets pk t, ∃ a ∈ inputs evalHash (gen >>= body),
      HonestInput gen t a ∧ Binding.Hash16 a = y := by
  intro body run
  let k := gen.read evalHash
  let act := interact k b fuel {} (choose k.publicKey.bytes)
  simp only [body,shrincs_audit,finish_read,Prod.mk.injEq] at run
  change k.publicKey = pk ∧ act.read evalHash = some (t,x,true) at run
  obtain ⟨rfl,ha⟩ := run
  have archive : inputs evalHash (gen >>= body) = inputs evalHash gen ++
      (inputs evalHash act ++ inputs evalHash (inspectAll k.publicKey (x::t.issued))) := by
    rw [inputs_bind]
    change _ ++ inputs evalHash (act >>= finish k.publicKey) = _
    rw [inputs_bind,ha]
    unfold finish
    change _ ++ (_ ++ inputs evalHash ((fun _ : Unit => (k.publicKey,some (t,x,true))) <$> inspectAll k.publicKey (x::t.issued))) = _
    rw [inputs_map]
  rw [archive]
  apply transcript_origins gen act t x roots
  intro v hv
  exact (issued_inputs (k := k) (b := b) (t := {}) ha hv).resolve_left (by simp)

/-- The source set does not consult the candidate. Its elements are actual
    invocations of the producing algorithm under the same byte oracle. -/
theorem target_origin {l b} {A : Adversary n} {e r pk t x}
    (finished : (game l b A e r).read evalHash = (pk,some (t,x,true))) :
    ∀ y ∈ exposedTargets pk t, ∃ a ∈ inputs evalHash (game l b A e r),
      HonestInput (keyProgram l e) t a ∧ Binding.Hash16 a = y := by
  let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
  exact origins_after_key (keyProgram l e) b (b.stateful+b.stateless+b.hash+1) (A r) pk t x
    (key_origins .keygen (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l) finished

end Shrincs.Security.ROM
