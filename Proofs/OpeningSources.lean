import Proofs.EndpointSecurity
import Proofs.GameBudget
import Proofs.DigestReuse

namespace Shrincs.Security

variable [HashSemantics]
open Stateless
/-- Provenance of the only SF WOTS word and of every singleton raw leaf in
    a decoded verifier opening. Raw internal nodes consume two or ten words. -/
def Source (ch : Node ⊕ List RawAddress) (pos : Option Position) : Call → Prop
  | .chains k w vs => ValidChains k w vs ∧ match k with
    | .sf p => pos = some p ∧ ch = .inl w
    | .sl .. => True
  | .raw b => b.payload.length ≤ 10 ∧ (b.payload.length = 1 →
      ∃ addresses, ch = .inr addresses ∧ b.address ∈ addresses)

private abbrev All (seed : Node) (P : Call → Prop) (t : Tree Node) := ∀ c ∈ (t.eval seed).calls, P c

private theorem gate {seed P op xs} (head : P (op.call (xs.map fun t => (t.eval seed).value)))
    (tails : ∀ t ∈ xs, All seed P t) : All seed P (packed op xs) := by
  intro c hc
  simp only [packed,Tree.eval,ofList_eval,ofList_calls,List.mem_cons,List.mem_flatMap] at hc
  rcases hc with rfl | ⟨t,ht,hc⟩
  · exact head
  · exact tails _ ht _ hc

private theorem branch {seed ch pos m} (h : All seed (Source ch pos) m) (a rev v) :
    All seed (Source ch pos) (packed (.hash a rev) [m,.input v]) := by
  apply gate
  · cases rev <;> simp [Op.call,Source]
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h
    · simp only [List.mem_singleton] at ht; subst t; simp [All,Tree.eval]

private theorem path {seed ch pos m} (h : All seed (Source ch pos) m) (a j i vs) :
    All seed (Source ch pos) (addPath a j i m vs) := by
  induction vs generalizing j i m with
  | nil => exact h
  | cons _ _ ih => exact ih (branch h _ _ _) _ _

private theorem sfpath {seed ch pos m} (h : All seed (Source ch pos) m) (p vs) :
    All seed (Source ch pos) (sfPath p m vs) := by
  induction vs generalizing p m with
  | nil => exact h
  | cons _ _ ih => exact ih (branch h _ _ _) _

private theorem chain {seed ch pos m k vs} (base : All seed (Source ch pos) m)
    (head : Source ch pos (.chains k (m.eval seed).value vs)) :
    All seed (Source ch pos) (chainTree k m vs) := by
  apply gate
  · simpa [Op.call,List.map_map,Function.comp_def,Tree.eval] using head
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact base
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht; simp [All,Tree.eval]

private theorem forest (seed s is vs as) (indices : ∀ i ∈ is, forsAddress s 0 i ∈ as)
    (len : vs.length = is.length*14) :
    (forestTrees s is vs).length = is.length ∧
      ∀ t ∈ forestTrees s is vs, All seed (Source (.inr as) none) t := by
  induction is generalizing vs with
  | nil => simp [forestTrees]
  | cons i is ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      have tail := ih (vs.drop 13) (fun j hj => indices j (by simp [hj])) (by simp at len ⊢; omega)
      constructor
      · simpa [forestTrees,Params.forsHeight] using tail.1
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · apply path
          apply gate
          · simp [Op.call,Source,indices i (by simp)]
          · intro t ht; simp only [List.mem_singleton] at ht; subst t; simp [All,Tree.eval]
        · exact tail.2 _ ht

private theorem layers {seed ch pos m} (base : All seed (Source ch pos) m) (vs ss)
    (len : vs.length = ss.length*44) : All seed (Source ch pos) (hypertree m vs ss) := by
  induction ss generalizing m vs with
  | nil => exact base
  | cons s ss ih =>
    apply ih
    · apply path
      apply chain base
      simp [Source,ValidChains,WotsKey.digits]
      simp at len; omega
    · simp at len ⊢; omega

def Header.sfPosition : Header → Option Position
  | .sf p .. => some p
  | .sl .. => none

theorem opening_sources {pk x o} (opened : opening pk x = some o) :
    All pk.seed (Source o.challenge o.header.sfPosition) o.tree := by
  cases dec : decodeSignature x.signature with
  | none => simp [opening,dec] at opened
  | some sig =>
    obtain ⟨wf,_⟩ := encode_decode dec
    cases sig with
    | stateful s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at opened
      obtain ⟨f,_,ds,hd,_,_,eq⟩ := opened
      cases eq
      apply sfpath
      apply chain (by simp [All,Tree.eval])
      simp [Source,ValidChains,WotsKey.digits,Tree.eval,Header.sfPosition,hd,wf.2.2.1,(WotsC.digit_facts hd).1,Params.chainCount]
    | stateless s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at opened
      obtain ⟨f,_,eq⟩ := opened
      cases eq
      let sel := select pk s.r f
      have len : sel.indices.length = 10 := by simp [sel,select,selectDigest]
      have trees := forest pk.seed sel.bottom sel.indices s.fors.val (sel.indices.map (forsAddress sel.bottom 0))
        (fun i hi => List.mem_map_of_mem hi) (by simp [len,s.fors.property])
      apply layers
      · apply gate _ trees.2
        simp [Op.call,Source,trees.1,len]
      · simp [Selection.sites,Params.layers,s.ht.property]

theorem book_source {pk t c} (hc : c ∈ book pk t) :
    ∃ r ∈ records pk t, opening pk r.triple = some r.opening ∧
      Source r.opening.challenge r.opening.header.sfPosition c := by
  obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp hc
  obtain ⟨u,_,eq⟩ := List.mem_filterMap.mp hr
  obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp eq
  have op := (Option.filter_eq_some_iff.mp ho).1
  exact ⟨_,hr,op,opening_sources op _ mem⟩

theorem chain_witness {pk t x o} (op : opening pk x = some o) (w : witness pk t x o .chains) :
    ∃ k z ws, Call.chains k z ws ∈ book pk t ∧
      (Binding.StepCollision (k.step pk.seed) ∨ Binding.StepPreimage (k.step pk.seed) 0 (k.digits z) ws) := by
  obtain ⟨k,u,vs,z,ws,hv,hw,diff,eq⟩ := w
  obtain ⟨_,_,_,source⟩ := book_source hw
  exact ⟨k,z,ws,hw,endpoint_alternative pk.seed k z ws u vs source.1 (opening_sources op _ hv).1
    (Ne.symm diff) eq.symm⟩

def exposedTargets (pk : StatefulPublicKey) (t : Transcript) :=
  [pk.sfRoot,pk.slRoot] ++ (book pk t).flatMap Call.inputs

theorem exposed_iff {pk t x} : Exposed [pk.sfRoot,pk.slRoot] (book pk t) x ↔ x ∈ exposedTargets pk t := by
  simp only [Exposed,exposedTargets,List.mem_append,List.mem_flatMap]

theorem target_budget {l b A e r t x} (runEq : @play _ coins l b A e r = some (t,x))
    (charged : within b (keyFromTape l e).publicKey t x = true) :
    (exposedTargets (keyFromTape l e).publicKey t).length ≤ 2+9216*(b.stateful+b.stateless) := by
  have sz := book_budget runEq charged
  have flat (cs : List Call) (h : ∀ c ∈ cs, c.inputs.length ≤ 36) :
      (cs.flatMap Call.inputs).length ≤ 36*cs.length := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have := h c List.mem_cons_self
      have := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]; omega
  have bound := flat (book (keyFromTape l e).publicKey t) (by
    intro c hc; obtain ⟨_,_,_,src⟩ := book_source hc
    cases c with
    | raw a => exact Nat.le_trans src.1 (by decide)
    | chains k w vs =>
      have len := src.1.1
      cases k with
      | sf p =>
        obtain ⟨ds,hd⟩ := Option.isSome_iff_exists.mp src.1.2
        simp [WotsKey.digits,hd,(WotsC.digit_facts hd).1] at len
        simp [Call.inputs,len]
      | sl p i => simp [WotsKey.digits] at len; simp [Call.inputs,len])
  simp only [exposedTargets,List.length_append,List.length_cons,List.length_nil]
  omega

namespace ForestCoverage
def inner (pk : StatefulPublicKey) (r : Node) (f : Bytes) := r.val ++ pk.seed.val ++ pk.slRoot.val ++ f
def outer (pk : StatefulPublicKey) (r : Node) (f : Bytes) :=
  r.val ++ pk.seed.val ++ (evalHash (inner pk r f)).val ++ [0,0,0,0]

end ForestCoverage

def descriptorInputs (pk : StatefulPublicKey) (x : Triple) (o : Opening) : List Bytes :=
  match o.header with
  | .sf p r c => match boundMessage x.context pk.slRoot x.message with
    | .ok f => Binding.digestInputs pk p r c f
    | .error _ => []
  | .sl r => match boundMessage x.context pk.sfRoot x.message with
    | .ok f => [ForestCoverage.inner pk r f,ForestCoverage.outer pk r f]
    | .error _ => []

private theorem sf_descriptor {pk x o p w} (op : opening pk x = some o)
    (pos : o.header.sfPosition = some p) (ch : o.challenge = .inl w) :
    ∃ r c f, o.header = .sf p r c ∧ boundMessage x.context pk.slRoot x.message = .ok f ∧
      grindHash evalHash pk.seed p (messageHash evalHash r pk.seed pk.sfRoot p f) c = w := by
  cases dec : decodeSignature x.signature with
  | none => simp [opening,dec] at op
  | some sig =>
    cases sig with
    | stateful s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at op
      obtain ⟨f,hf,_,_,_,_,eq⟩ := op
      cases eq; cases pos; cases ch
      exact ⟨_,_,f,rfl,by cases hfr : boundMessage x.context pk.slRoot x.message <;> simp_all [Except.toOption],rfl⟩
    | stateless s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at op
      obtain ⟨_,_,eq⟩ := op
      cases eq; cases pos

theorem stateful_digest_collision {pk t x o} (op : opening pk x = some o)
    (witnessed : witness pk t x o .statefulDigest) :
    ∃ rec ∈ records pk t, ∃ a ∈ descriptorInputs pk x o,
      ∃ b ∈ descriptorInputs pk rec.triple rec.opening, Binding.Collision a b := by
  obtain ⟨distinct,word⟩ := witnessed
  split at word <;> try contradiction
  rename_i p rr cc w head challenge
  obtain ⟨vs,hv⟩ := word
  obtain ⟨rec,hr,ro,_,pos,ch⟩ := book_source hv
  obtain ⟨r,c,f,hd,hf,eq⟩ := sf_descriptor (p := p) op (by simp [head,Header.sfPosition]) challenge
  obtain ⟨r',c',g,hd',hg,eq'⟩ := sf_descriptor ro pos ch
  have diff : (x.context,x.message,r,c) ≠ (rec.triple.context,rec.triple.message,r',c') := by
    intro e
    simp only [Prod.mk.injEq] at e
    obtain ⟨ctx,msg,rr,cc⟩ := e
    exact distinct _ hr ⟨ctx,msg,by simp [hd,hd',rr,cc]⟩
  obtain ⟨a,ha,b,hb,bad⟩ := Binding.digest_reuse _ _ _ _ _ _ hf hg diff (eq.trans eq'.symm)
  exact ⟨rec,hr,a,by simpa [descriptorInputs,hd,hf] using ha,b,by simpa [descriptorInputs,hd',hg] using hb,bad⟩

theorem forest_witness {pk t x o} (w : witness pk t x o .forestCoverage)
    {r as} (hd : o.header = .sl r) (ch : o.challenge = .inr as) :
    ∀ a ∈ as, ∃ rec ∈ records pk t, ¬ sameDescriptor x o rec ∧
      ∃ coords, rec.opening.challenge = .inr coords ∧ a ∈ coords := by
  obtain ⟨fresh,all⟩ := w
  simp only [hd,ch] at all
  intro a ha
  obtain ⟨v,hv⟩ := all a ha
  obtain ⟨rec,hr,_,src⟩ := book_source hv
  exact ⟨rec,hr,fresh _ hr,src.2 rfl⟩

end Shrincs.Security
