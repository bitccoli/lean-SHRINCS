import Proofs.PublicReplay
import Proofs.TwoDonor
import Proofs.SampledOracle

namespace Shrincs.Security.ROM
open Shared Replay
set_option maxRecDepth 4096
attribute [local irreducible] Shrincs.verify Oracle.generateKey DigestSpace.domain

/-- Any total extension of the answers in a completed run reproduces the
    transcript, in order, including cache hits. -/
theorem audit_of_sample {p : Query α} {t x tr last} (h : p.sample t = some (x,tr,last))
    (H : Bytes → Digest) (agrees : ∀ e ∈ tr, H e.input = e.output) : p.audit H = (x,tr) := by
  induction p generalizing t x tr last with
  | done => cases h; rfl
  | ask role bs next ih =>
    simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨d,u⟩,ans,⟨v,es,finalTable⟩,run,eq⟩ := h
    cases eq
    have head := agrees _ List.mem_cons_self
    change H bs = d at head
    simp only [Query.audit,head,ih _ run (fun e he => agrees e (List.mem_cons_of_mem _ he))]

@[instance_reducible] def world (t : Table) : HashSemantics :=
  ⟨fun bs => (t.answers.lookup bs).getD ⟨List.replicate 32 0,by simp⟩⟩

theorem sampled_audit {p : Query α} {t x tr last} (h : p.sample t = some (x,tr,last)) :
    p.audit (world last).digest = (x,tr) :=
  audit_of_sample h (world last).digest fun e he => by
    change (last.answers.lookup e.input).getD _ = e.output
    rw [(sample_lookup h).1 e he]; rfl

abbrev Output := StatefulPublicKey × Option (Transcript × Triple × Bool)

def finish (pk : StatefulPublicKey) (out : Option (Transcript × Triple × Bool)) : Query Output := do
  if let some (t,x,true) := out then
    inspectAll pk (x::t.issued)
  return (pk,out)

/-- Key generation, interaction, candidate verification and public extraction
    all query the same lazy table. -/
def game (l : Layout) (b : Budget) (A : Adversary n) (e : Fin (2^384)) (r : Fin n) : Query Output := do
  let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
  let k ← Oracle.generateKey (query .keygen) (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
  let out ← interact k b (b.stateful+b.stateless+b.hash+1) {} (A r k.publicKey.bytes)
  finish k.publicKey out

variable [HashSemantics]

theorem finish_read (pk out) : (finish pk out).read evalHash = (pk,out) := by
  rcases out with _ | ⟨t,x,ok⟩
  · rfl
  · cases ok <;> simp [finish,shrincs_audit]

theorem result (l b) (A : Adversary n) (e r) :
    (game l b A e r).read evalHash =
      ((keyFromTape l e).publicKey,((experiment l b A e r).audit evalHash).1) := by
  simp only [game,experiment,audit_read,shrincs_audit,finish_read,read_generateKey,Oracle.generateKey_sha256]
  rfl

theorem capture {l b} {A : Adversary n} {e r pk t x} (out : (game l b A e r).read evalHash = (pk,some (t,x,true))) :
    ∀ o, opening pk x = some o → publicInputs pk t x o ⊆ inputs evalHash (game l b A e r) := by
  simp only [game,shrincs_audit,finish_read,Prod.mk.injEq] at out
  obtain ⟨rfl,h⟩ := out
  simp only [game,inputs_bind,h,finish]
  intro o op a ha
  exact List.mem_append_right _ (List.mem_append_right _ (by
    exact List.mem_append_left _ (public_capture op ha)))

private theorem conflict_of {p : Query α} {project : Digest → β}
    (h : ∃ a ∈ inputs evalHash p, ∃ b ∈ inputs evalHash p, a ≠ b ∧ project (evalHash a) = project (evalHash b)) :
    TraceConflict project (p.audit evalHash).2 := by
  obtain ⟨_,ha,_,hb,ne,eq⟩ := h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  exact ⟨u,hu,v,hv,ne,by rwa [audit_consistent _ _ _ hu,audit_consistent _ _ _ hv]⟩

def forestPair (b : Budget) (tr : Trace) : Prop :=
  if b.stateless = 0 then False
  else if b.stateless = 1 then TraceConflict DigestSpace.selected tr
  else if b.stateless < 10 then ∃ m ∈ ForestCoverage.TwoDonor.masksFor (9 - ForestCoverage.TwoDonor.rowCap b.stateless), TraceConflict (ForestCoverage.TwoDonor.projection m) tr
  else TraceConflict ForestCoverage.firstAddress tr

omit [HashSemantics] in
theorem sampled_forgery {l b} {A : Adversary n} {e r pk t x tr last tape}
    (run : (game l b A e r).sample ⟨[],tape⟩ = some ((pk,some (t,x,true)),tr,last))
    (budget : @within (world last) b pk t x = true) (fresh : t.fresh x = true) :
    TraceConflict truncate16 tr ∨ forestPair b tr ∨
      ∃ o, @opening (world last) pk x = some o ∧ @OpeningPreimage (world last) pk t o (tr.map Entry.input) := by
  letI := world last
  have audited := sampled_audit run
  change (game l b A e r).audit evalHash = _ at audited
  have out := congrArg Prod.fst audited
  rw [audit_read] at out
  change (game l b A e r).read evalHash = (pk,some (t,x,true)) at out
  have cert := out
  rw [result,experiment_result] at cert
  obtain ⟨key,h⟩ := Prod.mk.inj cert
  obtain ⟨⟨t',x'⟩,played,ok⟩ := Option.map_eq_some_iff.mp h
  have hx : x' = x := congrArg (fun v : Transcript × Triple × Bool => v.2.1) ok
  have verified := congrArg (fun v : Transcript × Triple × Bool => v.2.2) ok
  change Shrincs.verify x'.message x'.signature x'.context (keyFromTape l e).publicKey.bytes = true at verified
  subst x'
  rw [key] at verified
  have wins' := wins_iff.mpr ⟨budget,fresh,verified⟩
  have traceEq : ((game l b A e r).audit evalHash).2 = tr := congrArg Prod.snd audited
  let p := game l b A e r
  have forest (o) (op : opening pk x = some o) (w : witness pk t x o .forestCoverage) :
      PrefixCollision (inputs evalHash p) ∨ forestPair b tr := by
    have ht : t' = t := congrArg Prod.fst ok
    subst t'
    have nd := run_donors played (by exact Nat.le_refl 0)
    rw [key] at nd
    have cap : t.stateless ≤ b.stateless := by
      have hb := budget
      simp only [within,charged,Bool.and_eq_true,decide_eq_true_eq] at hb
      exact hb.1.2
    have get {rec a z} (hr : rec ∈ records pk t) (ha : a ∈ descriptorInputs pk x o)
        (hz : z ∈ descriptorInputs pk rec.triple rec.opening) :
        a ∈ inputs evalHash p ∧ z ∈ inputs evalHash p :=
      ⟨capture out o op (List.mem_append_left _ (List.mem_append_left _ ha)),
       capture out o op (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨rec,hr,hz⟩)))⟩
    by_cases zero : b.stateless = 0
    · have shape := w.2
      split at shape <;> try contradiction
      rename_i rr cs hd ch
      obtain ⟨rc,f,_,_,rfl⟩ := ForestCoverage.sl_descriptor op ch
      obtain ⟨u,hu,_,cs,hcs,_⟩ := forest_witness w hd ch _ (ForestCoverage.first_mem _)
      have hm : u ∈ donors pk t := List.mem_filter.mpr ⟨hu,by simp [hcs]⟩
      have := List.length_pos_of_mem hm
      omega
    · by_cases one : b.stateless = 1
      · obtain ⟨rec,hr,a,ha,z,hz,ne,pair⟩ := ForestCoverage.single_donor op w (unique_donor (by omega))
        obtain ⟨ca,cz⟩ := get hr ha hz
        rcases pair with eq | eq
        · exact Or.inl ⟨_,ca,_,cz,ne,eq⟩
        · exact Or.inr (by simp only [forestPair,zero,one,ite_false,ite_true]
                           exact traceEq ▸ conflict_of (p := p) ⟨_,ca,_,cz,ne,eq⟩)
      · by_cases few : b.stateless < 10
        · obtain ⟨rec,hr,a,ha,z,hz,ne,pair⟩ := ForestCoverage.TwoDonor.many_donors op w _ (ForestCoverage.TwoDonor.cap_product (Nat.le_trans nd cap) few)
          obtain ⟨ca,cz⟩ := get hr ha hz
          rcases pair with eq | ⟨m,hm,eq⟩
          · exact Or.inl ⟨_,ca,_,cz,ne,eq⟩
          · right
            simp only [forestPair,zero,one,few,ite_false,ite_true]
            exact ⟨m,hm,traceEq ▸ conflict_of (p := p) ⟨_,ca,_,cz,ne,eq⟩⟩
        obtain ⟨rec,hr,a,ha,z,hz,ne,pair⟩ := ForestCoverage.coverage_collision op w
        obtain ⟨ca,cz⟩ := get hr ha hz
        rcases pair with eq | eq
        · exact Or.inl ⟨_,ca,_,cz,ne,eq⟩
        · exact Or.inr (by simp only [forestPair,zero,one,few,ite_false]
                           exact traceEq ▸ conflict_of (p := p) ⟨_,ca,_,cz,ne,eq⟩)
  rcases primitive_reduction_by wins' (capture out) forest with coll | sel | hit
  · exact Or.inl (traceEq ▸ conflict_of (project := truncate16) coll)
  · exact Or.inr (Or.inl sel)
  · exact Or.inr (Or.inr (by simpa only [inputs,traceEq] using hit))

end Shrincs.Security.ROM
