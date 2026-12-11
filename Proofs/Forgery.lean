import Proofs.OpeningTranscript
import Model.HashGames

namespace Shrincs.Security

variable [HashSemantics]

private theorem checked_facts {pk x o} (h : checked pk x = some o) :
    opening pk x = some o ∧ (o.tree.eval pk.seed).value = o.header.root pk := by
  simp [checked,Option.filter_eq_some_iff] at h
  exact ⟨h.1,Subtype.ext h.2⟩

private theorem record_facts {pk t r} (h : r ∈ records pk t) :
    r.triple ∈ t.issued ∧ checked pk r.triple = some r.opening := by
  obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp h
  obtain ⟨o,ho,eq⟩ := Option.map_eq_some_iff.mp eq
  subst r
  exact ⟨hx,ho⟩

omit [HashSemantics] in
private theorem root_exposed (h : Header) (pk : StatefulPublicKey) (rs : List Call) :
    Exposed [pk.sfRoot,pk.slRoot] rs (h.root pk) := by cases h <;> simp [Exposed,Header.root]

private theorem chain_alternative {pk t x o c r}
    (hc : c ∈ (o.tree.eval pk.seed).calls) (hr : r ∈ book pk t)
    (eq : c.block pk.seed = r.block pk.seed) (diff : c ≠ r) : witness pk t x o .chains := by
  have addr := congrArg Block.address eq
  have tips := congrArg Block.payload eq
  cases c with
  | raw a => cases r with
    | raw b =>
      have ad : a.address = b.address := Subtype.ext addr
      have pl : a.payload = b.payload := tips
      exact False.elim (diff (by cases a; cases b; congr 2))
    | chains k w vs => exact False.elim (a.address.property k addr)
  | chains k w vs => cases r with
    | raw b => exact False.elim (b.address.property k addr.symm)
    | chains j z ws =>
      obtain rfl := WotsKey.address_inj addr
      exact ⟨k,w,vs,z,ws,hc,hr,fun h => diff (by cases h; rfl),tips⟩

theorem extract_witness {b pk t x} (win : wins b pk t x = true) :
    ∃ o, opening pk x = some o ∧ ∃ risk, witness pk t x o risk := by
  classical
  obtain ⟨_,fresh,ok⟩ := wins_iff.mp win
  obtain ⟨o,ho⟩ := Option.isSome_iff_exists.mp (checked_of_verify pk x ok)
  obtain ⟨opened,root⟩ := checked_facts ho
  refine ⟨o,opened,?_⟩
  by_cases coll : witness pk t x o .collision
  · exact ⟨_,coll⟩
  by_cases alt : witness pk t x o .chains
  · exact ⟨_,alt⟩
  have same : Align pk.seed (o.tree.eval pk.seed).calls (book pk t) := by
    intro c hc r hr out
    by_cases eq : c.block pk.seed = r.block pk.seed
    · exact Classical.byContradiction (fun ne => alt (chain_alternative hc hr eq ne))
    · exact False.elim (coll ⟨c,hc,r,hr,fun h => eq (Block.bytes_injective _ h),out⟩)
  by_cases prior : ∃ r ∈ records pk t, sameDescriptor x o r
  · obtain ⟨r,hr,ctx,msg,head⟩ := prior
    obtain ⟨issued,chk⟩ := record_facts hr
    obtain ⟨old,oldroot⟩ := checked_facts chk
    have form : o.tree.shape = r.opening.tree.shape := by
      rw [opening_shape opened,opening_shape old,ctx,msg,head]
    have value : (o.tree.eval pk.seed).value = (r.opening.tree.eval pk.seed).value := by
      rw [root,oldroot,head]
    have leaves := tree_binding pk.seed _ _ form
      (fun c hc q hq => same c hc q (List.mem_flatMap.mpr ⟨r,hr,hq⟩)) value
    have wire : x.signature = r.triple.signature := by
      rw [← opening_bytes opened,← opening_bytes old,head,leaves]
    have eq : x = r.triple := Triple.ext ctx msg wire
    have absent : x ∉ t.issued := by simpa [Transcript.fresh] using fresh
    exact False.elim (absent (eq ▸ issued))
  · have newDesc : ∀ r ∈ records pk t, ¬sameDescriptor x o r := fun r hr h => prior ⟨r,hr,h⟩
    by_cases target : witness pk t x o .target
    · exact ⟨_,target⟩
    have reg : Registered pk.seed [pk.sfRoot,pk.slRoot] (book pk t) (o.tree.eval pk.seed).calls := by
      intro c hc hit
      apply Classical.byContradiction
      intro absent
      apply target
      refine ⟨c,hc,hit,?_⟩
      intro r hr eq
      exact absent ((same _ hc _ hr (congrArg Binding.Hash16 eq)) ▸ hr)
    have included := tree_registered pk.seed _ _ o.tree reg (root ▸ root_exposed o.header pk _)
    have seen := opening_targets opened
    cases hd : o.header <;> cases ch : o.challenge <;> simp only [hd,ch] at seen
    · obtain ⟨vs,hv⟩ := seen
      exact ⟨.statefulDigest,newDesc,by simpa [hd,ch] using Exists.intro vs (included _ hv)⟩
    · refine ⟨.forestCoverage,newDesc,?_⟩
      simp only [hd,ch]
      intro a ha
      obtain ⟨v,hv⟩ := seen a ha
      exact ⟨v,included _ hv⟩

end Shrincs.Security
