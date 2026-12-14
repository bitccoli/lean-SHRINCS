import Proofs.Producer

namespace Shrincs.Security.ROM
open Shared Stateless

/-- Counterfactual oracle used to locate a producing invocation. Outside the
    observed trace it always returns a prefix different from the target. -/
private def miss (y : Node) : Digest :=
  let z : Digest := ⟨List.replicate 32 0, by simp⟩
  let u : Digest := ⟨List.replicate 32 1, by simp⟩
  if truncate16 z = y then u else z

private theorem miss_ne (y : Node) : truncate16 (miss y) ≠ y := by
  dsimp only [miss]
  split
  · rename_i h; rw [← h]; decide
  · assumption

private theorem audit_agrees (p : Query α) (H G : Bytes → Digest)
    (h : ∀ e ∈ (p.audit H).2, G e.input = H e.input) : p.read G = p.read H := by
  induction p with
  | done => rfl
  | ask role bs next ih =>
    have head := h _ List.mem_cons_self
    change G bs = H bs at head
    simp only [Query.read,head]
    exact ih _ (fun e he => h _ (List.mem_cons_of_mem _ he))

theorem producer_in_run (p : Query α) (values : α → List Node)
    (source : ∀ (G : Bytes → Digest) y, y ∈ values (p.read G) → ∃ a, truncate16 (G a) = y)
    (H : Bytes → Digest) {y} (mem : y ∈ values (p.read H)) :
    ∃ e ∈ (p.audit H).2, truncate16 e.output = y := by
  classical
  let tr := (p.audit H).2
  let G := fun a => if a ∈ tr.map Entry.input then H a else miss y
  have same := audit_agrees p H G (fun e he => by
    dsimp only [G]; split
    · rfl
    · rename_i h; exact absurd (List.mem_map_of_mem he) h)
  obtain ⟨a,ha⟩ := source G y (same ▸ mem)
  by_cases hm : a ∈ tr.map Entry.input
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    have hGe : G e.input = H e.input := by
      dsimp only [G]; split
      · rfl
      · rename_i h; exact absurd (List.mem_map_of_mem he) h
    exact ⟨e,he,by rwa [audit_consistent H p _ he, ← hGe]⟩
  · have hGa : G a = miss y := by
      dsimp only [G]; split
      · rename_i h; exact absurd h hm
      · rfl
    exact False.elim (miss_ne y (hGa ▸ ha))

variable [HashSemantics]

def FromHash (y : Node) := ∃ input, Binding.Hash16 input = y

private theorem walk_from (step : Nat → Node → Id Node) (hs : ∀ i x, FromHash (step i x))
    (j n x) (hx : FromHash x) : FromHash (WotsC.walk step j x n) := by
  induction n generalizing j x with
  | zero => exact hx
  | succ n ih => exact ih _ _ (hs _ _)

private theorem sf_values (k p c ds) : ∀ y ∈ WotsC.chains k p c ds, FromHash y := by
  induction ds generalizing c with
  | nil => simp [WotsC.chains]
  | cons d ds ih =>
    simp only [WotsC.chains,List.forall_mem_cons]
    exact ⟨walk_from _ (fun _ _ => ⟨_,rfl⟩) _ _ _ (show FromHash (WotsC.secret k p c) from ⟨_,rfl⟩),ih _⟩

private theorem fx_from (k shape seed p n) : FromHash (Fxmss.value shape (WotsC.publicLeaf k) seed p n) := by
  cases n with
  | zero => exact ⟨_,rfl⟩
  | succ => unfold Fxmss.value; split <;> exact ⟨_,rfl⟩

private theorem fx_path_from (k shape seed loc p n vs) (h : Fxmss.opening shape (WotsC.publicLeaf k) seed loc p n = some vs) :
    ∀ y ∈ vs, FromHash y := by
  induction n generalizing p vs with
  | zero => simp only [Fxmss.opening] at h; split at h <;> cases h; simp
  | succ n ih =>
    simp only [Fxmss.opening] at h
    split at h
    · split at h <;> cases h; simp
    · obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp h
      intro y hy
      rcases List.mem_append.mp hy with old | new
      · exact ih _ _ ht _ old
      · cases List.mem_singleton.mp new; exact fx_from ..

private theorem merkle_from (leaf : Nat → Node) (parent : Merkle.Branch)
    (hl : ∀ i, FromHash (leaf i)) (hp : ∀ h i a b, FromHash (parent h i a b)) (n i) :
    FromHash (Merkle.value leaf parent n i) := by cases n <;> first | exact hl _ | exact hp ..

private theorem path_from (leaf : Nat → Node) (parent : Merkle.Branch)
    (hl : ∀ i, FromHash (leaf i)) (hp : ∀ h i a b, FromHash (parent h i a b)) (h i n) :
    ∀ y ∈ Merkle.path leaf parent h i n, FromHash y := by
  induction n generalizing h i with
  | zero => simp [Merkle.path]
  | succ n ih => exact List.forall_mem_cons.mpr ⟨merkle_from _ _ hl hp ..,ih _ _⟩

private theorem tw_from (seed sk site c ds) : ∀ y ∈ twValues seed sk site c ds, FromHash y := by
  induction ds generalizing c with
  | nil => simp [twValues]
  | cons d ds ih =>
    exact List.forall_mem_cons.mpr ⟨walk_from _ (fun _ _ => ⟨_,rfl⟩) _ _ _ ⟨_,rfl⟩,ih _⟩

private theorem sl_layers (seed sk msg ss) : ∀ y ∈ signLayers seed sk msg ss, FromHash y := by
  induction ss generalizing msg with
  | nil => simp [signLayers]
  | cons s ss ih =>
    simp only [signLayers,xmssSign,List.forall_mem_append]
    exact ⟨⟨tw_from _ _ _ _ _,path_from _ _ (fun _ => ⟨_,rfl⟩) (fun _ _ _ _ => ⟨_,rfl⟩) _ _ _⟩,ih _⟩

private theorem sl_fields (k f rand) :
    ∀ y ∈ (Stateless.sign k f rand).fors.val ++ (Stateless.sign k f rand).ht.val, FromHash y := by
  rw [List.forall_mem_append]
  constructor
  · intro y hy
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hy
    rcases List.mem_cons.mp hi with rfl | path
    · exact ⟨_,rfl⟩
    · exact path_from _ _ (fun _ => ⟨_,rfl⟩) (fun _ _ _ _ => ⟨_,rfl⟩) _ _ _ _ path
  · exact sl_layers _ _ _ _

def fields (wire : Bytes) := match decodeSignature wire with
  | some (.stateful s) => s.chains ++ s.path
  | some (.stateless s) => s.fors.val ++ s.ht.val
  | none => []

private theorem sf_fields {k : StatefulSecretKey} {q : UInt64} {loc f wire}
    (sel : k.layout.select q.toNat = some loc) (sig : signAt k loc f = .ok wire) :
    ∀ y ∈ fields wire, FromHash y := by
  simp only [signAt] at sig
  split at sig <;> try contradiction
  rename_i c ds hg
  split at sig <;> try contradiction
  rename_i path hp
  cases sig
  let s := StatefulSignature.mk loc.position (k.randomizer loc.position f) c (WotsC.chains k loc.position 0 ds) path
  have facts := WotsC.digit_facts (WotsC.grind_sound hg)
  have bounds := k.layout.select_bounds sel
  have locEq := k.layout.selected_location sel
  have pathDepth := (Fxmss.opening_correct _ _ _ _ _ _ _ hp).1
  have wf : (Signature.stateful s).WellFormed := by
    change 0 < loc.position.location.depth ∧ loc.position.index.toNat < 2^loc.position.location.depth ∧
      (WotsC.chains k loc.position 0 ds).length = 32 ∧ path.length = loc.position.location.depth
    have idx := congrArg Location.index locEq
    change loc.position.index.toNat = loc.index at idx
    rw [locEq,idx,WotsC.chains_length,facts.1]
    exact ⟨bounds.1,bounds.2.2.1,rfl,by simpa [Fxmss.root] using pathDepth.symm⟩
  change ∀ y ∈ fields (Signature.stateful s).bytes, FromHash y
  simp only [fields,decode_encode _ wf,List.forall_mem_append]
  exact ⟨sf_values _ _ _ _,fx_path_from _ _ _ _ _ _ _ hp⟩

theorem sign_fields {k : StatefulSecretKey} {msg ctx q rand wire}
    (sig : Shrincs.sign msg ctx k.bytes q rand = .ok wire) : ∀ y ∈ fields wire, FromHash y := by
  simp only [Shrincs.sign,parse_secretKey,bind,Except.bind] at sig
  split at sig <;> try contradiction
  split at sig
  · simp only [signStateful,bind,Except.bind] at sig
    split at sig <;> try contradiction
    split at sig <;> try contradiction
    exact sf_fields (by assumption) sig
  · split at sig <;> try contradiction
    cases sig
    rename_i framed frame
    change ∀ y ∈ fields (Signature.stateless (Stateless.sign k framed rand)).bytes, FromHash y
    rw [fields,decode_encode (.stateless _) trivial]
    exact sl_fields _ _ _

/-- Each signed chain value, authentication node, and FORS secret has an actual
    SHA producer in that signing request, for every functional oracle. -/
theorem signing_origins (role k msg ctx q rand wire)
    (signed : (Oracle.sign (query role) msg ctx k q rand).read evalHash = .ok wire) :
    ∀ y ∈ fields wire, ∃ e ∈ ((Oracle.sign (query role) msg ctx k q rand).audit evalHash).2, truncate16 e.output = y := by
  let p := Oracle.sign (query role) msg ctx k q rand
  let values : Except Error Bytes → List Node := fun v => match v with | .ok w => fields w | .error _ => []
  have origin (G : Bytes → Digest) y (hy : y ∈ values (p.read G)) : ∃ a, truncate16 (G a) = y := by
    letI : HashSemantics := ⟨G⟩
    change y ∈ values ((Oracle.sign (query role) msg ctx k q rand).read evalHash) at hy
    rw [read_sign,Oracle.sign_sha256] at hy
    cases h : Shrincs.sign msg ctx k.bytes q rand with
    | error => simp [h,values] at hy
    | ok v => exact sign_fields h y (by simpa only [h,values] using hy)
  intro y hy
  apply producer_in_run p values origin evalHash
  simpa only [p,signed,values] using hy

attribute [local irreducible] Oracle.generateKey Fxmss.value WotsC.publicLeaf Merkle.value

/-- Both public roots have producing queries during key generation. -/
theorem key_origins (role sk prf seed l) :
    let p := Oracle.generateKey (query role) sk prf seed l
    ∀ y ∈ [(p.read evalHash).publicKey.sfRoot,(p.read evalHash).publicKey.slRoot],
      ∃ e ∈ (p.audit evalHash).2, truncate16 e.output = y := by
  dsimp only
  intro target member
  refine producer_in_run (Oracle.generateKey (query role) sk prf seed l) (fun k : StatefulSecretKey => [k.publicKey.sfRoot,k.publicKey.slRoot]) ?_ evalHash member
  intro G y mem
  letI : HashSemantics := ⟨G⟩
  change y ∈ [((Oracle.generateKey (query role) sk prf seed l).read evalHash).publicKey.sfRoot,
    ((Oracle.generateKey (query role) sk prf seed l).read evalHash).publicKey.slRoot] at mem
  rw [read_generateKey,Oracle.generateKey_sha256] at mem
  rcases List.mem_cons.mp mem with rfl | hm
  · exact fx_from ..
  · cases List.mem_singleton.mp hm
    exact merkle_from _ _ (fun _ => ⟨_,rfl⟩) (fun _ _ _ _ => ⟨_,rfl⟩) ..

end Shrincs.Security.ROM
