import Proofs.UxReleaseSeparation

namespace Shrincs.Security.Work
open Replay
set_option maxRecDepth 4096

variable [HashSemantics]

/-- Exact public hash calls made while inspecting a well-formed stateful
    signature. The descriptor consists of H_msg's two calls and H_grind's
    winning call; all remaining calls belong to WOTS+C and the Merkle path. -/
theorem stateful_inspect_inputs
    (pk : StatefulPublicKey) (x : Triple) (s : StatefulSignature)
    (f : Bytes) (ds : List Nat)
    (wire : decodeSignature x.signature = some (.stateful s))
    (frame : boundMessage x.context pk.slRoot x.message = .ok f)
    (digits : wotsDigits (grindHash evalHash pk.seed s.position
      (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
      s.counter) = some ds)
    (sized : (s.chains.length == ds.length) = true) :
    inputs evalHash (inspect pk x) =
      [s.randomizer.val ++ pk.seed.val ++ pk.sfRoot.val ++ s.position.bytes ++ f,
       s.randomizer.val ++ pk.seed.val ++
         (evalHash (s.randomizer.val ++ pk.seed.val ++ pk.sfRoot.val ++ s.position.bytes ++ f)).val ++
         s.position.bytes,
       grindInput pk.seed s.position
         (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f) s.counter] ++
      inputs evalHash (tree pk.seed
        (sfPath s.position
          (chainTree (.sf s.position) (.input
            (grindHash evalHash pk.seed s.position
              (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f) s.counter))
            s.chains) s.path)) := by
  simp only [inspect,wire,frame,inputs_bind]
  simp only [shrincs_audit, messageHash, grindHash] at digits ⊢
  simp only [digits, sized, shrincs_audit]
  have query_inputs (bs : Bytes) :
      inputs evalHash (Shared.query .verification bs) = [bs] := rfl
  have pure_inputs : inputs evalHash (pure () : Shared.Query Unit) = [] := rfl
  simp only [ite_true, inputs_bind, query_inputs, pure_inputs,
    List.append_nil, List.cons_append, List.nil_append]

/-- Any keygen-shaped input in a well-formed stateful public replay must
    occur in the WOTS+C or Merkle computation. The message and grinding
    descriptor inputs are structurally disjoint from keygen inputs. -/
theorem keygen_stateful_inspect_in_tree
    (pk : StatefulPublicKey) (x : Triple) (s : StatefulSignature)
    (f : Bytes) (ds : List Nat)
    (wire : decodeSignature x.signature = some (.stateful s))
    (frame : boundMessage x.context pk.slRoot x.message = .ok f)
    (digits : wotsDigits (grindHash evalHash pk.seed s.position
      (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
      s.counter) = some ds)
    (sized : (s.chains.length == ds.length) = true)
    (nonzeroHeight : s.position.height ≠ 0)
    {a : Bytes} (keygen : IsKeygenInput a)
    (published : a ∈ inputs evalHash (inspect pk x)) :
    a ∈ inputs evalHash (tree pk.seed
      (sfPath s.position
        (chainTree (.sf s.position) (.input
          (grindHash evalHash pk.seed s.position
            (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f) s.counter))
          s.chains) s.path)) := by
  rw [stateful_inspect_inputs pk x s f ds wire frame digits sized] at published
  rcases List.mem_append.mp published with descriptor | tree
  · rcases List.mem_cons.mp descriptor with first | rest
    · subst a
      exact False.elim ((not_keygen_msg_inner s.randomizer pk.seed pk.sfRoot
        s.position f nonzeroHeight) keygen)
    · rcases List.mem_cons.mp rest with second | rest
      · subst a
        exact False.elim ((not_keygen_msg_outer s.randomizer pk.seed
          (evalHash (s.randomizer.val ++ pk.seed.val ++ pk.sfRoot.val ++
            s.position.bytes ++ f)) s.position) keygen)
      · rcases List.mem_cons.mp rest with third | impossible
        · subst a
          exact False.elim ((not_keygen_grind pk.seed s.position
            (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
            s.counter) keygen)
        · cases impossible
  · exact tree

/-- The same classification specialized to a divergence of two sampled
    keygen caches. It reduces the release-stability proof to WOTS+C and the
    Merkle path, even when the two raw cache keys differ. -/
theorem keygen_divergence_stateful_inspect_in_tree
    {sk prf seed : Node} {layout : Layout}
    {ds₁ ds₂ : List Digest} {k₁ k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Shared.Trace} {t₁ t₂ : Shared.Table}
    (run₁ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₁⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₂⟩ = some (k₂,tr₂,t₂))
    (pk : StatefulPublicKey) (x : Triple) (s : StatefulSignature)
    (f : Bytes) (ds : List Nat)
    (wire : decodeSignature x.signature = some (.stateful s))
    (frame : boundMessage x.context pk.slRoot x.message = .ok f)
    (digits : wotsDigits (grindHash evalHash pk.seed s.position
      (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
      s.counter) = some ds)
    (sized : (s.chains.length == ds.length) = true)
    (nonzeroHeight : s.position.height ≠ 0)
    {a : Bytes} (changed : a ∈ ROM.FirstHidden.cacheDivergences t₁ t₂)
    (published : a ∈ inputs evalHash (inspect pk x)) :
    a ∈ inputs evalHash (tree pk.seed
      (sfPath s.position
        (chainTree (.sf s.position) (.input
          (grindHash evalHash pk.seed s.position
            (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f) s.counter))
          s.chains) s.path)) :=
  keygen_stateful_inspect_in_tree pk x s f ds wire frame digits sized
    nonzeroHeight (keygen_divergences_isKeygen run₁ run₂ changed) published

/-- A one-sibling public FXMSS path makes one Merkle hash call, at its
    parent position. Every other call comes from the WOTS leaf subtree. -/
theorem sfPath_one_input_site (seed : Node) (p : Position)
    (base : Tree Node) (sibling : Node) {a : Bytes}
    (member : a ∈ inputs evalHash
      (tree seed (sfPath p base [sibling]))) :
    a ∈ inputs evalHash (tree seed base) ∨
      inputAddress a = addressBytes ⟨p.height+1,p.index >>> 1⟩ .tree := by
  simp [sfPath, packed, Forest.ofList, tree, forest, gate, makeBlock,
    Op.call, inputs_bind, shrincs_audit] at member
  rcases member with inside | root
  · exact Or.inl inside
  · right
    subst a
    simp only [Block.bytes, sfMerkle]
    exact padded_address seed ⟨p.height+1,p.index >>> 1⟩ .tree _

private theorem forest_input_nodes (seed : Node) (vs : List Node) :
    (forest seed (Forest.ofList (vs.map Tree.input))).read evalHash = vs ∧
    inputs evalHash (forest seed (Forest.ofList (vs.map Tree.input))) = [] := by
  induction vs with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
      change
        Shared.Query.read evalHash
          ((forest seed (Forest.ofList (vs.map Tree.input))).bind
            (fun xs => pure (v :: xs))) = v :: vs ∧
        inputs evalHash
          ((forest seed (Forest.ofList (vs.map Tree.input))).bind
            (fun xs => pure (v :: xs))) = []
      constructor
      · change Shared.Query.read evalHash
          ((forest seed (Forest.ofList (vs.map Tree.input))) >>=
            fun xs => pure (v :: xs)) = v :: vs
        rw [Shared.read_bind]
        change v :: Shared.Query.read evalHash
          (forest seed (Forest.ofList (vs.map Tree.input))) = v :: vs
        exact congrArg (List.cons v) ih.1
      · change inputs evalHash
          ((forest seed (Forest.ofList (vs.map Tree.input))) >>=
            fun xs => pure (v :: xs)) = []
        rw [inputs_bind]
        change inputs evalHash (forest seed (Forest.ofList (vs.map Tree.input))) ++ [] = []
        simpa only [List.append_nil] using ih.2

/-- Public WOTS+C leaf replay consists of chain suffixes and one public-key
    compression call at the leaf address. -/
theorem chainTree_input_site (seed : Node) (p : Position)
    (word : Node) (vs : List Node) {a : Bytes}
    (member : a ∈ inputs evalHash
      (tree seed (chainTree (.sf p) (.input word) vs))) :
    a ∈ chainInputs seed (.sf p) 0 ((wotsDigits word).getD []) vs ∨
      inputAddress a = addressBytes p .wotsPk := by
  simp [chainTree, packed, Forest.ofList, tree, forest, gate, makeBlock,
    Op.call, inputs_bind, shrincs_audit] at member
  have nodes := forest_input_nodes seed vs
  dsimp only [Forest.ofList] at nodes
  simp only [nodes.1, nodes.2, WotsKey.digits, List.not_mem_nil,
    false_or] at member
  rcases member with chain | pk
  · exact Or.inl (by simpa only [tips_inputs] using chain)
  · right
    subst a
    simp only [Block.bytes, WotsKey.address]
    exact padded_address seed p .wotsPk _

/-- For the first UXMSS leaf (whose authentication path has one sibling),
    every keygen-cache input reconstructed by public verification is either
    a WOTS+C suffix call, the leaf's WOTS public-key compression, or the root
    Merkle call. The address cases remain valid when raw payloads mutate. -/
theorem first_leaf_keygen_release_sites
    {sk prf seed : Node} {layout : Layout}
    {ds₁ ds₂ : List Digest} {k₁ k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Shared.Trace} {t₁ t₂ : Shared.Table}
    (run₁ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₁⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₂⟩ = some (k₂,tr₂,t₂))
    (pk : StatefulPublicKey) (x : Triple) (s : StatefulSignature)
    (f : Bytes) (ds : List Nat) (sibling : Node)
    (wire : decodeSignature x.signature = some (.stateful s))
    (frame : boundMessage x.context pk.slRoot x.message = .ok f)
    (digits : wotsDigits (grindHash evalHash pk.seed s.position
      (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
      s.counter) = some ds)
    (sized : (s.chains.length == ds.length) = true)
    (nonzeroHeight : s.position.height ≠ 0)
    (onePath : s.path = [sibling])
    {a : Bytes} (changed : a ∈ ROM.FirstHidden.cacheDivergences t₁ t₂)
    (published : a ∈ inputs evalHash (inspect pk x)) :
    a ∈ chainInputs pk.seed (.sf s.position) 0 ds s.chains ∨
      inputAddress a = addressBytes s.position .wotsPk ∨
      inputAddress a = addressBytes
        ⟨s.position.height+1,s.position.index >>> 1⟩ .tree := by
  have inTree := keygen_divergence_stateful_inspect_in_tree
    run₁ run₂ pk x s f ds wire frame digits sized nonzeroHeight changed published
  rw [onePath] at inTree
  rcases sfPath_one_input_site pk.seed s.position _ sibling inTree with leaf | parent
  · rcases chainTree_input_site pk.seed s.position _ s.chains leaf with suffix | compressed
    · left
      simpa only [digits, Option.getD_some] using suffix
    · exact Or.inr (Or.inl compressed)
  · exact Or.inr (Or.inr parent)

/-- A keygen cache row at a chain step before the first leaf's disclosed digit
    is absent from *all* public verification calls for that signature. -/
theorem first_leaf_predigit_not_replayed
    {sk prf seed : Node} {layout : Layout}
    {ds₁ ds₂ : List Digest} {k₁ k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Shared.Trace} {t₁ t₂ : Shared.Table}
    (run₁ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₁⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₂⟩ = some (k₂,tr₂,t₂))
    (pk : StatefulPublicKey) (x : Triple) (s : StatefulSignature)
    (f : Bytes) (ds : List Nat) (sibling : Node)
    (wire : decodeSignature x.signature = some (.stateful s))
    (frame : boundMessage x.context pk.slRoot x.message = .ok f)
    (digits : wotsDigits (grindHash evalHash pk.seed s.position
      (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
      s.counter) = some ds)
    (sized : (s.chains.length == ds.length) = true)
    (nonzeroHeight : s.position.height ≠ 0)
    (onePath : s.path = [sibling])
    (size : ds.length = 32) (bounded : ∀ v ∈ ds, v ≤ 15)
    {c j d : Nat} (digit : ds[c]? = some d) (early : j < d)
    (small : j < 15)
    {a : Bytes} (changed : a ∈ ROM.FirstHidden.cacheDivergences t₁ t₂)
    (address : inputAddress a =
      addressBytes s.position (.chain c.toUInt32 j.toUInt32)) :
    a ∉ inputs evalHash (inspect pk x) := by
  intro published
  rcases first_leaf_keygen_release_sites run₁ run₂ pk x s f ds sibling
    wire frame digits sized nonzeroHeight onePath changed published with
    suffix | compressed | parent
  · exact prior_step_address_not_released_by_suffix size bounded digit early
      small address suffix
  · have role := (statefulAddress_injective (address.symm.trans compressed)).2
    cases role
  · have role := (statefulAddress_injective (address.symm.trans parent)).2
    cases role

/-- A keygen cache input at a position outside the first leaf and its root
    cannot be replayed by that leaf's public verifier. This includes all
    private inputs inside the opposite FXMSS sibling subtree. -/
theorem first_leaf_offpath_not_replayed
    {sk prf seed : Node} {layout : Layout}
    {ds₁ ds₂ : List Digest} {k₁ k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Shared.Trace} {t₁ t₂ : Shared.Table}
    (run₁ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₁⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (Shared.query .keygen) sk prf seed layout).sample
      ⟨[],ds₂⟩ = some (k₂,tr₂,t₂))
    (pk : StatefulPublicKey) (x : Triple) (s : StatefulSignature)
    (f : Bytes) (ds : List Nat) (sibling : Node)
    (wire : decodeSignature x.signature = some (.stateful s))
    (frame : boundMessage x.context pk.slRoot x.message = .ok f)
    (digits : wotsDigits (grindHash evalHash pk.seed s.position
      (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position f)
      s.counter) = some ds)
    (sized : (s.chains.length == ds.length) = true)
    (nonzeroHeight : s.position.height ≠ 0)
    (onePath : s.path = [sibling])
    (bounded : ∀ v ∈ ds, v ≤ 15)
    {q : Position} {role : StatefulRole}
    (offLeaf : q ≠ s.position)
    (offRoot : q ≠ ⟨s.position.height+1,s.position.index >>> 1⟩)
    {a : Bytes} (changed : a ∈ ROM.FirstHidden.cacheDivergences t₁ t₂)
    (address : inputAddress a = addressBytes q role) :
    a ∉ inputs evalHash (inspect pk x) := by
  intro published
  rcases first_leaf_keygen_release_sites run₁ run₂ pk x s f ds sibling
    wire frame digits sized nonzeroHeight onePath changed published with
    suffix | compressed | parent
  · obtain ⟨chain,step,site⟩ := stateful_suffix_address bounded suffix
    exact offLeaf (statefulAddress_injective (address.symm.trans site)).1
  · exact offLeaf (statefulAddress_injective (address.symm.trans compressed)).1
  · exact offRoot (statefulAddress_injective (address.symm.trans parent)).1

end Shrincs.Security.Work
