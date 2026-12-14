import Proofs.VerificationTree

namespace Shrincs.Security

variable [HashSemantics]
open Stateless

omit [HashSemantics] in
private theorem packed_shape (op xs) : (packed op xs : Tree Node).shape =
    packed op (xs.map Tree.shape) := by simp [packed, Tree.shape]

omit [HashSemantics] in
private theorem chain_shape (k m vs) :
    (chainTree k m vs : Tree Node).shape = chainTree k m.shape (vs.map fun _ => ()) := by
  simp [chainTree, packed_shape, List.map_map, Function.comp_def, Tree.shape]

omit [HashSemantics] in
private theorem path_shape (addr h i m vs) :
    (addPath addr h i m vs : Tree Node).shape = addPath addr h i m.shape (vs.map fun _ => ()) := by
  induction vs generalizing h i m <;> simp [addPath, *,packed_shape,Tree.shape]

omit [HashSemantics] in
private theorem sf_shape (p m vs) :
    (sfPath p m vs : Tree Node).shape = sfPath p m.shape (vs.map fun _ => ()) := by
  induction vs generalizing p m <;> simp [sfPath, *,packed_shape,Tree.shape]

omit [HashSemantics] in
private theorem fors_shape (s is vs) : (forestTrees s is vs : List (Tree Node)).map Tree.shape =
    forestTrees s is (vs.map fun _ => ()) := by
  induction is generalizing vs with
  | nil => rfl
  | cons i is ih =>
    cases vs <;> simp [forestTrees,path_shape,packed_shape,Tree.shape,ih,List.map_take,List.map_drop]

omit [HashSemantics] in
private theorem ht_shape (m vs ss) :
    (hypertree m vs ss : Tree Node).shape = hypertree m.shape (vs.map fun _ => ()) ss := by
  induction ss generalizing m vs <;> simp [hypertree, *,path_shape,chain_shape,List.map_take,List.map_drop]

omit [HashSemantics] in
private theorem sl_shape (sel fs ht) : (slTree sel fs ht : Tree Node).shape =
    slTree sel (List.replicate fs.length ()) (List.replicate ht.length ()) := by
  simp only [slTree,ht_shape,packed_shape,fors_shape,List.map_const']

omit [HashSemantics] in
private theorem path_leaves (addr h i m vs) :
    (addPath addr h i m vs : Tree Node).leaves = m.leaves ++ vs := by
  induction vs generalizing h i m <;> simp [addPath, *,packed,Tree.leaves]

omit [HashSemantics] in
theorem sf_leaves (p m vs) : (sfPath p m vs : Tree Node).leaves = m.leaves ++ vs := by
  induction vs generalizing p m <;> simp [sfPath, *,packed,Tree.leaves]

omit [HashSemantics] in
theorem chain_leaves (k m vs) : (chainTree k m vs : Tree Node).leaves = m.leaves ++ vs := by
  simp [chainTree,packed,Tree.leaves,List.flatMap_map]

omit [HashSemantics] in
private theorem fors_leaves (s is) (vs : List Node) (len : vs.length = is.length*14) :
    (forestTrees s is vs).flatMap Tree.leaves = vs := by
  induction is generalizing vs with
  | nil => simp_all [forestTrees]
  | cons i is ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      have h : (vs.drop Params.forsHeight).length = is.length*14 := by
        simp [Params.forsHeight]; simp at len; omega
      simp [forestTrees,path_leaves,packed, Tree.leaves,ih _ h]

omit [HashSemantics] in
private theorem ht_leaves (m : Tree Node) (vs : List Node) (ss : List Site) (len : vs.length = ss.length*44) :
    (hypertree m vs ss).leaves = m.leaves ++ vs := by
  induction ss generalizing m vs with
  | nil => simp_all [hypertree]
  | cons s ss ih =>
    have rest : (vs.drop 44).length = ss.length*44 := by simp [len,Nat.succ_mul]
    simp only [hypertree, ih _ _ rest,path_leaves,chain_leaves,List.append_assoc,List.take_append_drop]

theorem sl_leaves (pk : StatefulPublicKey) (s : Stateless.Signature) (f : Bytes) :
    (slTree (select pk s.r f) s.fors.val s.ht.val).leaves = s.fors.val ++ s.ht.val := by
  have fs : s.fors.val.length = (select pk s.r f).indices.length*14 := by
    simp [s.fors.property,select,selectDigest]
  have ht : s.ht.val.length = (select pk s.r f).sites.length*44 := by
    simp [s.ht.property,Selection.sites,Params.layers]
  simp [slTree,ht_leaves _ _ _ ht,packed,Tree.leaves,fors_leaves _ _ _ fs]

def Header.prefix (h : Header) (contents : List Node) : Bytes :=
  match h with
  | .sl r => 255 :: (r.val ++ contents.flatMap Subtype.val)
  | .sf p r c =>
    let width := (min p.location.depth Params.indexBits + 7)/8
    [p.height] ++ r.val ++ beBytes width p.index.toNat ++ beBytes 2 c.toNat ++ contents.tail.flatMap Subtype.val

/-- Rebuild the signature bytes from exactly the leaves committed by the hash circuit. -/
theorem opening_bytes {pk x o} (h : opening pk x = some o) :
    o.header.prefix o.tree.leaves = x.signature := by
  cases dec : decodeSignature x.signature with
  | none => simp [opening,dec] at h
  | some s =>
    obtain ⟨wf,wire⟩ := encode_decode dec
    cases s with
    | stateful s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
      obtain ⟨f,_,ds,_,_,_,eq⟩ := h
      cases eq
      rw [← wire]
      simp [Header.prefix,sf_leaves,chain_leaves,Tree.leaves,Signature.bytes,StatefulSignature.bytes,List.append_assoc]
    | stateless s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
      obtain ⟨f,_,eq⟩ := h
      cases eq
      rw [← wire]
      simp [Header.prefix,sl_leaves,Signature.bytes,Stateless.Signature.bytes]

def shapeAt (pk : StatefulPublicKey) (ctx msg : Bytes) : Header → Tree Unit
  | .sf p _ _ =>
    sfPath p (chainTree (.sf p) (.input ()) (List.replicate 32 ())) (List.replicate p.location.depth ())
  | .sl r =>
    let f := ((boundMessage ctx pk.sfRoot msg).toOption).getD []
    slTree (select pk r f) (List.replicate 140 ()) (List.replicate 220 ())

theorem opening_shape {pk x o} (h : opening pk x = some o) :
    o.tree.shape = shapeAt pk x.context x.message o.header := by
  cases dec : decodeSignature x.signature with
  | none => simp [opening,dec] at h
  | some s =>
    obtain ⟨wf,_⟩ := encode_decode dec
    cases s with
    | stateful s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
      obtain ⟨f,_,ds,_,_,_,eq⟩ := h
      cases eq
      simp only [sf_shape,chain_shape,Tree.shape,List.map_const',wf.2.2.1,wf.2.2.2]
      rfl
    | stateless s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
      obtain ⟨f,fr,eq⟩ := h
      cases eq
      simp [shapeAt,sl_shape,s.fors.property,s.ht.property,fr]

theorem ofList_calls (xs : List (Tree Node)) (seed) :
    ((Forest.ofList xs).eval seed).2 = xs.flatMap (fun x => (x.eval seed).calls) := by
  induction xs <;> simp_all [Forest.ofList,Forest.eval]

private theorem in_gate (op xs seed) {t : Tree Node} (mem : t ∈ xs) {c} (h : c ∈ (t.eval seed).calls) :
    c ∈ ((packed op xs).eval seed).calls := by
  apply List.mem_cons_of_mem
  rw [ofList_calls]
  exact List.mem_flatMap.mpr ⟨_,mem,h⟩

private theorem in_path (addr h i) (m : Tree Node) (vs seed c) (mem : c ∈ (m.eval seed).calls) :
    c ∈ ((addPath addr h i m vs).eval seed).calls := by
  induction vs generalizing h i m with
  | nil => exact mem
  | cons v vs ih => exact ih _ _ _ (in_gate _ _ _ List.mem_cons_self mem)

private theorem in_sf (p) (m : Tree Node) (vs seed c) (mem : c ∈ (m.eval seed).calls) :
    c ∈ ((sfPath p m vs).eval seed).calls := by
  induction vs generalizing p m with
  | nil => exact mem
  | cons v vs ih => exact ih _ _ (in_gate _ _ _ List.mem_cons_self mem)

private theorem in_ht (m : Tree Node) (vs ss seed c) (mem : c ∈ (m.eval seed).calls) :
    c ∈ ((hypertree m vs ss).eval seed).calls := by
  induction ss generalizing m vs with
  | nil => exact mem
  | cons s ss ih => exact ih _ _ (in_path _ _ _ _ _ _ _ (in_gate _ _ _ List.mem_cons_self mem))

private theorem in_fors (s is) (vs : List Node) (len : vs.length = is.length*14) (i) (hi : i ∈ is) (seed) :
    ∃ t ∈ forestTrees s is vs, ∃ v, Call.raw ⟨forsAddress s 0 i,[v]⟩ ∈ (t.eval seed).calls := by
  induction is generalizing vs with
  | nil => simp at hi
  | cons j js ih =>
    cases vs with
    | nil => simp at len
    | cons v rest =>
      rcases List.mem_cons.mp hi with rfl | hj
      · exact ⟨_,List.mem_cons_self,v,in_path _ _ _ _ _ _ _ List.mem_cons_self⟩
      · have hl : (rest.drop Params.forsHeight).length = js.length*14 := by
          simp [Params.forsHeight]; simp at len; omega
        obtain ⟨t,ht,v,hv⟩ := ih _ hl hj
        exact ⟨_,List.mem_cons_of_mem _ ht,_,hv⟩

/-- Digest targets extracted before the root comparison. Each of the ten
    selected FORS coordinates has a leaf hash in the stateless evaluation. -/
theorem opening_targets {pk x o} (h : opening pk x = some o) :
    match o.header, o.challenge with
    | .sf p .., .inl w => ∃ vs, Call.chains (.sf p) w vs ∈ (o.tree.eval pk.seed).calls
    | .sl _, .inr as => ∀ a ∈ as, ∃ v, Call.raw ⟨a,[v]⟩ ∈ (o.tree.eval pk.seed).calls
    | _, _ => False := by
  cases dec : decodeSignature x.signature with
  | none => simp [opening,dec] at h
  | some s =>
    cases s with
    | stateful s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
      obtain ⟨f,_,ds,_,_,_,eq⟩ := h
      cases eq
      refine ⟨s.chains,in_sf _ _ _ _ _ ?_⟩
      apply List.mem_cons.mpr; left
      simp [Tree.eval,Op.call]
      change s.chains = ((Forest.ofList (s.chains.map Tree.input)).eval pk.seed).1
      simp [List.map_map,Function.comp_def,Tree.eval]
    | stateless s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
      obtain ⟨f,_,eq⟩ := h
      cases eq
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have len : s.fors.val.length = (select pk s.r f).indices.length*14 := by
        simp [s.fors.property,select,selectDigest]
      obtain ⟨t,ht,v,hv⟩ := in_fors _ _ _ len i hi pk.seed
      exact ⟨v,in_ht _ _ _ _ _ (in_gate _ _ _ ht hv)⟩

end Shrincs.Security
