import Proofs.WotsBinding
import Proofs.Address

namespace Shrincs.Binding

variable [HashSemantics]
attribute [local irreducible] evalHash WotsC.recover messageHash rootFromPath

omit [HashSemantics] in
/-- Equal complete chain inputs fix the typed wire address and the node value.
    The fixed-width fields here are the ones SHA-256 actually receives. -/
theorem chainInput_injective (seed p q c j c' j' x y)
    (same : chainInput seed p c j x = chainInput seed q c' j' y) :
    p = q ∧ c.toUInt32 = c'.toUInt32 ∧ j.toUInt32 = j'.toUInt32 ∧ x = y := by
  unfold chainInput at same
  obtain ⟨pre, val⟩ := List.append_inj' same (x.property.trans y.property.symm)
  obtain ⟨pos, role⟩ := statefulAddress_injective (List.append_cancel_left pre)
  obtain ⟨hc,hj⟩ := StatefulRole.chain.inj role
  exact ⟨pos,hc,hj,Subtype.ext val⟩

omit [HashSemantics] in
theorem addressed_domains_disjoint (seed p q r s) (x y : Bytes) :
    paddedSeed seed ++ addressBytes p r ++ x ≠ paddedSeed seed ++ statelessAddressBytes q s ++ y := by
  simp only [List.append_assoc]
  intro eq
  have addresses := (List.append_inj (List.append_cancel_left eq) (by rfl)).1
  exact address_domains_disjoint p q r s addresses

/-- The byte verifier supplies exactly this digested message, recovered leaf
    and opening to the WOTS+C and FXMSS binding lemmas. -/
theorem stateful_opening {msg wire ctx pk : Bytes} (tag : wire.head? ≠ some 255)
    (verified : verify msg wire ctx pk = true) :
    ∃ key s framed leaf, StatefulPublicKey.parse pk = some key ∧ parseStateful wire = some s ∧
      boundMessage ctx key.slRoot msg = .ok framed ∧
      WotsC.recover evalHash key.seed s.position
        (messageHash evalHash s.randomizer key.seed key.sfRoot s.position framed) s.counter s.chains = some leaf ∧
      rootFromPath evalHash key.seed s.position leaf s.path = key.sfRoot := by
  have ok : verifyStateful msg wire ctx pk = true := by
    unfold verify at verified
    split at verified
    · exact False.elim (tag rfl)
    · exact verified
  unfold verifyStateful verifyStatefulWith at ok
  simp only [bind, pure, Id.run] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ⟨_,_,_,_,by assumption,by assumption,by assumption,by assumption,Subtype.ext (beq_iff_eq.mp ok)⟩

omit [HashSemantics] in
/-- Fixed-width roots and the context length octet bind the two variable-length fields. -/
theorem frame_injective {ctx ctx' msg msg' f : Bytes} {root root' : Node}
    (a : boundMessage ctx root msg = .ok f) (b : boundMessage ctx' root' msg' = .ok f) :
    ctx = ctx' ∧ root = root' ∧ msg = msg' := by
  unfold boundMessage at a b
  split at a <;> try contradiction
  split at a <;> try contradiction
  split at b <;> try contradiction
  split at b <;> try contradiction
  have e := Except.ok.inj (a.trans b.symm)
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at e
  obtain ⟨byte, rest⟩ := e
  have len := congrArg UInt8.toNat byte
  change ctx.length % 256 = ctx'.length % 256 at len
  have lenEq : ctx.length = ctx'.length := by omega
  obtain ⟨ec,rest⟩ := List.append_inj rest lenEq
  obtain ⟨er,em⟩ := List.append_inj rest (root.property.trans root'.property.symm)
  exact ⟨ec,Subtype.ext er,em⟩

/-- Full-width H_msg collision witness for two different frames at one key,
    randomizer and position. -/
theorem message_binding (r seed root p) (f g : Bytes) (diff : f ≠ g)
    (same : messageHash evalHash r seed root p f = messageHash evalHash r seed root p g) :
    ∃ a b, a ≠ b ∧ evalHash a = evalHash b := by
  unfold messageHash at same
  let pre := r.val ++ seed.val
  let inner := fun frame => pre ++ root.val ++ p.bytes ++ frame
  let outer := fun (d : Digest) => pre ++ d.val ++ p.bytes
  by_cases eq : evalHash (inner f) = evalHash (inner g)
  · exact ⟨_,_,fun h => diff (List.append_cancel_left h),eq⟩
  · exact ⟨outer (evalHash (inner f)),outer (evalHash (inner g)),
      fun h => eq (Subtype.ext (List.append_cancel_left (List.append_cancel_right h))),same⟩

def StatelessFork (seed : Node) (pos : Position) (role : Nat → Nat → StatelessRole) :=
  ∃ (j k : Nat) (l r l' r' : Node), let pre := paddedSeed seed ++ statelessAddressBytes pos (role j k)
    Collision (pre ++ (l.val ++ r.val)) (pre ++ (l'.val ++ r'.val))

theorem xmss_binding (seed pos i a b xs ys) (diff : a ≠ b) (depth : xs.length = ys.length)
    (same : Merkle.climb (Stateless.xmssBranch seed pos) 0 i a xs =
      Merkle.climb (Stateless.xmssBranch seed pos) 0 i b ys) :
    StatelessFork seed pos (fun h j => .xmss h.toUInt32 j.toUInt32) :=
  balanced_binding seed pos _ 0 i a b xs ys diff depth same

theorem fors_binding (seed site i a b xs ys) (diff : a ≠ b) (depth : xs.length = ys.length)
    (same : Merkle.climb (Stateless.forsBranch seed site) 0 i a xs =
      Merkle.climb (Stateless.forsBranch seed site) 0 i b ys) :
    StatelessFork seed site.position (fun h j => .forsTree site.keypair.toUInt32 h.toUInt32 j.toUInt32) :=
  balanced_binding seed site.position _ 0 i a b xs ys diff depth same

theorem stateless_opening {msg body ctx pk : Bytes} (ok : verify msg (255 :: body) ctx pk = true) :
    ∃ key s framed, StatefulPublicKey.parse pk = some key ∧ parseStatelessBody body = some s ∧
      boundMessage ctx key.sfRoot msg = .ok framed ∧
      let sel := Stateless.select key s.r framed
      let leaf := Stateless.forsRecover key.seed sel.bottom sel.indices s.fors.val
      Stateless.recoverLayers key.seed leaf s.ht.val sel.sites = key.slRoot := by
  simp only [verify, Id.run] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ⟨_,_,_,by assumption,by assumption,by assumption,Subtype.ext (beq_iff_eq.mp ok)⟩

end Shrincs.Binding
