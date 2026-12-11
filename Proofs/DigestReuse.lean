import Statements.Binding

namespace Shrincs.Binding
attribute [local irreducible] sha256

/-- All witnesses are serialized calls of the two message/grind computations.
    The log can contain an accepted word selected by grinding. -/
def digestInputs (pk : StatefulPublicKey) (p : Position) (r : Node) (c : UInt16) (f : Bytes) :
    List Bytes :=
  let pre := r.val ++ pk.seed.val
  let inner := pre ++ pk.sfRoot.val ++ p.bytes ++ f
  let outer := pre ++ (sha256 inner).val ++ p.bytes
  [inner,outer,grindInput pk.seed p (sha256 outer) c]

theorem digest_reuse (pk : StatefulPublicKey) (p : Position) (r r' : Node) (c c' : UInt16)
    {ctx ctx' msg msg' f g : Bytes}
    (fr : boundMessage ctx pk.slRoot msg = .ok f) (gr : boundMessage ctx' pk.slRoot msg' = .ok g)
    (diff : (ctx,msg,r,c) ≠ (ctx',msg',r',c'))
    (eq : grindHash sha256 pk.seed p (messageHash sha256 r pk.seed pk.sfRoot p f) c =
      grindHash sha256 pk.seed p (messageHash sha256 r' pk.seed pk.sfRoot p g) c') :
    ∃ a ∈ digestInputs pk p r c f, ∃ b ∈ digestInputs pk p r' c' g, Collision a b := by
  let i := r.val ++ pk.seed.val ++ pk.sfRoot.val ++ p.bytes ++ f
  let i' := r'.val ++ pk.seed.val ++ pk.sfRoot.val ++ p.bytes ++ g
  let o := r.val ++ pk.seed.val ++ (sha256 i).val ++ p.bytes
  let o' := r'.val ++ pk.seed.val ++ (sha256 i').val ++ p.bytes
  let a := grindInput pk.seed p (sha256 o) c
  let b := grindInput pk.seed p (sha256 o') c'
  change Hash16 a = Hash16 b at eq
  change ∃ u ∈ [i,o,a], ∃ v ∈ [i',o',b], Collision u v
  by_cases ne : a = b
  case neg => exact ⟨a,by simp,b,by simp,ne,eq⟩
  change grindInput .. = grindInput .. at ne
  unfold grindInput at ne
  obtain ⟨pre,ctr⟩ := List.append_inj' ne (by rfl)
  have ho : sha256 o = sha256 o' := Subtype.ext (List.append_cancel_left (List.append_cancel_right pre))
  by_cases eo : o = o'
  case neg => exact ⟨o,by simp,o',by simp,eo,congrArg truncate16 ho⟩
  have prefixes := List.append_inj' (List.append_cancel_right eo) ((sha256 i).property.trans (sha256 i').property.symm)
  have hr : r = r' := Subtype.ext (List.append_cancel_right prefixes.1)
  have hi : sha256 i = sha256 i' := Subtype.ext prefixes.2
  by_cases ei : i = i'
  case neg => exact ⟨i,by simp,i',by simp,ei,congrArg truncate16 hi⟩
  subst r'
  have same : f = g := List.append_cancel_left ei
  obtain ⟨hc,_,hm⟩ := frame_injective (same ▸ fr) gr
  simp [← UInt8.toNat_inj,Nat.shiftRight_eq_div_pow] at ctr
  have := c.toNat_lt
  have := c'.toNat_lt
  have hctr := UInt16.toNat_inj.mp (show c.toNat = c'.toNat by omega)
  exact False.elim (diff (by simp [hc,hm,hctr]))

end Shrincs.Binding
