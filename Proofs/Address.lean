import Scheme.Address

namespace Shrincs

private theorem word32_inj (x y : UInt32)
    (h : LeanSVM.Sha256.u32ToBeBytes x = LeanSVM.Sha256.u32ToBeBytes y) : x = y := by
  simp [LeanSVM.Sha256.u32ToBeBytes] at h
  simp [← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow] at h
  have := x.toNat_lt
  have := y.toNat_lt
  apply UInt32.toNat_inj.mp
  omega

private theorem position_inj (p q : Position) (h : p.bytes = q.bytes) : p = q := by
  cases p with | mk ph pi =>
    cases q with | mk qh qi =>
      simp [Position.bytes, LeanSVM.Sha256.u64ToBeBytes] at h
      obtain ⟨rfl, h⟩ := h
      simp [← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow] at h
      have := pi.toNat_lt
      have := qi.toNat_lt
      congr 1
      apply UInt64.toNat_inj.mp
      omega

private theorem pack_inj {p q : Position} {f g : AddressFields}
    (h : packAddress p f = packAddress q g) : p = q ∧ f = g := by
  unfold packAddress at h
  obtain ⟨h, h3⟩ := List.append_inj' h (by rfl)
  obtain ⟨h, h2⟩ := List.append_inj' h (by rfl)
  obtain ⟨h, h1⟩ := List.append_inj' h (by rfl)
  obtain ⟨h, ht⟩ := List.append_inj' h (by rfl)
  have e1 := word32_inj _ _ h1
  have e2 := word32_inj _ _ h2
  have e3 := word32_inj _ _ h3
  exact ⟨position_inj _ _ h, by cases f; cases g; simp_all⟩

theorem statefulAddress_injective {p q : Position} {r s : StatefulRole}
    (h : addressBytes p r = addressBytes q s) : p = q ∧ r = s := by
  obtain ⟨hp, hr⟩ := pack_inj h
  refine ⟨hp, ?_⟩
  cases r <;> cases s <;> simp_all [StatefulRole.fields]
  rename_i a b c x y z
  have h1 := congrArg UInt32.toNat hr.1
  simp at h1
  have := a.toNat_lt
  have := b.toNat_lt
  have := x.toNat_lt
  have := y.toNat_lt
  simp only [← UInt8.toNat_inj]
  omega

theorem statelessAddress_injective {p q : Position} {r s : StatelessRole}
    (h : statelessAddressBytes p r = statelessAddressBytes q s) : p = q ∧ r = s := by
  obtain ⟨hp, hr⟩ := pack_inj h
  refine ⟨hp, ?_⟩
  cases r <;> cases s <;> simp_all [StatelessRole.fields]

theorem address_domains_disjoint (p q : Position) (r : StatefulRole) (s : StatelessRole) :
    addressBytes p r ≠ statelessAddressBytes q s := by
  intro h
  have tags := congrArg AddressFields.tag (pack_inj h).2
  cases r <;> cases s <;> simp [StatefulRole.fields, StatelessRole.fields] at tags

end Shrincs
