import Scheme.BitcoinWallet
import Proofs.Hybrid
import Proofs.LeafSelection

namespace Shrincs.BitcoinWallet

theorem wire_verdict (msg sig ctx pk : ByteArray) :
    verify msg sig ctx pk = Shrincs.verify msg.data.toList sig.data.toList ctx.data.toList pk.data.toList := rfl

/-- The increment of this request changes the hardware value from mark to
    mark+1. Reads can straddle other requests, power failures or backups. -/
theorem ticket_mark {before mark after q} (first : before ≤ mark) (last : mark+1 ≤ after)
    (ok : ticket before after = some q) : q.toNat = mark := by
  unfold ticket at ok
  split at ok
  · rename_i h
    cases ok
    simp only [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (show before < 2^64 by omega)]
    omega
  · contradiction

/-- Two different committed hardware increments cannot authorize the same
    physical leaf, even when the clients read overlapping intervals. -/
theorem distinct_commits {l : Layout} {b₁ a₁ b₂ a₂ i j u v p r}
    (ordered : i < j) (hb₁ : b₁ ≤ i) (ha₁ : i+1 ≤ a₁) (hb₂ : b₂ ≤ j) (ha₂ : j+1 ≤ a₂)
    (first : ticket b₁ a₁ = some u) (second : ticket b₂ a₂ = some v)
    (su : l.select u.toNat = some p) (sv : l.select v.toNat = some r) : p.position ≠ r.position := by
  intro eq
  have := Layout.selected_position_unique su sv eq
  have := ticket_mark hb₁ ha₁ first
  have := ticket_mark hb₂ ha₂ second
  omega

/-- A usable hardware ticket selects the identical reservation and leaf in
    the durable wallet model, and runs the pinned combined API's stateful arm. -/
theorem committed_refines {before after q wire k loc} (msg ctx : Bytes) (rand : Option Node)
    (receipt : ticket before after = some q) (parsed : StatefulSecretKey.parse wire = .ok k)
    (usable : k.layout.select q.toNat = some loc) (valid : ctx.length ≤ 255) :
    Wallet.reserve k.layout (.ready q) = (Wallet.advance k.layout q,some ⟨q,loc⟩) ∧
      signCommitted msg ctx wire before after = Shrincs.sign msg ctx wire (some q) rand := by
  constructor
  · simp [Wallet.reserve,usable]
  · simp [signCommitted,receipt,parsed,Shrincs.sign,Nat.not_lt_of_ge valid,usable,Option.filter,bind,Except.bind]

theorem committed_verifies {msg ctx wire b a sig k}
    (key : importKey wire = .ok k) (signed : signCommitted msg ctx wire b a = .ok sig) :
    Shrincs.verify msg sig ctx k.publicKey.bytes = true := by
  obtain ⟨parsed,valid⟩ := importKey_consistent key
  cases h : ticket b a with
  | none => simp [signCommitted,h,throw] at signed
  | some q =>
    have hs : signStateful msg ctx k q = .ok sig := by
      simpa [signCommitted,h,parsed,bind,Except.bind] using signed
    exact stateful_dispatch _ (signStateful_verifies k msg ctx sig q valid.1 hs)

end Shrincs.BitcoinWallet
