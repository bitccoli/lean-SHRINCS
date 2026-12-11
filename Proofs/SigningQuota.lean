import Proofs.AuditedGame
import Proofs.AdaptiveForest
import Proofs.OracleRefinement

namespace Shrincs.Security
variable [HashSemantics]

def donors (pk : StatefulPublicKey) (t : Transcript) :=
  (records pk t).filter fun r => r.opening.challenge.isRight

omit [HashSemantics] in
theorem reserved_select {k : Layout} {w w' r} (h : Wallet.reserve k w = (w',some r)) :
    k.select r.counter.toNat = some r.leaf := by
  cases w with
  | sealed => cases h
  | ready q =>
    simp only [Wallet.reserve] at h
    split at h <;> cases h; assumption

private theorem sf_tag {k : StatefulSecretKey} {p : Location} {f wire}
    (pos : 0 < p.depth) (sig : Oracle.sfSign evalHash k p f = .ok wire) :
    wire.head? ≠ some 255 := by
  simp only [Oracle.sfSign,Shared.id_bind,Shared.id_map,Shared.id_pure] at sig
  split at sig <;> try contradiction
  split at sig <;> try contradiction
  cases sig
  change some p.position.height ≠ some 255
  intro h
  have eq := congrArg UInt8.toNat (Option.some.inj h)
  change (255-p.depth)%256 = 255 at eq
  omega

private theorem reserved_tag {k : StatefulSecretKey} {ctx msg rand q p wire}
    (selected : k.layout.select q.toNat = some p)
    (sig : Shrincs.sign msg ctx k.bytes (some q) rand = .ok wire) : wire.head? ≠ some 255 := by
  rw [← Oracle.sign_sha256] at sig
  simp only [Oracle.sign,Option.bind_some,selected] at sig
  split at sig <;> try contradiction
  split at sig <;> try contradiction
  exact sf_tag (k.layout.select_bounds selected).1 sig

private theorem head_of_donor {pk x o} (h : checked pk x = some o) (right : o.challenge.isRight) :
    x.signature.head? = some 255 := by
  have op := (Option.filter_eq_some_iff.mp h).1
  cases dec : decodeSignature x.signature with
  | none => simp [opening,dec] at op
  | some sig =>
    cases sig with
    | stateful s =>
      simp only [opening,dec,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at op
      obtain ⟨_,_,_,_,_,_,eq⟩ := op
      cases eq; contradiction
    | stateless s =>
      unfold decodeSignature at dec
      split at dec
      · rename_i body eq; simp [eq]
      · cases t : parseStateful x.signature <;> simp_all

private theorem donors_cons (pk t x) :
    (donors pk {t with issued := x::t.issued}).length ≤ (donors pk t).length +
      (x.signature.head? == some 255).toNat := by
  simp only [donors,records,List.filterMap_cons]
  cases eq : checked pk x with
  | none => simp
  | some o =>
    cases hr : o.challenge.isRight <;> simp [hr]
    simp [head_of_donor eq hr]

theorem run_donors {k b fuel t a final x}
    (h : run k b fuel t a = some (final,x)) (ht : (donors k.publicKey t).length ≤ t.stateless) :
    (donors k.publicKey final).length ≤ final.stateless := by
  induction fuel generalizing t a with
  | zero => cases h
  | succ n ih =>
    cases a with
    | finish => cases h; exact ht
    | hash bs next =>
      simp only [run] at h
      split at h
      · exact ih h ht
      · cases h
    | sign req next =>
      simp only [run] at h
      generalize er : (if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)) = res at h
      obtain ⟨w,slot⟩ := res
      split at h
      · cases h
      · apply ih h
        split
        · exact Nat.le_trans ht (Nat.le_add_right ..)
        · rename_i wire hs
          have bd := donors_cons k.publicKey t (Triple.mk req.context req.message wire)
          change (donors k.publicKey {t with issued := _}).length ≤ _ at bd ⊢
          cases slot with
          | none =>
            change _ ≤ t.stateless+1
            have le : (wire.head? == some 255).toNat ≤ 1 := by cases (wire.head? == some 255) <;> decide
            exact Nat.le_trans bd (Nat.add_le_add ht le)
          | some r =>
            have selected : k.layout.select r.counter.toNat = some r.leaf := by
              split at er
              · exact reserved_select er
              · cases er
            have tag := reserved_tag selected hs
            have zero : (wire.head? == some 255) = false := beq_eq_false_iff_ne.mpr tag
            change _ ≤ _ + (wire.head? == some 255).toNat at bd
            rw [zero] at bd
            exact Nat.le_trans bd ht

theorem unique_donor {pk t} (one : (donors pk t).length ≤ 1) :
    ∀ a ∈ records pk t, ∀ b ∈ records pk t, ∀ as bs,
      a.opening.challenge = .inr as → b.opening.challenge = .inr bs → a = b := by
  intro a ha b hb as bs ca cb
  have ma : a ∈ donors pk t := List.mem_filter.mpr ⟨ha,by simp [ca]⟩
  have mb : b ∈ donors pk t := List.mem_filter.mpr ⟨hb,by simp [cb]⟩
  generalize donors pk t = ds at ma mb one
  cases ds with
  | nil => cases ma
  | cons d ds =>
    obtain rfl : ds = [] := List.length_eq_zero_iff.mp (by change ds.length+1 ≤ 1 at one; omega)
    simp_all

end Shrincs.Security
