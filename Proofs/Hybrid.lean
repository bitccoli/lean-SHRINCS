import Scheme.Hybrid
import Proofs.SignatureCodec
import Proofs.StatefulCorrectness
import Proofs.Stateless

namespace Shrincs

variable [HashSemantics]

omit [HashSemantics] in
theorem cross_path_framing (pk : StatefulPublicKey) (ctx msg : Bytes)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ Params.maxMessageBytes) :
    boundMessage ctx pk.slRoot msg = .ok ([0, ctx.length.toUInt8] ++ ctx ++ pk.slRoot.val ++ msg) ∧
    boundMessage ctx pk.sfRoot msg = .ok ([0, ctx.length.toUInt8] ++ ctx ++ pk.sfRoot.val ++ msg) := by
  simp [boundMessage, Nat.not_lt.mpr hc, Nat.not_lt.mpr hm]

def StatefulSecretKey.Consistent (k : StatefulSecretKey) : Prop :=
  k.treeRoot = k.publicKey.sfRoot ∧ Stateless.root k.publicKey.seed k.skSeed = k.publicKey.slRoot

theorem generateKey_consistent (sk prf seed : Node) (layout : Layout) :
    (generateKey sk prf seed layout).Consistent := ⟨rfl, rfl⟩

omit [HashSemantics] in
private theorem layout_parse_tag (l : Layout) :
    Layout.parse l.shape.tag l.depth.toUInt8 = some l := by
  obtain ⟨shape, d, pos, bound⟩ := l
  have small : d < 256 := by cases shape <;> simp_all <;> omega
  cases shape <;> simp_all [Layout.parse, TreeShape.tag, Nat.mod_eq_of_lt small] <;> exact bound

omit [HashSemantics] in
theorem parse_secretKey (k : StatefulSecretKey) : StatefulSecretKey.parse k.bytes = .ok k := by
  let a := k.skSeed.val ++ k.skPrf.val
  let b := k.publicKey.seed.val ++ k.publicKey.slRoot.val
  let structureBytes := [k.layout.shape.tag, k.layout.depth.toUInt8]
  let c := structureBytes ++ k.publicKey.sfRoot.val
  have la : a.length = 32 := by simp [a, k.skSeed.property, k.skPrf.property]
  have lb : b.length = 32 := by simp [b, k.publicKey.seed.property, k.publicKey.slRoot.property]
  have lc : c.length = 18 := by simp [c, structureBytes, k.publicKey.sfRoot.property]
  have lab : (a ++ b).length = 64 := by simp [la, lb]
  have header : ((a ++ b) ++ structureBytes).length = 66 := by simp [la, lb, structureBytes]
  have wire : k.bytes = a ++ (b ++ c) := by simp only [StatefulSecretKey.bytes, a, b, c, structureBytes, List.append_assoc]
  have len : k.bytes.length = 82 := by simp [wire, la, lb, lc]
  have sk : k.bytes.take 16 = k.skSeed.val := by
    rw [wire]; simp only [a, List.append_assoc, List.take_left' k.skSeed.property]
  have prf : (k.bytes.drop 16).take 16 = k.skPrf.val := by
    rw [wire]; simp only [a, List.append_assoc, List.drop_left' k.skSeed.property, List.take_left' k.skPrf.property]
  have publicBytes : (k.bytes.drop 32).take 32 ++ k.bytes.drop 66 = k.publicKey.bytes := by
    rw [wire, List.drop_left' la, List.take_left' lb]
    simp only [c, ← List.append_assoc, List.drop_left' header]
    rfl
  have get (i : Nat) (hi : i < 82) (lo : 64 ≤ i) :
      k.bytes[i]'(by omega) = c[i-64]'(by omega) := by
    simp only [wire, ← List.append_assoc, List.getElem_append_right (by omega : (a++b).length ≤ i), lab]
  have tag := get 64 (by decide) (by decide)
  have dep := get 65 (by decide) (by decide)
  change k.bytes[64] = k.layout.shape.tag at tag
  change k.bytes[65] = k.layout.depth.toUInt8 at dep
  simp only [StatefulSecretKey.parse, sized, len, sk, prf, k.skSeed.property,
    k.skPrf.property, ↓reduceDIte, bind, Except.bind, tag, dep, layout_parse_tag,
    publicBytes, parse_publicKey]
  rfl

theorem importKey_consistent {wire k} (h : importKey wire = .ok k) :
    StatefulSecretKey.parse wire = .ok k ∧ k.Consistent := by
  cases parsed : StatefulSecretKey.parse wire with
  | error e => simp [importKey, parsed, bind, Except.bind] at h
  | ok key =>
    simp only [importKey, parsed, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i valid
      cases h
      simp at valid
      exact ⟨rfl, Subtype.ext valid.1, Subtype.ext valid.2⟩

/-- Validating the serialized secret key from keygen recovers exactly its
    accompanying public key. This is the keygen/import-key CLI contract. -/
theorem keygen_imports {entropy layout sk pk}
    (generated : keygen entropy layout = .ok (sk,pk)) :
    (importKey sk).map (·.publicKey.bytes) = .ok pk := by
  simp only [keygen,bind,Except.bind] at generated
  repeat (split at generated <;> first | contradiction | skip)
  cases generated
  have use (k : StatefulSecretKey) (consistent : k.Consistent) :
      (importKey k.bytes).map (·.publicKey.bytes) = .ok k.publicKey.bytes := by
    simp [importKey,parse_secretKey,bind,Except.bind,consistent.1,consistent.2,Except.map]
    rfl
  exact use _ (generateKey_consistent ..)

theorem stateful_dispatch {msg sig ctx : Bytes} (pk : StatefulPublicKey)
    (h : verifyStateful msg sig ctx pk.bytes = true) : verify msg sig ctx pk.bytes = true := by
  unfold verify
  split
  · rename_i body
    have invalid : parseStateful (255 :: body) = none := by
      simp [parseStateful, Params.fxmssHeight, guard]
    by_cases hc : ctx.length > 255 <;>
      simp [verifyStateful, verifyStatefulWith, hc, parse_publicKey, invalid] at h
  · exact h

theorem stateless_dispatch (msg ctx framed : Bytes) (k : StatefulSecretKey) (rand : Option Node)
    (frame : boundMessage ctx k.publicKey.sfRoot msg = .ok framed)
    (valid : Stateless.root k.publicKey.seed k.skSeed = k.publicKey.slRoot) :
    verify msg (Stateless.sign k framed rand).bytes ctx k.publicKey.bytes = true := by
  let s := Stateless.sign k framed rand
  change verify msg s.bytes ctx k.publicKey.bytes = true
  simp only [Stateless.Signature.bytes, verify, parse_publicKey, frame, parse_stateless_written]
  exact Stateless.sign_correct k framed rand valid

/-- Either successful signing path verifies under the public key in a consistent secret key. -/
theorem sign_verifies (msg ctx wire sig : Bytes) (counter : Option UInt64) (rand : Option Node)
    (k : StatefulSecretKey) (parsed : StatefulSecretKey.parse wire = .ok k)
    (valid : k.Consistent) (signed : sign msg ctx wire counter rand = .ok sig) :
    verify msg sig ctx k.publicKey.bytes = true := by
  by_cases hc : ctx.length > 255
  · simp [sign, hc, bind, Except.bind, throw] at signed
  · simp only [sign, hc, ↓reduceIte, bind, Except.bind, parsed] at signed
    cases hs : counter.filter (fun q => (k.layout.select q.toNat).isSome) with
    | some q =>
      rw [hs] at signed
      exact stateful_dispatch k.publicKey (signStateful_verifies k _ _ _ q valid.1 signed)
    | none =>
      rw [hs] at signed
      cases frame : boundMessage ctx k.publicKey.sfRoot msg with
      | error e => simp [frame] at signed
      | ok framed =>
        simp only [frame, pure, Except.pure, Except.ok.injEq] at signed
        rw [← signed]
        exact stateless_dispatch msg ctx framed k rand frame valid.2

theorem sign_imported_verifies {msg ctx wire sig counter rand k}
    (imported : importKey wire = .ok k) (signed : sign msg ctx wire counter rand = .ok sig) :
    verify msg sig ctx k.publicKey.bytes = true := by
  obtain ⟨parsed, valid⟩ := importKey_consistent imported
  exact sign_verifies _ _ _ _ _ _ _ parsed valid signed

/-- End-to-end byte correctness with the actual keypair returned by key generation. -/
theorem keygen_sign_verifies {entropy layout sk pk msg ctx sig counter rand}
    (generated : keygen entropy layout = .ok (sk, pk))
    (signed : sign msg ctx sk counter rand = .ok sig) :
    verify msg sig ctx pk = true := by
  simp only [keygen, bind, Except.bind] at generated
  repeat (split at generated <;> first | contradiction | skip)
  cases generated
  exact sign_verifies _ _ _ _ _ _ _ (parse_secretKey _) (generateKey_consistent ..) signed

end Shrincs
