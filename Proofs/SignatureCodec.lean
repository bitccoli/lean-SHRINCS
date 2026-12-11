import Scheme.SignatureCodec
import Proofs.StatefulCodec

namespace Shrincs

theorem sized_read {n b x} (h : (sized n b).toOption = some x) : x.val = b := by
  unfold sized at h
  split at h <;> cases h
  rfl

theorem readNodes_sound {bs : Bytes} {n : Nat} {xs : List Node} (h : readNodes bs n = some xs) :
    xs.length = n ∧ xs.flatMap Subtype.val = bs := by
  induction n generalizing bs xs with
  | zero =>
    simp only [readNodes] at h
    split at h <;> cases h
    simp_all
  | succ n ih =>
    simp only [readNodes, Option.bind_eq_bind] at h
    cases hn : (sized 16 (bs.take 16)).toOption with
    | none => simp [hn] at h
    | some v =>
      cases hr : readNodes (bs.drop 16) n with
      | none => simp [hn, hr] at h
      | some vs =>
        simp [hn, hr] at h
        subst xs
        obtain ⟨hl, he⟩ := ih hr
        simp [hl, he, sized_read hn, List.take_append_drop]

private theorem readFixed_written {n} (xs : Stateless.SizedNodes n) :
    readFixedNodes (xs.val.flatMap Subtype.val) n = some xs := by
  obtain ⟨vs, rfl⟩ := xs
  simp only [readFixedNodes, read_written_nodes]
  simp

private theorem readFixed_sound {b n xs} (h : readFixedNodes b n = some xs) :
    xs.val.flatMap Subtype.val = b := by
  unfold readFixedNodes at h
  cases hr : readNodes b n with
  | none => simp [hr] at h
  | some vs =>
    obtain ⟨hl, he⟩ := readNodes_sound hr
    simp [hr, hl] at h
    subst xs
    exact he

theorem parse_stateless_written (s : Stateless.Signature) :
    parseStatelessBody (s.r.val ++ (s.fors.val.flatMap Subtype.val ++ s.ht.val.flatMap Subtype.val)) =
      some s := by
  have lf : (s.fors.val.flatMap Subtype.val).length = 2240 := by rw [nodes_length, s.fors.property]
  have lh : (s.ht.val.flatMap Subtype.val).length = 3520 := by rw [nodes_length, s.ht.property]
  simp only [parseStatelessBody, List.length_append, lf, lh, List.splitAt_eq,
    List.take_left' s.r.property, List.drop_left' s.r.property, List.take_left' lf, List.drop_left' lf,
    sized, s.r.property, ↓reduceDIte, readFixed_written]
  rfl

theorem stateless_bytes_parsed {b s} (h : parseStatelessBody b = some s) : s.bytes = 255 :: b := by
  simp only [parseStatelessBody, List.splitAt_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, r, hr, fs, hf, ht, hh, he⟩ := h
  cases he
  simp only [Stateless.Signature.bytes, sized_read hr, readFixed_sound hf, readFixed_sound hh,
    List.take_append_drop]

private theorem beBytes_reverse (xs : Bytes) :
    let b := xs.reverse
    fromBytes b < 256^b.length ∧ beBytes b.length (fromBytes b) = b := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    let b := xs.reverse
    change fromBytes b < 256^b.length ∧ beBytes b.length (fromBytes b) = b at ih
    simp only [List.reverse_cons, List.length_append, List.length_singleton]
    change fromBytes (b ++ [x]) < 256^(b.length+1) ∧
      beBytes (b.length+1) (fromBytes (b ++ [x])) = b ++ [x]
    have read : fromBytes (b ++ [x]) = fromBytes b * 256 + x.toNat := by
      simp [fromBytes, List.foldl_append]
    have byteBound := x.toNat_lt
    rw [read, Nat.pow_succ, beBytes, show (fromBytes b*256+x.toNat)/256 = fromBytes b by omega, ih.2]
    have last : (fromBytes b*256+x.toNat).toUInt8 = x := by
      apply UInt8.toNat_inj.mp
      change (fromBytes b*256+x.toNat) % 256 = x.toNat
      omega
    rw [last]
    exact ⟨by omega, rfl⟩

private theorem beBytes_read (b : Bytes) :
    fromBytes b < 256^b.length ∧ beBytes b.length (fromBytes b) = b := by
  simpa using beBytes_reverse b.reverse

private theorem guard_success {p : Prop} [Decidable p] {x : Unit}
    (h : (guard p : Option Unit) = some x) : p := by
  by_cases hn : p
  · exact hn
  · simp [guard, hn] at h

theorem stateful_bytes_parsed {height : UInt8} {body : Bytes} {s : StatefulSignature}
    (parsed : parseStateful (height :: body) = some s) :
    s.WellFormed ∧ s.bytes = height :: body := by
  let d := Params.fxmssHeight - height.toNat
  let w := (min d Params.indexBits + 7) / 8
  let rest := body.drop 16
  let ib := rest.take w
  let opening := rest.drop w
  let cb := opening.take 2
  simp only [parseStateful, List.splitAt_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨_, hd, _, hl, r, hr, _, hi, vs, hv, path, hp, he⟩ := parsed
  cases he
  have depth : 0 < d := guard_success hd
  have len : body.length = 16 + w + 2 + Params.chainBytes + 16*d := beq_iff_eq.mp (guard_success hl)
  have li : ib.length = w := by simp [ib, rest, List.length_take, len]; omega
  have lc : cb.length = 2 := by simp [cb, opening, rest, len, List.length_take]; omega
  have wi : w ≤ 8 := by dsimp [w, Params.indexBits]; omega
  obtain ⟨bound, ri⟩ := beBytes_read ib
  rw [li] at bound ri
  have bound64 : fromBytes ib < 2^64 :=
    Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide : 0 < 256) wi)
  have ti : (fromBytes ib).toUInt64.toNat = fromBytes ib := Nat.mod_eq_of_lt bound64
  obtain ⟨bc, rc⟩ := beBytes_read cb
  rw [lc] at bc rc
  have tc : (fromBytes cb).toUInt16.toNat = fromBytes cb := Nat.mod_eq_of_lt bc
  obtain ⟨lv, rv⟩ := readNodes_sound hv
  obtain ⟨lp, rp⟩ := readNodes_sound hp
  constructor
  · change 0 < d ∧ (fromBytes ib).toUInt64.toNat < 2^d ∧ vs.length = _ ∧ path.length = d
    rw [ti]
    exact ⟨depth, guard_success hi, lv, lp⟩
  · simp only [StatefulSignature.bytes, List.append_assoc, List.singleton_append]
    change height :: (r.val ++ (beBytes w (fromBytes ib).toUInt64.toNat ++
      (beBytes 2 (fromBytes cb).toUInt16.toNat ++
      (vs.flatMap Subtype.val ++ path.flatMap Subtype.val)))) = _
    rw [ti, tc, ri, rc, rv, rp, sized_read hr]
    simp only [ib, cb, opening, rest, w, d, List.take_append_drop]

theorem decode_encode (s : Signature) (valid : s.WellFormed) :
    decodeSignature s.bytes = some s := by
  cases s with
  | stateless s =>
    change Signature.stateless <$> parseStatelessBody _ = _
    rw [parse_stateless_written]
    rfl
  | stateful s =>
    obtain ⟨hd, hi, hc, hp⟩ := valid
    have hne : s.position.height ≠ 255 := by
      intro e
      simp [Position.location, e] at hd
    have h := parse_written s hd hi hc hp
    change decodeSignature s.bytes = _
    unfold decodeSignature
    split
    · rename_i body eq
      have head := congrArg List.head? eq
      simp [StatefulSignature.bytes] at head
      contradiction
    · rw [h]; rfl

theorem encode_decode {wire : Bytes} {s : Signature} (h : decodeSignature wire = some s) :
    s.WellFormed ∧ s.bytes = wire := by
  cases wire with
  | nil => cases h
  | cons ht b =>
    by_cases tag : ht = 255
    · subst ht
      obtain ⟨sig, parsed, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨True.intro, stateless_bytes_parsed parsed⟩
    · have dispatch : decodeSignature (ht :: b) = Signature.stateful <$> parseStateful (ht :: b) := by
        unfold decodeSignature
        split <;> simp_all
      rw [dispatch] at h
      obtain ⟨sig, parsed, rfl⟩ := Option.map_eq_some_iff.mp h
      exact stateful_bytes_parsed parsed

end Shrincs
