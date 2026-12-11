import Scheme.StatefulSign

namespace Shrincs

@[simp] theorem beBytes_length (width n : Nat) : (beBytes width n).length = width := by
  induction width generalizing n <;> simp [beBytes, *]

theorem from_beBytes (w n : Nat) (h : n < 256^w) : fromBytes (beBytes w n) = n := by
  induction w generalizing n with
  | zero => simp at h; subst n; rfl
  | succ w ih =>
    rw [Nat.pow_succ] at h
    have hd : n / 256 < 256^w := by omega
    unfold beBytes fromBytes
    rw [List.foldl_append]
    change fromBytes (beBytes w (n / 256)) * 256 + n.toUInt8.toNat = n
    rw [ih _ hd]
    change n / 256 * 256 + n % 256 = n
    omega

theorem read_written_nodes (xs : List Node) :
    readNodes (xs.flatMap Subtype.val) xs.length = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_cons, readNodes, List.take_left' x.property,
      List.drop_left' x.property, sized, x.property, ↓reduceDIte, Except.toOption,
      ih]
    rfl

theorem parse_publicKey (key : StatefulPublicKey) :
    StatefulPublicKey.parse key.bytes = some key := by
  simp only [StatefulPublicKey.parse, StatefulPublicKey.bytes, List.append_assoc,
    List.take_left' key.seed.property, List.drop_left' key.seed.property,
    List.take_left' key.slRoot.property]
  have h : (key.seed.val ++ key.slRoot.val).length = 32 := by simp [key.seed.property, key.slRoot.property]
  simp only [← List.append_assoc, List.drop_left' h, sized, key.seed.property, key.slRoot.property,
    key.sfRoot.property, ↓reduceDIte]
  rfl

theorem parse_written (s : StatefulSignature)
    (hd : 0 < s.position.location.depth) (hi : s.position.index.toNat < 2^s.position.location.depth)
    (chains : s.chains.length = 32) (path : s.path.length = s.position.location.depth) :
    parseStateful s.bytes = some s := by
  let d := s.position.location.depth
  change 0 < d at hd
  change s.position.index.toNat < 2^d at hi
  change s.path.length = d at path
  let w := (min d Params.indexBits + 7) / 8
  let idx := beBytes w s.position.index.toNat
  let ctr := beBytes 2 s.counter.toNat
  let vals := s.chains.flatMap Subtype.val
  let auth := s.path.flatMap Subtype.val
  have li : idx.length = w := beBytes_length ..
  have lc : ctr.length = 2 := beBytes_length ..
  have lv : vals.length = Params.chainBytes := by rw [nodes_length, chains]; rfl
  have la : auth.length = 16*d := by rw [nodes_length, path]; omega
  have bound : s.position.index.toNat < 256^w := by
    have hm : s.position.index.toNat < 2^(min d 64) := by
      cases Nat.le_total d 64 with
      | inl h => simpa [Nat.min_eq_left h] using hi
      | inr h => simpa [Nat.min_eq_right h] using s.position.index.toNat_lt
    have hw : min d 64 ≤ 8*w := by dsimp [w, Params.indexBits]; omega
    exact Nat.lt_of_lt_of_le hm (by
      rw [show 256^w = 2^(8*w) by rw [Nat.pow_mul]]
      exact Nat.pow_le_pow_right (by decide) hw)
  have ri : fromBytes idx = s.position.index.toNat := from_beBytes _ _ bound
  have rc : fromBytes ctr = s.counter.toNat := from_beBytes _ _ s.counter.toNat_lt
  simp only [StatefulSignature.bytes, List.append_assoc, List.singleton_append]
  change (parseStateful (s.position.height :: (s.randomizer.val ++ (idx ++ (ctr ++ (vals ++ auth)))))) = some s
  have body : (s.randomizer.val ++ (idx ++ (ctr ++ (vals ++ auth)))).length =
      16 + w + 2 + Params.chainBytes + 16*d := by simp [List.length_append, s.randomizer.property, li, lc, lv, la]; omega
  simp only [parseStateful, show Params.fxmssHeight - s.position.height.toNat = d from rfl,
    show (min d Params.indexBits + 7) / 8 = w from rfl]
  have rvals : readNodes vals Params.chainCount = some s.chains := by
    change readNodes vals 32 = _; rw [← chains]; exact read_written_nodes _
  have rauth : readNodes auth d = some s.path := by rw [← path]; exact read_written_nodes _
  simp only [hd, body, beq_self_eq_true, List.take_left' s.randomizer.property,
    List.drop_left' s.randomizer.property, sized, s.randomizer.property, ↓reduceDIte,
    List.splitAt_eq, List.take_left' li, List.drop_left' li, List.take_left' lc,
    List.drop_left' lc, List.take_left' lv, List.drop_left' lv, ri, rc, hi, rvals, rauth]
  simp [guard]
  rfl

end Shrincs
