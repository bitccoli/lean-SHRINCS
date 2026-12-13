import Proofs.DrawSignerCoupling
import Proofs.SeedSwap
import Proofs.DigestSpace
import Proofs.SeedFiberCoupling

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay DigestSpace

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512
attribute [local irreducible] domain

/-! ### 1. BadDraw exclusion list (128-bit truncation collision & constant targets) -/

private def constNode (b : UInt8) : Node :=
  ⟨List.replicate 16 b, by simp⟩

private def xorNode (v : Node) (mask : UInt8) : Node :=
  ⟨v.val.map (· ^^^ mask), by simp [v.property]⟩

/-- Finite list of forbidden 16-byte `truncate16` targets for a resampled draw:
    all other tape draws `rest`, the three secret/public seed words, the two
    HMAC-masked `skPrf` prefixes, and the five constant pad words. -/
def badDrawTargets (e : Fin (2^384)) (rest : List Digest) : List Node :=
  let w := splitSeed e
  let sk := seedNode w.1
  let prf := seedNode w.2.1
  let pub := seedNode w.2.2
  rest.map truncate16 ++
    [sk, prf, pub, xorNode prf 0x36, xorNode prf 0x5c,
     constNode 0, constNode 54, constNode 92, constNode 201, constNode 163]

/-- A draw `d` is a bad draw for `(e, rest)` if `truncate16 d` collides with
    any entry in `badDrawTargets e rest`. -/
def badDrawBool (e : Fin (2^384)) (rest : List Digest) (d : Digest) : Bool :=
  decide (truncate16 d ∈ badDrawTargets e rest)

theorem badDrawTargets_length (e : Fin (2^384)) (rest : List Digest) :
    (badDrawTargets e rest).length = rest.length + 10 := by
  simp [badDrawTargets]

theorem countP_badDraw_le (e : Fin (2^384)) (rest : List Digest) :
    domain.countP (badDrawBool e rest) ≤ (rest.length + 10) * 2^128 := by
  have h := Probability.target_count domain truncate16 (badDrawTargets e rest) (2^128) prefix_fiber
  rw [badDrawTargets_length] at h
  have heq : domain.countP (badDrawBool e rest) =
      domain.countP (fun x =>
        @decide (truncate16 x ∈ badDrawTargets e rest)
          (@List.instDecidableMemOfLawfulBEq Node instBEqOfDecidableEq _ (truncate16 x) (badDrawTargets e rest))) := by
    apply List.countP_congr
    intro x _
    simp only [badDrawBool, decide_eq_true_eq]
  rw [heq]
  exact h

theorem not_mem_rest_of_goodDraw {e : Fin (2^384)} {rest : List Digest} {d : Digest}
    (good : badDrawBool e rest d = false) :
    truncate16 d ∉ rest.map truncate16 := by
  intro hmem
  have : truncate16 d ∈ badDrawTargets e rest := by
    simp [badDrawTargets, hmem]
  simp [badDrawBool, this] at good

theorem not_digest_mem_rest_of_goodDraw {e : Fin (2^384)} {rest : List Digest} {d : Digest}
    (good : badDrawBool e rest d = false) :
    d ∉ rest := by
  intro hmem
  exact not_mem_rest_of_goodDraw good (List.mem_map_of_mem hmem)

/-! ### 2. Deterministic single-draw input substitution `swapDraw` -/

/-- Replace every 16-byte chunk equal to `old` with `new` in a byte list whose
    length is a multiple of 16. -/
def swapChunks16 (old new : Bytes) : Bytes → Bytes
  | [] => []
  | bs =>
      if bs.length < 16 then bs
      else
        let hd := bs.take 16
        let tl := bs.drop 16
        (if hd == old then new else hd) ++ swapChunks16 old new tl
termination_by bs => bs.length
decreasing_by
  simp only [List.length_drop]
  omega

theorem swapChunks16_nil (old new : Bytes) : swapChunks16 old new [] = [] := by
  simp [swapChunks16]

theorem swapChunks16_node_cons (old new : Node) (v : Node) (rest : Bytes) :
    swapChunks16 old.val new.val (v.val ++ rest) =
      (if v.val == old.val then new.val else v.val) ++ swapChunks16 old.val new.val rest := by
  have hne : v.val ++ rest ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [v.property] at this
  have hlen : ¬ (v.val ++ rest).length < 16 := by
    simp [v.property]
  have h1 : (v.val ++ rest).take 16 = v.val := by simp [v.property]
  have h2 : (v.val ++ rest).drop 16 = rest := by simp [v.property]
  cases h : v.val ++ rest with
  | nil => exact absurd h hne
  | cons b bs =>
      have heq : swapChunks16 old.val new.val (b :: bs) =
          if (b :: bs).length < 16 then b :: bs
          else (if (b :: bs).take 16 == old.val then new.val else (b :: bs).take 16) ++
            swapChunks16 old.val new.val ((b :: bs).drop 16) := by
        rw [swapChunks16]
        intro hc; cases hc
      rw [heq, ← h]
      simp only [hlen, ↓reduceIte, h1, h2]

theorem swapChunks16_flatMap (old new : Node) :
    ∀ (ns : List Node),
      swapChunks16 old.val new.val (ns.flatMap Subtype.val) =
        (ns.map fun v => if v == old then new else v).flatMap Subtype.val
  | [] => by simp [swapChunks16_nil]
  | v :: vs => by
      simp only [List.flatMap_cons, List.map_cons]
      rw [swapChunks16_node_cons old new v (vs.flatMap Subtype.val)]
      rw [swapChunks16_flatMap old new vs]
      congr 1
      by_cases hv : v = old
      · subst hv; simp
      · have hv' : v.val ≠ old.val := fun h => hv (Subtype.ext h)
        simp [hv']

theorem swapChunks16_flatMap_unchanged (old new : Node) (ns : List Node)
    (hno : old ∉ ns) :
    swapChunks16 old.val new.val (ns.flatMap Subtype.val) = ns.flatMap Subtype.val := by
  rw [swapChunks16_flatMap]
  congr 1
  induction ns with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.mem_cons, not_or] at hno
      have hne : v ≠ old := Ne.symm hno.1
      rw [List.map_cons, ih hno.2]
      have hbeq : (v == old) = false := by
        simp only [beq_eq_false_iff_ne]
        exact hne
      simp [hbeq]

/-- Deterministic single-draw byte substitution across all SHRINCS private
    input shapes. -/
def swapDraw (dL dR : Digest) (a : Bytes) : Bytes :=
  let nL := (truncate16 dL).val
  let nR := (truncate16 dR).val
  if a.length = 96 ∧ isHmacOuterPad a = true then
    a.take 64 ++ (if a.drop 64 == dL.val then dR.val else a.drop 64)
  else if a.length = 116 ∧ secretPad a = List.replicate 48 0 then
    a.take 74 ++
      (if (a.drop 74).take 32 == dL.val then dR.val else (a.drop 74).take 32) ++
      a.drop 106
  else if 86 ≤ a.length ∧ secretPad a = List.replicate 48 0 ∧ (a.length - 86) % 16 = 0 then
    a.take 86 ++ swapChunks16 nL nR (a.drop 86)
  else if 64 ≤ a.length then
    (if a.take 16 == nL then nR else a.take 16) ++
      (a.drop 16).take 16 ++
      (if (a.drop 32).take 32 == dL.val then dR.val else (a.drop 32).take 32) ++
      a.drop 64
  else a

/-! ### 3. Constructor lemmas for `swapDraw` -/

theorem secretPad_paddedSeed (seed : Node) (tail : Bytes) :
    secretPad (paddedSeed seed ++ tail) = List.replicate 48 0 := by
  simp [secretPad, paddedSeed, seed.property, List.append_assoc]

theorem isHmacOuterPad_paddedSeed (seed : Node) (tail : Bytes) :
    isHmacOuterPad (paddedSeed seed ++ tail) = false := by
  simp [isHmacOuterPad, secretPad_paddedSeed]

theorem swapDraw_addressed_nodes (dL dR : Digest) (seed : Node) (addr : Bytes)
    (haddr : addr.length = 22) (ns : List Node) :
    swapDraw dL dR (paddedSeed seed ++ addr ++ ns.flatMap Subtype.val) =
      paddedSeed seed ++ addr ++
        (ns.map fun v => if v == truncate16 dL then truncate16 dR else v).flatMap Subtype.val := by
  let a := paddedSeed seed ++ addr ++ ns.flatMap Subtype.val
  have hpreLen : (paddedSeed seed ++ addr).length = 86 := by
    simp [paddedSeed, seed.property, haddr]
  have hflatLen : (ns.flatMap Subtype.val).length = 16 * ns.length := by
    induction ns with
    | nil => simp
    | cons v vs ih =>
        simp only [List.flatMap_cons, List.length_append, v.property, ih, List.length_cons]
        omega
  have haLen : a.length = 86 + 16 * ns.length := by
    simp only [a, List.length_append, hpreLen, hflatLen]
  have hnot96 : a.length ≠ 96 := by omega
  have hnot116 : a.length ≠ 116 := by omega
  have hpad : secretPad a = List.replicate 48 0 := by
    simpa [a, List.append_assoc] using secretPad_paddedSeed seed (addr ++ ns.flatMap Subtype.val)
  have hge86 : 86 ≤ a.length := by omega
  have hmod : (a.length - 86) % 16 = 0 := by omega
  have htake : a.take 86 = paddedSeed seed ++ addr := by
    simp only [a]
    rw [List.take_append_of_le_length (by omega), ← hpreLen, List.take_length]
  have hdrop : a.drop 86 = ns.flatMap Subtype.val := by
    simp only [a]
    rw [List.drop_append_of_le_length (by omega), ← hpreLen, List.drop_length, List.nil_append]
  change swapDraw dL dR a = _
  unfold swapDraw
  simp only [hnot96, hnot116, false_and, hge86, hpad, hmod, and_self, ↓reduceIte, htake, hdrop]
  rw [swapChunks16_flatMap]

theorem swapDraw_grindInput (dL dR : Digest) (seed : Node) (pos : Position)
    (m : Digest) (j : UInt16) :
    swapDraw dL dR (grindInput seed pos m j) =
      grindInput seed pos (if m == dL then dR else m) j := by
  let pre := paddedSeed seed ++ (addressBytes pos .grind).take 10
  let suf : Bytes := [0, 0, 0, 0, 0, 0, 0, 0, (j >>> 8).toUInt8, j.toUInt8]
  have hpLen : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  have haLen : ((addressBytes pos .grind).take 10).length = 10 := by
    have : (addressBytes pos .grind).length = 22 := rfl
    simp [List.length_take, this]
  have hpreLen : pre.length = 74 := by simp [pre, hpLen, haLen]
  have hgrind : grindInput seed pos m j = pre ++ m.val ++ suf := by
    simp [grindInput, pre, suf, List.append_assoc]
  have hlen : (grindInput seed pos m j).length = 116 := by
    rw [hgrind]; simp [hpreLen, m.property, suf]
  have hpad : secretPad (grindInput seed pos m j) = List.replicate 48 0 := by
    rw [hgrind]
    simpa [pre, List.append_assoc] using secretPad_paddedSeed seed
      ((addressBytes pos .grind).take 10 ++ m.val ++ suf)
  have htake74 : (grindInput seed pos m j).take 74 = pre := by
    rw [hgrind, List.append_assoc, List.take_append_of_le_length (by omega), ← hpreLen, List.take_length]
  have hdrop74 : (grindInput seed pos m j).drop 74 = m.val ++ suf := by
    rw [hgrind, List.append_assoc, List.drop_append_of_le_length (by omega), ← hpreLen,
      List.drop_length, List.nil_append]
  have hmid : ((grindInput seed pos m j).drop 74).take 32 = m.val := by
    rw [hdrop74]; simp [m.property]
  have hdrop106 : (grindInput seed pos m j).drop 106 = suf := by
    rw [hgrind]
    have h106 : (pre ++ m.val).length = 106 := by simp [hpreLen, m.property]
    rw [List.drop_append_of_le_length (by omega), ← h106, List.drop_length, List.nil_append]
  unfold swapDraw
  simp only [hlen, hpad, and_self, ↓reduceIte, htake74, hmid, hdrop106]
  by_cases hm : m = dL
  · subst hm
    simp [grindInput, pre, suf, List.append_assoc]
  · have hm' : m.val ≠ dL.val := fun h => hm (Subtype.ext h)
    simp [hm', grindInput, pre, suf, List.append_assoc]

theorem swapDraw_hmac_outer (dL dR : Digest) (prf : Node) (padByte : UInt8)
    (hpad : padByte = 0 ∨ padByte = 255) (inner : Digest) :
    swapDraw dL dR (((prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x5c)) ++ inner.val) =
      ((prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x5c)) ++
        (if inner == dL then dR else inner).val := by
  let key := (prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x5c)
  have hkeyLen : key.length = 64 := by simp [key, prf.property]
  have hlen : (key ++ inner.val).length = 96 := by simp [hkeyLen, inner.property]
  have hout : isHmacOuterPad (key ++ inner.val) = true := by
    rcases hpad with rfl | rfl
    · simp only [isHmacOuterPad, key, sl_hmac_outer_pad]; decide
    · simp only [isHmacOuterPad, key, sf_hmac_outer_pad]; decide
  have htake : (key ++ inner.val).take 64 = key := by
    rw [List.take_append_of_le_length (by omega), ← hkeyLen, List.take_length]
  have hdrop : (key ++ inner.val).drop 64 = inner.val := by
    rw [List.drop_append_of_le_length (by omega), ← hkeyLen, List.drop_length, List.nil_append]
  change swapDraw dL dR (key ++ inner.val) = _
  unfold swapDraw
  simp only [hlen, hout, and_self, ↓reduceIte, htake, hdrop]
  by_cases hi : inner = dL
  · subst hi; simp only [beq_self_eq_true, ↓reduceIte, key]
  · have hi' : inner.val ≠ dL.val := fun h => hi (Subtype.ext h)
    simp only [beq_iff_eq, hi, hi', ↓reduceIte, key]

theorem swapDraw_hmac_inner (dL dR : Digest) (prf : Node) (padByte : UInt8)
    (hpad : padByte = 0 ∨ padByte = 255) (tail : Bytes)
    (hne1 : xorNode prf 0x36 ≠ truncate16 dL)
    (hne2 : constNode (padByte ^^^ 0x36) ≠ truncate16 dL) :
    swapDraw dL dR (((prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x36)) ++ tail) =
      ((prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x36)) ++ tail := by
  let key := (prf.val ++ List.replicate 48 padByte).map (· ^^^ 0x36)
  have hkeyLen : key.length = 64 := by simp [key, prf.property]
  have hge64 : 64 ≤ (key ++ tail).length := by simp [hkeyLen]
  have hsp : secretPad (key ++ tail) = List.replicate 48 (padByte ^^^ 0x36) := by
    rcases hpad with rfl | rfl
    · exact sl_hmac_inner_pad prf tail
    · exact sf_hmac_inner_pad prf tail
  have hnotOut : isHmacOuterPad (key ++ tail) = false := by
    rcases hpad with rfl | rfl
    · simp only [isHmacOuterPad, hsp]; decide
    · simp only [isHmacOuterPad, hsp]; decide
  have hnotZero : secretPad (key ++ tail) ≠ List.replicate 48 0 := by
    rw [hsp]; rcases hpad with rfl | rfl <;> decide
  have htake16 : (key ++ tail).take 16 = (xorNode prf 0x36).val := by
    simp [key, xorNode, List.map_append, List.append_assoc, prf.property]
  have hmid32 : ((key ++ tail).drop 32).take 32 = List.replicate 32 (padByte ^^^ 0x36) := by
    have h1 : ((key ++ tail).drop 32).take 32 = (secretPad (key ++ tail)).drop 16 := by
      simp [secretPad, List.drop_take]
    rw [h1, hsp, List.drop_replicate]
  have hneTake : (key ++ tail).take 16 ≠ (truncate16 dL).val := by
    rw [htake16]; exact fun h => hne1 (Subtype.ext h)
  have hneMid : ((key ++ tail).drop 32).take 32 ≠ dL.val := by
    intro h
    rw [hmid32] at h
    have h16 := congrArg (List.take 16) h
    have ht16 : (truncate16 dL).val = dL.val.take 16 := rfl
    simp only [List.take_replicate, ← ht16] at h16
    exact hne2 (Subtype.ext h16)
  have hrecon : (key ++ tail).take 16 ++ ((key ++ tail).drop 16).take 16 ++
      ((key ++ tail).drop 32).take 32 ++ (key ++ tail).drop 64 = key ++ tail := by
    have h1 : (key ++ tail).take 16 ++ ((key ++ tail).drop 16).take 16 = (key ++ tail).take 32 := by
      have := List.take_append_drop 16 ((key ++ tail).take 32)
      simpa [List.take_take, List.drop_take] using this
    have h2 : (key ++ tail).take 32 ++ ((key ++ tail).drop 32).take 32 = (key ++ tail).take 64 := by
      have := List.take_append_drop 32 ((key ++ tail).take 64)
      simpa [List.take_take, List.drop_take] using this
    rw [h1, h2, List.take_append_drop]
  change swapDraw dL dR (key ++ tail) = key ++ tail
  unfold swapDraw
  simp only [hnotOut, hnotZero, hge64, and_false, false_and, ↓reduceIte,
    beq_eq_false_iff_ne.mpr hneTake, beq_eq_false_iff_ne.mpr hneMid, Bool.false_eq_true, hrecon]

/-- `swapDraw` on any `r || seed || mid32 || tail` layout (`messageHash` inner/outer
    and `selection` inner/outer) when `seed ∉ [0^16, 92^16, 163^16]`. -/
theorem swapDraw_r_seed_mid (dL dR : Digest) (r seed : Node) (mid : Digest) (tail : Bytes)
    (hseed0 : seed.val ≠ List.replicate 16 0)
    (hseed92 : seed.val ≠ List.replicate 16 92)
    (hseed163 : seed.val ≠ List.replicate 16 163) :
    swapDraw dL dR (r.val ++ seed.val ++ mid.val ++ tail) =
      (if r == truncate16 dL then truncate16 dR else r).val ++
        seed.val ++ (if mid == dL then dR else mid).val ++ tail := by
  let a := r.val ++ seed.val ++ mid.val ++ tail
  have haLen : 64 ≤ a.length := by simp [a, r.property, seed.property, mid.property]; omega
  have hsp16 : (secretPad a).take 16 = seed.val := by
    simp [secretPad, a, List.append_assoc, r.property, List.take_take, seed.property]
  have hnotZero : secretPad a ≠ List.replicate 48 0 := by
    intro h; have := congrArg (List.take 16) h; rw [hsp16] at this; exact hseed0 (by simpa using this)
  have hnotOut : isHmacOuterPad a = false := by
    unfold isHmacOuterPad
    have h1 : secretPad a ≠ List.replicate 48 92 := by
      intro h; have := congrArg (List.take 16) h; rw [hsp16] at this; exact hseed92 (by simpa using this)
    have h2 : secretPad a ≠ List.replicate 48 163 := by
      intro h; have := congrArg (List.take 16) h; rw [hsp16] at this; exact hseed163 (by simpa using this)
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨h1, h2⟩
  have htake16 : a.take 16 = r.val := by
    simp [a, List.append_assoc, r.property]
  have hdrop16 : (a.drop 16).take 16 = seed.val := by
    simpa [secretPad, List.take_take] using hsp16
  have hdrop32 : (a.drop 32).take 32 = mid.val := by
    have hr32 : r.val.drop 32 = [] := List.drop_eq_nil_of_le (by rw [r.property]; omega)
    simp [a, List.append_assoc, List.drop_append, r.property, seed.property, hr32, mid.property]
  have hdrop64 : a.drop 64 = tail := by
    have hr64 : r.val.drop 64 = [] := List.drop_eq_nil_of_le (by rw [r.property]; omega)
    have hs48 : seed.val.drop 48 = [] := List.drop_eq_nil_of_le (by rw [seed.property]; omega)
    simp [a, List.append_assoc, List.drop_append, r.property, seed.property, mid.property, hr64, hs48]
  change swapDraw dL dR a = _
  unfold swapDraw
  simp only [hnotOut, hnotZero, haLen, Bool.false_eq_true, and_false, false_and, ↓reduceIte,
    htake16, hdrop16, hdrop32, hdrop64]
  have h1 : (if (r.val == (truncate16 dL).val) = true then (truncate16 dR).val else r.val) =
      (if (r == truncate16 dL) = true then truncate16 dR else r).val := by
    by_cases hr : r = truncate16 dL
    · subst hr; simp
    · have hr' : r.val ≠ (truncate16 dL).val := fun h => hr (Subtype.ext h)
      simp [beq_eq_false_iff_ne.mpr hr, beq_eq_false_iff_ne.mpr hr']
  have h2 : (if (mid.val == dL.val) = true then dR.val else mid.val) =
      (if (mid == dL) = true then dR else mid).val := by
    by_cases hm : mid = dL
    · subst hm; simp
    · have hm' : mid.val ≠ dL.val := fun h => hm (Subtype.ext h)
      simp [beq_eq_false_iff_ne.mpr hm, beq_eq_false_iff_ne.mpr hm']
  rw [h1, h2]

/-- `swapDraw` on `r || seed || root || tail` (`messageHash` inner and `selection` inner)
    when `seed ∉ [0^16, 92^16, 163^16]` and `root ≠ truncate16 dL`. -/
theorem swapDraw_r_seed_root (dL dR : Digest) (r seed root : Node) (tail : Bytes)
    (htail : 16 ≤ tail.length)
    (hseed0 : seed.val ≠ List.replicate 16 0)
    (hseed92 : seed.val ≠ List.replicate 16 92)
    (hseed163 : seed.val ≠ List.replicate 16 163)
    (hroot : root ≠ truncate16 dL) :
    swapDraw dL dR (r.val ++ seed.val ++ root.val ++ tail) =
      (if r == truncate16 dL then truncate16 dR else r).val ++
        seed.val ++ root.val ++ tail := by
  let mid : Digest := ⟨root.val ++ tail.take 16, by simp [root.property, List.length_take]; omega⟩
  have hsplit : r.val ++ seed.val ++ root.val ++ tail =
      r.val ++ seed.val ++ mid.val ++ tail.drop 16 := by
    simp only [mid, List.append_assoc]
    rw [List.take_append_drop]
  have hmidNe : mid ≠ dL := by
    intro h
    have h16 := congrArg (fun d : Digest => d.val.take 16) h
    have hm16 : mid.val.take 16 = root.val := by
      simp [mid, root.property]
    rw [hm16] at h16
    exact hroot (Subtype.ext h16)
  rw [hsplit, swapDraw_r_seed_mid dL dR r seed mid (tail.drop 16) hseed0 hseed92 hseed163]
  simp only [beq_eq_false_iff_ne.mpr hmidNe, Bool.false_eq_true, ↓reduceIte, mid, List.append_assoc,
    List.take_append_drop]

/-! ### 4. Closure invariant `DrawClosed` implying `DrawQueryStep` -/

/-- Three-clause closure invariant paired with `DrawSignInv`:
    1. Every pair `(bL, bR) ∈ pairs` is a mutual `swapDraw` image.
    2. Every `x ∈ forbidden` is either `a₀` or an endpoint of some pair in `pairs`.
    3. Every cached private-first input whose `swapDraw` moves it is already recorded in `pairs`. -/
structure DrawClosed (a₀ : Bytes) (dL dR : Digest)
    (forbidden : List Bytes) (pairs : List (Bytes × Bytes))
    (sL sR : Table) (pastL pastR : Trace) : Prop where
  pairsSwap : ∀ bL bR, (bL, bR) ∈ pairs →
    bR = swapDraw dL dR bL ∧ bL = swapDraw dR dL bR
  forbiddenSub : ∀ x ∈ forbidden,
    x = a₀ ∨ ∃ bL bR, (bL, bR) ∈ pairs ∧ (x = bL ∨ x = bR)
  cachedLeft : ∀ c,
    sL.answers.lookup c ≠ none →
    prequeryReuse pastL .signing c = false →
    swapDraw dL dR c ≠ c →
    (c, swapDraw dL dR c) ∈ pairs
  cachedRight : ∀ c,
    sR.answers.lookup c ≠ none →
    prequeryReuse pastR .signing c = false →
    swapDraw dR dL c ≠ c →
    (swapDraw dR dL c, c) ∈ pairs

/-- Under `DrawClosed`, any paired private query `(aL, aR)` that is a mutual
    `swapDraw` image with `prequeryReuse = false` satisfies `DrawQueryStep`. -/
theorem DrawClosed.queryStep
    {a₀ : Bytes} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (cl : DrawClosed a₀ dL dR f p sL sR pastL pastR)
    {aL aR : Bytes}
    (hLR : aR = swapDraw dL dR aL)
    (hRL : aL = swapDraw dR dL aR)
    (noL : prequeryReuse pastL .signing aL = false)
    (noR : prequeryReuse pastR .signing aR = false) :
    DrawQueryStep a₀ f p sL sR aL aR := by
  by_cases hanc : aL = a₀ ∧ aR = a₀
  · exact Or.inr (Or.inl hanc)
  by_cases heq : aL = aR
  · subst heq
    by_cases hmem : aL ∈ f
    · rcases cl.forbiddenSub aL hmem with rfl | ⟨bL, bR, hbp, rfl | rfl⟩
      · exact False.elim (hanc ⟨rfl, rfl⟩)
      · have hbr := (cl.pairsSwap aL bR hbp).1
        rw [← hLR] at hbr
        subst hbr
        exact Or.inr (Or.inr (Or.inl hbp))
      · have hbl := (cl.pairsSwap bL aL hbp).2
        rw [← hRL] at hbl
        subst hbl
        exact Or.inr (Or.inr (Or.inl hbp))
    · exact Or.inl ⟨rfl, hmem⟩
  · cases hL : sL.answers.lookup aL with
    | some _ =>
        have hne : swapDraw dL dR aL ≠ aL := by rw [← hLR]; exact Ne.symm heq
        have hp := cl.cachedLeft aL (by simp [hL]) noL hne
        rw [← hLR] at hp
        exact Or.inr (Or.inr (Or.inl hp))
    | none =>
        cases hR : sR.answers.lookup aR with
        | some _ =>
            have hne : swapDraw dR dL aR ≠ aR := by rw [← hRL]; exact heq
            have hp := cl.cachedRight aR (by simp [hR]) noR hne
            rw [← hRL] at hp
            exact Or.inr (Or.inr (Or.inl hp))
        | none =>
            exact Or.inr (Or.inr (Or.inr ⟨hL, hR⟩))

/-! ### 5. Preservation of `DrawClosed` under all five coupling steps -/

private theorem prequeryReuse_cons_ne (past : Trace) (role : Phase) (a c : Bytes) (d : Digest)
    (hne : c ≠ a) :
    prequeryReuse (⟨role, a, d⟩ :: past) .signing c = prequeryReuse past .signing c := by
  have hbeq : (a == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
  simp [prequeryReuse, publicBeforePrivate, ordinary, hbeq]

private theorem prequeryReuse_cons_ord_fresh (past : Trace) (role : Phase) (a : Bytes) (d : Digest)
    (hord : ordinary role = true) (hfresh : a ∉ past.map Entry.input) :
    prequeryReuse (⟨role, a, d⟩ :: past) .signing a = true := by
  have hnoPriv : past.any (fun e => !ordinary e.phase && e.input == a) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp h
    have hin : e.input = a := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcond).2
    exact hfresh (List.mem_map.mpr ⟨e, he, hin⟩)
  cases role <;> simp [prequeryReuse, publicBeforePrivate, ordinary] at hord ⊢
  · exact fun x hx hpx => fun hxa => hfresh (List.mem_map.mpr ⟨x, hx, hxa⟩)
  · exact fun x hx hpx => fun hxa => hfresh (List.mem_map.mpr ⟨x, hx, hxa⟩)

private theorem prequeryReuse_cons_ord_mono (past : Trace) (role : Phase) (a c : Bytes) (d : Digest)
    (hord : ordinary role = true)
    (hfalse : prequeryReuse (⟨role, a, d⟩ :: past) .signing c = false) :
    prequeryReuse past .signing c = false := by
  by_cases hca : c = a
  · subst hca
    cases role <;> simp [prequeryReuse, publicBeforePrivate, ordinary] at hord hfalse ⊢
    · exact fun _ _ _ _ => hfalse
    · exact fun _ _ _ _ => hfalse
  · rwa [prequeryReuse_cons_ne past role a c d hca] at hfalse

private theorem lookup_not_mem_past_of_none {s : Table} {past : Trace}
    (exact : CacheTraceExact s past) {a : Bytes} (hnone : s.answers.lookup a = none) :
    a ∉ past.map Entry.input := by
  intro hmem
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  have hsome := exact.traceCached e he
  rw [hnone] at hsome
  cases hsome

private theorem lookup_ne_of_answer {s next : Table} {a c : Bytes} {d : Digest}
    (ans : s.answer a = some (d, next)) (hne : c ≠ a)
    (hlook : next.answers.lookup c ≠ none) :
    s.answers.lookup c ≠ none := by
  cases h : s.answers.lookup a with
  | some v =>
      simp only [Table.answer, h, Option.some.injEq, Prod.mk.injEq] at ans
      rw [ans.2]; exact hlook
  | none =>
      cases hrem : s.fresh with
      | nil => simp [Table.answer, h, hrem] at ans
      | cons d' ds' =>
          simp only [Table.answer, h, hrem, Option.some.injEq, Prod.mk.injEq] at ans
          rw [← ans.2] at hlook
          simpa [List.lookup, beq_eq_false_iff_ne.mpr hne] using hlook

theorem DrawClosed.ordinary_step
    {a₀ : Bytes} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR nextL nextR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR f p sL sR pastL pastR)
    (cl : DrawClosed a₀ dL dR f p sL sR pastL pastR)
    (role : Phase) (hord : ordinary role = true) (a : Bytes) (d : Digest)
    (ansL : sL.answer a = some (d, nextL))
    (ansR : sR.answer a = some (d, nextR)) :
    DrawClosed a₀ dL dR f p nextL nextR (⟨role, a, d⟩ :: pastL) (⟨role, a, d⟩ :: pastR) := by
  refine ⟨cl.pairsSwap, cl.forbiddenSub, ?_, ?_⟩
  · intro c hlook hno hne
    by_cases hca : c = a
    · subst hca
      cases hL : sL.answers.lookup c with
      | none =>
          have hfresh := lookup_not_mem_past_of_none inv.exactL hL
          have htrue := prequeryReuse_cons_ord_fresh pastL role c d hord hfresh
          rw [htrue] at hno; cases hno
      | some _ =>
          exact cl.cachedLeft c (by simp [hL]) (prequeryReuse_cons_ord_mono pastL role c c d hord hno) hne
    · exact cl.cachedLeft c (lookup_ne_of_answer ansL hca hlook)
        (by rwa [prequeryReuse_cons_ne pastL role a c d hca] at hno) hne
  · intro c hlook hno hne
    by_cases hca : c = a
    · subst hca
      cases hR : sR.answers.lookup c with
      | none =>
          have hfresh := lookup_not_mem_past_of_none inv.exactR hR
          have htrue := prequeryReuse_cons_ord_fresh pastR role c d hord hfresh
          rw [htrue] at hno; cases hno
      | some _ =>
          exact cl.cachedRight c (by simp [hR]) (prequeryReuse_cons_ord_mono pastR role c c d hord hno) hne
    · exact cl.cachedRight c (lookup_ne_of_answer ansR hca hlook)
        (by rwa [prequeryReuse_cons_ne pastR role a c d hca] at hno) hne

theorem DrawClosed.private_common_step
    {a₀ : Bytes} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR nextL nextR : Table} {pastL pastR : Trace}
    (cl : DrawClosed a₀ dL dR f p sL sR pastL pastR)
    (role : Phase) (a : Bytes) (d : Digest)
    (hfixL : swapDraw dL dR a = a) (hfixR : swapDraw dR dL a = a)
    (ansL : sL.answer a = some (d, nextL))
    (ansR : sR.answer a = some (d, nextR)) :
    DrawClosed a₀ dL dR f p nextL nextR (⟨role, a, d⟩ :: pastL) (⟨role, a, d⟩ :: pastR) := by
  refine ⟨cl.pairsSwap, cl.forbiddenSub, ?_, ?_⟩
  · intro c hlook hno hne
    by_cases hca : c = a
    · subst hca; exact absurd hfixL hne
    · exact cl.cachedLeft c (lookup_ne_of_answer ansL hca hlook)
        (by rwa [prequeryReuse_cons_ne pastL role a c d hca] at hno) hne
  · intro c hlook hno hne
    by_cases hca : c = a
    · subst hca; exact absurd hfixR hne
    · exact cl.cachedRight c (lookup_ne_of_answer ansR hca hlook)
        (by rwa [prequeryReuse_cons_ne pastR role a c d hca] at hno) hne

theorem DrawClosed.private_anchor_step
    {a₀ : Bytes} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (cl : DrawClosed a₀ dL dR f p sL sR pastL pastR)
    (role : Phase)
    (hfixL : swapDraw dL dR a₀ = a₀) (hfixR : swapDraw dR dL a₀ = a₀) :
    DrawClosed a₀ dL dR f p sL sR (⟨role, a₀, dL⟩ :: pastL) (⟨role, a₀, dR⟩ :: pastR) := by
  refine ⟨cl.pairsSwap, cl.forbiddenSub, ?_, ?_⟩
  · intro c hlook hno hne
    by_cases hca : c = a₀
    · subst hca; exact absurd hfixL hne
    · exact cl.cachedLeft c hlook (by rwa [prequeryReuse_cons_ne pastL role a₀ c dL hca] at hno) hne
  · intro c hlook hno hne
    by_cases hca : c = a₀
    · subst hca; exact absurd hfixR hne
    · exact cl.cachedRight c hlook (by rwa [prequeryReuse_cons_ne pastR role a₀ c dR hca] at hno) hne

theorem DrawClosed.private_paired_cached_step
    {a₀ : Bytes} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (cl : DrawClosed a₀ dL dR f p sL sR pastL pastR)
    (role : Phase) (aL aR : Bytes) (d : Digest)
    (hmem : (aL, aR) ∈ p) :
    DrawClosed a₀ dL dR f p sL sR (⟨role, aL, d⟩ :: pastL) (⟨role, aR, d⟩ :: pastR) := by
  refine ⟨cl.pairsSwap, cl.forbiddenSub, ?_, ?_⟩
  · intro c hlook hno hne
    by_cases hca : c = aL
    · subst hca; rw [← (cl.pairsSwap c aR hmem).1]; exact hmem
    · exact cl.cachedLeft c hlook (by rwa [prequeryReuse_cons_ne pastL role aL c d hca] at hno) hne
  · intro c hlook hno hne
    by_cases hca : c = aR
    · subst hca; rw [← (cl.pairsSwap aL c hmem).2]; exact hmem
    · exact cl.cachedRight c hlook (by rwa [prequeryReuse_cons_ne pastR role aR c d hca] at hno) hne

theorem DrawClosed.private_paired_fresh_step
    {a₀ : Bytes} {dL dR : Digest}
    {f : List Bytes} {p : List (Bytes × Bytes)}
    {sL sR nextL nextR : Table} {pastL pastR : Trace}
    (cl : DrawClosed a₀ dL dR f p sL sR pastL pastR)
    (role : Phase) (aL aR : Bytes) (d : Digest)
    (hLR : aR = swapDraw dL dR aL) (hRL : aL = swapDraw dR dL aR)
    (ansL : sL.answer aL = some (d, nextL))
    (ansR : sR.answer aR = some (d, nextR)) :
    DrawClosed a₀ dL dR (aL :: aR :: f) ((aL, aR) :: p)
      nextL nextR (⟨role, aL, d⟩ :: pastL) (⟨role, aR, d⟩ :: pastR) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro bL bR hmem
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq; exact ⟨hLR, hRL⟩
    · exact cl.pairsSwap bL bR hrest
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact Or.inr ⟨x, aR, List.mem_cons_self, Or.inl rfl⟩
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · exact Or.inr ⟨aL, x, List.mem_cons_self, Or.inr rfl⟩
      · rcases cl.forbiddenSub x hx2 with rfl | ⟨bL, bR, hbp, hside⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨bL, bR, List.mem_cons_of_mem _ hbp, hside⟩
  · intro c hlook hno hne
    by_cases hca : c = aL
    · subst hca; rw [← hLR]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (cl.cachedLeft c (lookup_ne_of_answer ansL hca hlook)
        (by rwa [prequeryReuse_cons_ne pastL role aL c d hca] at hno) hne)
  · intro c hlook hno hne
    by_cases hca : c = aR
    · subst hca; rw [← hRL]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (cl.cachedRight c (lookup_ne_of_answer ansR hca hlook)
        (by rwa [prequeryReuse_cons_ne pastR role aR c d hca] at hno) hne)

end Shrincs.Security.ROM.FirstHidden
