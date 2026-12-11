import Scheme.VerifyCost
import Proofs.WotsC

namespace Shrincs.Cost

variable [HashSemantics]

omit [HashSemantics] in
theorem blocks_eq_compressions (bs : Bytes) : blocks bs.length = (LeanSVM.Sha256.pad bs).length / 64 := by
  simp [blocks, LeanSVM.Sha256.pad, LeanSVM.Sha256.u64ToBeBytes]
  split <;> omega

omit [HashSemantics] in
@[simp] theorem padded_length (s : Node) : (paddedSeed s).length = 64 := by simp [paddedSeed, s.property]
omit [HashSemantics] in
@[simp] theorem position_length (p : Position) : p.bytes.length = 9 := rfl
omit [HashSemantics] in
@[simp] theorem address_length (p r) : (addressBytes p r).length = 22 := rfl
omit [HashSemantics] in
@[simp] theorem sl_address_length (p r) : (statelessAddressBytes p r).length = 22 := rfl

omit [HashSemantics] in
theorem seeded_charge (mode : SeedMode) (len : Nat) :
    blocks (64+len) - (1-mode.extra) = blocks len + mode.extra := by
  cases mode <;> simp [blocks, SeedMode.extra] <;> omega

theorem tweak_run (mode seed p r payload n) :
    tweak mode seed p r payload n =
      (Stateless.th seed p r payload, n + (blocks (22+payload.length) + mode.extra)) := by
  apply Prod.ext
  · rfl
  · change n + (blocks ((paddedSeed seed ++ statelessAddressBytes p r ++ payload).length) - _) = _
    simp only [List.length_append, padded_length, sl_address_length, Nat.add_assoc, seeded_charge]

theorem chain_run (mode seed p c j v n) :
    chainHash (seeded mode) seed p c j v n =
      (chainHash evalHash seed p c j v, n + (1 + mode.extra)) := by
  apply Prod.ext
  · rfl
  · change n + (blocks ((paddedSeed seed ++ addressBytes p (.chain c j) ++ v.val).length) - _) = _
    simp only [List.length_append, padded_length, address_length, v.property, Nat.add_assoc, seeded_charge]
    rfl

theorem parent_run (mode seed p l r n) :
    parentHash (seeded mode) seed p l r n =
      (parentHash evalHash seed p l r, n + (1 + mode.extra)) := by
  apply Prod.ext
  · rfl
  · change n + (blocks ((paddedSeed seed ++ addressBytes p .tree ++ (l.val ++ r.val)).length) - _) = _
    simp only [List.length_append, padded_length, address_length, l.property, r.property, Nat.add_assoc, seeded_charge]
    rfl

theorem grind_run (mode seed p digest ctr n) :
    grindHash (seeded mode) seed p digest ctr n =
      (grindHash evalHash seed p digest ctr, n + (1 + mode.extra)) := by
  apply Prod.ext
  · rfl
  · change n + (blocks (grindInput seed p digest ctr).length - _) = _
    simp only [grindInput, List.length_append, List.length_take, padded_length, address_length,
      digest.property, List.length_replicate, List.length_cons, List.length_nil]
    cases mode <;> rfl

theorem pk_run (mode seed p tips n) :
    wotsPkHash (seeded mode) seed p tips n = (wotsPkHash evalHash seed p tips, n + (9 + mode.extra)) := by
  apply Prod.ext
  · rfl
  · change n + (blocks ((paddedSeed seed ++ addressBytes p .wotsPk ++ tips.val).length) - _) = _
    simp only [List.length_append, padded_length, address_length, tips.property, Nat.add_assoc, seeded_charge]
    rfl

def sfMsg (framedLength : Nat) := blocks (57+framedLength) + 2
def slMsg (framedLength : Nat) := blocks (48+framedLength) + 2

theorem message_run (r seed root p framed n) :
    messageHash (metered 0) r seed root p framed n =
    (messageHash evalHash r seed root p framed, n + sfMsg framed.length) := by
  apply Prod.ext
  · rfl
  · let pre := r.val ++ seed.val
    let inner := evalHash (pre ++ root.val ++ p.bytes ++ framed)
    change n + (blocks (pre ++ root.val ++ p.bytes ++ framed).length - 0) +
      (blocks (pre ++ inner.val ++ p.bytes).length - 0) = _
    simp only [pre, sfMsg, List.length_append, r.property, seed.property, root.property, inner.property,
      position_length, Nat.sub_zero, Nat.add_assoc]
    simp only [← Nat.add_assoc]; rfl

omit [HashSemantics] in
theorem walk_run (step : Nat → Node → StateM Nat Node) (f : Nat → Node → Id Node) (unit : Nat)
    (cost : ∀ j v n, step j v n = (f j v, n+unit)) (start count v n) :
    WotsC.walk step start v count n = (WotsC.walk f start v count, n+count*unit) := by
  induction count generalizing start n v with
  | zero => simp [WotsC.walk]; rfl
  | succ k ih =>
    simp only [WotsC.walk, bind, StateT.bind, cost, ih, Nat.succ_mul]
    congr 1 <;> omega

omit [HashSemantics] in
theorem endpoints_run (step : Nat → Nat → Node → StateM Nat Node) (f : Nat → Nat → Node → Id Node)
    (unit : Nat) (cost : ∀ c j v n, step c j v n = (f c j v,n+unit)) (ds vs c n)
    (len : vs.length = ds.length) :
    WotsC.endpoints step c ds vs n =
      (WotsC.endpoints f c ds vs, n + (ds.map WotsC.remaining).sum * unit) := by
  induction ds generalizing c n vs with
  | nil => cases vs <;> simp_all [WotsC.endpoints]; rfl
  | cons d ds ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      have hv : vs.length = ds.length := by simpa using len
      simp only [WotsC.endpoints, bind, StateT.bind, walk_run _ _ _ (cost c), ih _ _ _ hv,
        pure, StateT.pure, List.map_cons, List.sum_cons, Nat.add_mul, Nat.add_assoc]

omit [HashSemantics] in
theorem endpoints_length (f : Nat → Nat → Node → Id Node) (ds vs c) (len : vs.length = ds.length) :
    List.length (WotsC.endpoints (m := Id) f c ds vs) = ds.length := by
  induction ds generalizing vs c with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      change (_ :: (WotsC.endpoints (m := Id) f (c+1) ds vs)).length = _
      simp [ih _ _ (by simpa using len)]

end Shrincs.Cost
