import Scheme.StatefulSign
import Proofs.WotsC

namespace Shrincs

variable [HashSemantics]
namespace WotsC

omit [HashSemantics] in
theorem grind_sound {test : UInt16 → Option (List Nat)} {start fuel c ds}
    (h : grind test start fuel = some (c, ds)) : test c = some ds := by
  induction fuel generalizing start with
  | zero => simp [grind] at h
  | succ n ih =>
    simp only [grind] at h
    split at h
    · cases h; assumption
    · exact ih h

omit [HashSemantics] in
/-- A successful bounded search skips only invalid counters. The natural-number
    interval makes the absence of wraparound explicit for the 16-bit caller. -/
theorem grind_first {test : UInt16 → Option (List Nat)} {start fuel c ds}
    (h : grind test start fuel = some (c, ds)) :
    ∃ n, start ≤ n ∧ n < start + fuel ∧ c = n.toUInt16 ∧
      ∀ j, start ≤ j → j < n → test j.toUInt16 = none := by
  induction fuel generalizing start with
  | zero => simp [grind] at h
  | succ f ih =>
    simp only [grind] at h
    split at h
    · cases h
      exact ⟨start, Nat.le_refl _, by omega, rfl, fun j hj lt => by omega⟩
    · rename_i first
      obtain ⟨n, lo, hi, hc, rejected⟩ := ih h
      refine ⟨n, by omega, by omega, hc, ?_⟩
      intro j hj lt
      by_cases eq : j = start
      · simpa [eq] using first
      · exact rejected j (by omega) lt

@[simp] theorem chains_length (k p c ds) : (chains k p c ds).length = ds.length := by
  induction ds generalizing c <;> simp [chains, *]

private theorem tips_recover (k : StatefulSecretKey) (p : Position) (c : Nat) (ds : List Nat)
    (hd : ∀ d ∈ ds, d ≤ 15) :
    Id.run (endpoints (step k p) c ds (chains k p c ds)) =
    (List.range' c ds.length).map (fun i => Id.run (walk (step k p i) 0 (secret k p i) 15)) := by
  induction ds generalizing c with
  | nil => rfl
  | cons d ds ih =>
    have h := hd d (by simp)
    have add := walk_add (step k p c) 0 d (remaining d) (secret k p c)
    have he : d + remaining d = 15 := by unfold remaining; omega
    simp only [he, Nat.zero_add] at add
    change _ :: Id.run (endpoints (step k p) (c+1) ds (chains k p (c+1) ds)) = _ :: _
    rw [ih _ (fun i hi => hd i (by simp [hi]))]
    exact congrArg (· :: _) add.symm

theorem recover_signed (k : StatefulSecretKey) (loc : Location) (m : Digest) {c ds}
    (h : digitsAt k.publicKey.seed loc.position m c = some ds) :
    Id.run (recover evalHash k.publicKey.seed loc.position m c (chains k loc.position 0 ds)) =
      some (publicLeaf k loc) := by
  obtain ⟨hlen, _, hd⟩ := digit_facts h
  unfold digitsAt at h
  unfold recover
  simp only [Id.run, bind, pure, h, chains_length, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have tips := tips_recover k loc.position 0 ds hd
  unfold step at tips
  simp only [Id.run] at tips
  rw [tips, hlen, ← List.range_eq_range']
  unfold publicLeaf sized
  simp only [nodes_length, List.length_map, List.length_range, Params.chainBytes, Params.chainCount,
    Nat.reduceMul, ↓reduceDIte]
  rfl

end WotsC

namespace Fxmss

/-- Natural-index form of the Phase 2 wire verifier's path fold. -/
def foldPath [Monad m] (hash : Hash m) (seed : Node) (p : Location) (node : Node) :
    List Node → m Node
  | [] => pure node
  | sibling :: path => do
    let parent : Location := ⟨p.depth - 1, p.index / 2⟩
    let value ← if p.index % 2 = 0 then parentHash hash seed parent.position node sibling
                else parentHash hash seed parent.position sibling node
    foldPath hash seed parent value path

theorem wire_fold (seed : Node) (p : Position) (leaf : Node) (path : List Node)
    (len : path.length ≤ p.location.depth) :
    rootFromPath evalHash seed p leaf path = foldPath evalHash seed p.location leaf path := by
  induction path generalizing p leaf with
  | nil => rfl
  | cons x xs ih =>
    let par : Position := ⟨p.height + 1, p.index >>> 1⟩
    have hheight : p.height.toNat < 255 := by
      change xs.length + 1 ≤ 255 - p.height.toNat at len; omega
    have hp : par.location = ⟨p.location.depth - 1, p.index.toNat / 2⟩ := by
      simp [par, Position.location, UInt8.toNat_add, Nat.shiftRight_eq_div_pow]; omega
    have encode : par.location.position = par := by
      cases par with | mk h i =>
        have lt := h.toNat_lt
        simp [Position.location, Location.position, Nat.sub_sub_self (by omega : h.toNat ≤ 255)]
    have side : (p.index &&& 1 == 0) = decide (p.index.toNat % 2 = 0) := by
      have h : (p.index &&& 1 = 0) ↔ p.index.toNat % 2 = 0 := by
        rw [← UInt64.toNat_inj]; simp
      by_cases even : p.index.toNat % 2 = 0
      · simp [h.mpr even, even]
      · simp [beq_eq_false_iff_ne.mpr (fun eq => even (h.mp eq)), even]
    have ht : xs.length ≤ par.location.depth := by rw [hp]; simp at len; dsimp; omega
    simp only [rootFromPath, foldPath, bind, side, decide_eq_true_eq]
    change _ = (if p.index.toNat % 2 = 0 then _ else _)
    split <;> rw [ih par _ ht, hp] <;>
      rw [hp] at encode <;> simp only [Position.location] at encode ⊢ <;> rw [encode]

def ancestor (p : Location) : Nat → Location
  | 0 => p
  | n+1 => ancestor ⟨p.depth-1, p.index/2⟩ n

theorem fold_append (seed : Node) (p : Location) (leaf : Node) (a b : List Node) :
    foldPath evalHash seed p leaf (a ++ b) =
    foldPath evalHash seed (ancestor p a.length)
      (foldPath evalHash seed p leaf a) b := by
  induction a generalizing p leaf with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, foldPath, bind, List.length_cons]
    split <;> apply ih

omit [HashSemantics] in
private theorem ancestor_last (p : Location) (n : Nat) :
    ancestor p (n+1) = ⟨(ancestor p n).depth-1, (ancestor p n).index/2⟩ := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact ih _

theorem opening_correct (shape : TreeShape) (leaf : Location → Node) (seed : Node)
    (target p : Location) (fuel : Nat) (path : List Node)
    (h : opening shape leaf seed target p fuel = some path) :
    target.depth = p.depth + path.length ∧ ancestor target path.length = p ∧
    foldPath evalHash seed target (leaf target) path = value shape leaf seed p fuel := by
  induction fuel generalizing p path with
  | zero =>
    simp only [opening] at h
    split at h <;> simp_all [ancestor, foldPath, value, pure]
  | succ fuel ih =>
    simp only [opening] at h
    split at h
    · split at h <;> simp_all [ancestor, foldPath, value, pure]
    · rename_i internal
      have half : (p.index * 2 + 1) / 2 = p.index := by omega
      cases dir : target.index.testBit (target.depth - (p.depth + 1)) <;>
        simp only [dir, Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true,
          Option.map_eq_some_iff] at h <;>
        obtain ⟨below, ho, rfl⟩ := h <;>
        obtain ⟨hd, ha, hv⟩ := ih _ _ ho <;>
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] <;>
        rw [ancestor_last, ha, fold_append, ha, hv] <;>
        simp [foldPath, child, value, internal, Nat.add_assoc, Nat.add_comm 1, half] at * <;> assumption

end Fxmss
end Shrincs
