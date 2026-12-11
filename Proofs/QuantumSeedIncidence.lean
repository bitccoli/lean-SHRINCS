import Proofs.QuantumKeygen

namespace Shrincs.Security.MultiKey
open Quantum Shared Work Replay
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

private def publicSeed (s : Fin hiddenSeedSpace) : Node :=
  ⟨beBytes 16 s.val, beBytes_length ..⟩

private def seedAtAddress (a : Bytes) : Fin hiddenSeedSpace :=
  ⟨fromBytes (a.take 16) % hiddenSeedSpace, Nat.mod_lt _ (by decide)⟩

private theorem matching_seed {s : Fin hiddenSeedSpace} {a : Bytes}
    (same : a.take 16 = (publicSeed s).val) : s = seedAtAddress a := by
  apply Fin.ext
  have h := congrArg fromBytes same
  have bound : s.val < 256^16 := by simpa [hiddenSeedSpace] using s.isLt
  simp only [publicSeed,from_beBytes 16 s.val bound] at h
  change s.val = fromBytes (a.take 16) % hiddenSeedSpace
  rw [h,Nat.mod_eq_of_lt s.isLt]

private theorem one_seed (a : Bytes) :
    (List.finRange hiddenSeedSpace).countP
      (fun s => decide (a.take 16 = (publicSeed s).val)) ≤ 1 := by
  have mono := List.countP_mono_left (l := List.finRange hiddenSeedSpace)
    (p := fun s => decide (a.take 16 = (publicSeed s).val))
    (q := fun s => decide (s = seedAtAddress a)) (by
      intro s _ h
      exact decide_eq_true (matching_seed (decide_eq_true_eq.mp h)))
  apply Nat.le_trans mono
  have eq : (List.finRange hiddenSeedSpace).countP
      (fun s => decide (s = seedAtAddress a)) =
      (List.finRange hiddenSeedSpace).count (seedAtAddress a) := by
    rw [List.count_eq_countP]
    exact List.countP_congr (fun s _ => by simp)
  rw [eq]
  have unique := (List.nodup_finRange hiddenSeedSpace).count (a := seedAtAddress a)
  simp [unique,List.mem_finRange]

attribute [local irreducible] eightWorlds hiddenSeedSpace

/-- A fixed raw address can occur in at most eight seed cohorts among all
    eight-key key-generation computations, even if the hash function and
    private key words vary with the complete seed vector. The public seed is
    hidden from the circuit in this ensemble. -/
theorem eight_keygen_input_incidence
    (sk prf : EightTapes → Fin 8 → Node)
    (layout : Fin 8 → Layout) (hash : EightTapes → Bytes → Digest)
    (a : Bytes) :
    eightWorlds.countP (fun w =>
      (List.finRange 8).any (fun k =>
        decide (a ∈ inputs (hash w)
          (Oracle.generateKey (query .keygen) (sk w k) (prf w k)
            (publicSeed (w k)) (layout k))))) ≤
      8 * hiddenSeedSpace^7 := by
  have anyBound (xs : List (Fin 8)) :
      eightWorlds.countP (fun w => xs.any (fun k =>
        decide (a ∈ inputs (hash w)
          (Oracle.generateKey (query .keygen) (sk w k) (prf w k)
            (publicSeed (w k)) (layout k))))) ≤
        xs.length * hiddenSeedSpace^7 := by
    induction xs with
    | nil => simp
    | cons k ks ih =>
      have single : eightWorlds.countP (fun w =>
          decide (a ∈ inputs (hash w)
            (Oracle.generateKey (query .keygen) (sk w k) (prf w k)
              (publicSeed (w k)) (layout k)))) ≤ hiddenSeedSpace^7 := by
        have subset := List.countP_mono_left (l := eightWorlds)
          (p := fun w => decide (a ∈ inputs (hash w)
            (Oracle.generateKey (query .keygen) (sk w k) (prf w k)
              (publicSeed (w k)) (layout k))))
          (q := fun w => decide (a.take 16 = (publicSeed (w k)).val)) (by
            intro w _ h
            exact decide_eq_true
              (keygen_seed_domain (publicSeed (w k)) (sk w k) (prf w k)
                (layout k) (hash w) (decide_eq_true_eq.mp h)))
        apply Nat.le_trans subset
        rw [eightWorlds]
        change (vectors (List.finRange hiddenSeedSpace) (7+1)).countP
          (fun w => decide (a.take 16 = (publicSeed (w k)).val)) ≤ _
        have marginal := vector_marginal (List.finRange hiddenSeedSpace) 7 k
          (fun s => decide (a.take 16 = (publicSeed s).val))
        rw [marginal,List.length_finRange]
        have h := Nat.mul_le_mul_right (hiddenSeedSpace^7) (one_seed a)
        simpa only [Nat.one_mul] using h
      have union (ws : List EightTapes) :
          ws.countP (fun w => decide (a ∈ inputs (hash w)
              (Oracle.generateKey (query .keygen) (sk w k) (prf w k)
                (publicSeed (w k)) (layout k))) ||
              ks.any (fun j => decide (a ∈ inputs (hash w)
                (Oracle.generateKey (query .keygen) (sk w j) (prf w j)
                  (publicSeed (w j)) (layout j))))) ≤
            ws.countP (fun w => decide (a ∈ inputs (hash w)
              (Oracle.generateKey (query .keygen) (sk w k) (prf w k)
                (publicSeed (w k)) (layout k)))) +
            ws.countP (fun w => ks.any (fun j => decide (a ∈ inputs (hash w)
              (Oracle.generateKey (query .keygen) (sk w j) (prf w j)
                (publicSeed (w j)) (layout j))))) := by
        induction ws with
        | nil => simp
        | cons w ws ih =>
          cases h : decide (a ∈ inputs (hash w)
              (Oracle.generateKey (query .keygen) (sk w k) (prf w k)
                (publicSeed (w k)) (layout k))) <;>
            cases t : ks.any (fun j => decide (a ∈ inputs (hash w)
              (Oracle.generateKey (query .keygen) (sk w j) (prf w j)
                (publicSeed (w j)) (layout j)))) <;>
            simp [h,t] <;> omega
      simpa only [List.length_cons,List.any_cons,Nat.succ_mul] using
        Nat.le_trans (union eightWorlds) (by omega)
  simpa only [List.length_finRange] using anyBound (List.finRange 8)

def keygenMarked (sk prf : EightTapes → Fin 8 → Node)
    (layout : Fin 8 → Layout) (hash : EightTapes → Bytes → Digest)
    (encode : Nat → Bytes) (w : EightTapes) (i : Nat) : Bool :=
  (List.finRange 8).any (fun k =>
    decide (encode i ∈ inputs (hash w)
      (Oracle.generateKey (query .keygen) (sk w k) (prf w k)
        (publicSeed (w k)) (layout k))))

/-- A common circuit independent of the public seeds has a numerical search
    bound for raw inputs computed by both key trees. A real adversary sees the
    public seeds, so this certificate does not apply to its chosen addresses.
    Adaptive signing and the forgery event also require separate reductions. -/
theorem eight_keygen_query_search
    (sk prf : EightTapes → Fin 8 → Node)
    (layout : Fin 8 → Layout) (hash : EightTapes → Bytes → Digest)
    (encode : Nat → Bytes)
    (t : Hybrid eightWorlds (base+a) (4*(8*hiddenSeedSpace^7)))
    (budget : t.calls ≤ 65536) :
    (eightWorlds.map (fun w => addressMass base
      (keygenMarked sk prf layout hash encode w) a 0 (t.world w))).sum * 2^89 ≤
      (eightWorlds.length : Int)*mass _ t.base := by
  let K := 8*hiddenSeedSpace^7
  have cap (i) : eightWorlds.countP
      (fun w => keygenMarked sk prf layout hash encode w i) ≤ K :=
    eight_keygen_input_incidence sk prf layout hash (encode i)
  have search := hybrid_search t (keygenMarked sk prf layout hash encode) K cap
  have q : (t.calls : Int)+1 ≤ 65537 := by
    have h := Int.ofNat_le.mpr budget
    omega
  have qp : (0:Int) ≤ (t.calls:Int)+1 := by
    have := Int.natCast_nonneg t.calls
    omega
  have square : ((t.calls:Int)+1)*((t.calls:Int)+1) ≤ 65537*65537 :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right q qp)
      (Int.mul_le_mul_of_nonneg_left q (by decide))
  have factor : 2*(K:Int)+2*((t.calls:Int)+1)*((t.calls:Int)+1)*(↑(4*K:Nat):Int) ≤
      2*(K:Int)+2*65537*65537*(↑(4*K:Nat):Int) := by
    have h := Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left square (by decide : (0:Int) ≤ 2))
      (Int.natCast_nonneg (4*K))
    simpa only [← Int.mul_assoc] using Int.add_le_add_left h (2*(K:Int))
  have size : eightWorlds.length = hiddenSeedSpace^8 := by
    rw [eightWorlds,vector_count,List.length_finRange]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_right search (by decide))
  rw [Int.mul_right_comm _ (mass _ t.base),size]
  apply Int.mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_right factor (by decide))
  dsimp [K,hiddenSeedSpace]
  decide +kernel

end Shrincs.Security.MultiKey
