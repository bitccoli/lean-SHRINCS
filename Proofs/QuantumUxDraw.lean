import Proofs.UxDrawPrivacy
import Proofs.QuantumHybrid

namespace Shrincs.Security.MultiKey
open Quantum Shared Work
set_option exponentiation.threshold 512
attribute [local irreducible] DigestSpace.domain

/-- The candidate address is chosen from the actual public key produced after
    replacing one nonroot draw. Its equality target is that draw's prefix. -/
def uxDrawMarked (sk prf seed : Node) (layout : Layout) (ds : List Digest)
    (i : Nat) (encode : StatefulPublicKey → Nat → Bytes)
    (payload : Bytes → Node) (d : Digest) (address : Nat) : Bool :=
  ((Oracle.generateKey (query .keygen) sk prf seed layout).sample
    ⟨[],ds.set i d⟩).any (fun (key,_,_) =>
      payload (encode key.publicKey address) == truncate16 d)

/-- Each coherent address has at most 2^128 matching digests in the full
    256-bit domain, after conditioning on every other draw and the real
    initial public key. The encoded address may depend on that public key. -/
theorem ux_draw_address_incidence (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    {ds : List Digest} (length : uxKeygenDraws ≤ ds.length)
    {k tr last} (run :
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[],ds⟩ =
        some (k,tr,last))
    (i : Nat) (notSl : i ≠ 287742) (notSf : i ≠ 292367)
    (encode : StatefulPublicKey → Nat → Bytes) (payload : Bytes → Node)
    (address : Nat) :
    DigestSpace.domain.countP
      (fun d => uxDrawMarked sk prf seed layout ds i encode payload d address) ≤
        2^128 := by
  exact ux_nonroot_prefix_guess sk prf seed layout shape depth length run i notSl notSf
    (fun pk => payload (encode pk address))

/-- A coherent comparison circuit chosen after seeing the actual initial
    public key has a numerical bound for guessing one hidden nonroot draw's
    prefix. The circuit is common across the replacement worlds because the
    public key is identical in every one of them. This theorem does not
    classify which raw SHA inputs carry that draw. -/
theorem ux_draw_quantum_search (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    {ds : List Digest} (length : uxKeygenDraws ≤ ds.length)
    {k tr last} (run :
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[],ds⟩ =
        some (k,tr,last))
    (i : Nat) (notSl : i ≠ 287742) (notSf : i ≠ 292367)
    (encode : StatefulPublicKey → Nat → Bytes) (payload : Bytes → Node)
    (t : Hybrid DigestSpace.domain (base+a) (4*2^128))
    (budget : t.calls ≤ 65536) :
    (DigestSpace.domain.map (fun d => addressMass base
      (uxDrawMarked sk prf seed layout ds i encode payload d) a 0 (t.world d))).sum * 2^92 ≤
      (DigestSpace.domain.length : Int)*mass _ t.base := by
  have cap (j) := ux_draw_address_incidence sk prf seed layout shape depth length run
    i notSl notSf encode payload j
  have search := hybrid_search t (uxDrawMarked sk prf seed layout ds i encode payload) (2^128) cap
  have q : (t.calls:Int)+1 ≤ 65537 := by
    have h := Int.ofNat_le.mpr budget
    omega
  have qp : (0:Int) ≤ (t.calls:Int)+1 := by
    have := Int.natCast_nonneg t.calls
    omega
  have square : ((t.calls:Int)+1)*((t.calls:Int)+1) ≤ 65537*65537 :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right q qp)
      (Int.mul_le_mul_of_nonneg_left q (by decide))
  have factor : 2*((2^128:Nat):Int)+2*((t.calls:Int)+1)*((t.calls:Int)+1)*(↑(4*2^128:Nat):Int) ≤
      2*((2^128:Nat):Int)+2*65537*65537*(↑(4*2^128:Nat):Int) := by
    have h := Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left square (by decide : (0:Int) ≤ 2))
      (Int.natCast_nonneg (4*2^128))
    simpa only [← Int.mul_assoc] using Int.add_le_add_left h (2*((2^128:Nat):Int))
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_right search (by decide))
  rw [Int.mul_right_comm _ (mass _ t.base),DigestSpace.domain_length]
  apply Int.mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_right factor (by decide))
  decide +kernel

end Shrincs.Security.MultiKey
