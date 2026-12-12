import Proofs.JointBindCoupling
import Proofs.KeygenAddresses
import Proofs.UxMultiDrawPrivacy

namespace Shrincs.Security.ROM.FirstHidden
open Shared

private theorem bx_keygen_unused_tape (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .bx) (depth : layout.depth = 8)
    {ds : List Digest} (length : Work.bxKeygenDraws ≤ ds.length)
    {key : StatefulSecretKey} {tr : Trace} {last : Table}
    (run : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (key,tr,last)) :
    last.fresh = ds.drop Work.bxKeygenDraws := by
  obtain ⟨other,otherTrace,otherTable,otherRun,suffix⟩ :=
    audit_fresh_tape_suffix
      (Oracle.generateKey (query .keygen) sk prf seed layout)
      Work.bxKeygenDraws
      (fun H => ⟨Work.bx_keygen_audit_length H sk prf seed layout shape depth,
        Work.bx_keygen_unique H sk prf seed layout shape depth⟩)
      ds length
  have same : last = otherTable :=
    congrArg (fun result : StatefulSecretKey × Trace × Table => result.2.2)
      (Option.some.inj (run.symm.trans otherRun))
  exact (congrArg Table.fresh same).trans suffix

/-- With a fixed public seed and common ideal tape, varying either private
    seed leaves both depth-eight public roots unchanged. The two keygens make
    the same number of calls and leave matching unused tape suffixes. -/
theorem depth8_seed_keygen_coupled
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : Work.bxKeygenDraws ≤ ds.length)
    {k₁ k₂ : StatefulSecretKey} {tr₁ tr₂ : Trace} {t₁ t₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂)) :
    k₁.publicKey = k₂.publicKey ∧
    tr₁.length = tr₂.length ∧
    TableAway (cacheDivergences t₁ t₂) t₁ t₂ := by
  cases shape : layout.shape with
  | ux =>
      have len : Work.uxKeygenDraws ≤ ds.length := by
        dsimp [Work.uxKeygenDraws,Work.bxKeygenDraws] at *
        omega
      have samePk := Work.ux_public_same shape depth len len rfl rfl run₁ run₂
      have fresh₁ := Work.ux_keygen_unused_tape sk₁ prf₁ seed layout
        shape depth len run₁
      have fresh₂ := Work.ux_keygen_unused_tape sk₂ prf₂ seed layout
        shape depth len run₂
      have sameFresh : t₁.fresh = t₂.fresh := by rw [fresh₁,fresh₂]
      obtain ⟨_,_,_,_,run,len₁,_,_⟩ :=
        Work.ux_keygen_tape sk₁ prf₁ seed layout shape depth ds len
      rw [run₁] at run
      cases run
      obtain ⟨_,_,_,_,run,len₂,_,_⟩ :=
        Work.ux_keygen_tape sk₂ prf₂ seed layout shape depth ds len
      rw [run₂] at run
      cases run
      exact ⟨samePk,len₁.trans len₂.symm,TableAway.ofDivergences sameFresh⟩
  | bx =>
      have samePk := Work.bx_public_same shape depth length length rfl rfl run₁ run₂
      have fresh₁ := bx_keygen_unused_tape sk₁ prf₁ seed layout
        shape depth length run₁
      have fresh₂ := bx_keygen_unused_tape sk₂ prf₂ seed layout
        shape depth length run₂
      have sameFresh : t₁.fresh = t₂.fresh := by rw [fresh₁,fresh₂]
      obtain ⟨_,_,_,_,run,len₁,_,_⟩ :=
        Work.bx_keygen_tape sk₁ prf₁ seed layout shape depth ds length
      rw [run₁] at run
      cases run
      obtain ⟨_,_,_,_,run,len₂,_,_⟩ :=
        Work.bx_keygen_tape sk₂ prf₂ seed layout shape depth ds length
      rw [run₂] at run
      cases run
      exact ⟨samePk,len₁.trans len₂.symm,TableAway.ofDivergences sameFresh⟩

end Shrincs.Security.ROM.FirstHidden
