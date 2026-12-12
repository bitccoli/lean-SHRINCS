import Proofs.JointBindCoupling
import Proofs.KeygenAddresses
import Proofs.UxMultiDrawPrivacy
import Proofs.AddressOracle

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

/-- The address-indexed keygen caches coincide under secret-seed resampling,
    even when corresponding raw cache keys differ. -/
theorem depth8_seed_addressCache_same
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : Work.bxKeygenDraws ≤ ds.length)
    {k₁ k₂ : StatefulSecretKey} {tr₁ tr₂ : Trace} {t₁ t₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂)) :
    Work.addressCache tr₁ = Work.addressCache tr₂ := by
  have aligned := Work.sampled_keygen_addresses_fixed_secrets
    sk₁ sk₂ prf₁ prf₂ seed layout run₁ run₂
  have outputs : tr₁.map Entry.output = tr₂.map Entry.output := by
    cases shape : layout.shape with
    | ux =>
        have len : Work.uxKeygenDraws ≤ ds.length := by
          dsimp [Work.uxKeygenDraws,Work.bxKeygenDraws] at *
          omega
        have first := Work.ux_keygen_output_trace sk₁ prf₁ seed layout
          shape depth len run₁
        have second := Work.ux_keygen_output_trace sk₂ prf₂ seed layout
          shape depth len run₂
        exact first.trans second.symm
    | bx =>
        obtain ⟨_,_,_,_,run,outLen,_,first⟩ :=
          Work.bx_keygen_tape sk₁ prf₁ seed layout shape depth ds length
        rw [run₁] at run
        cases run
        obtain ⟨_,_,_,_,run,_,_,second⟩ :=
          Work.bx_keygen_tape sk₂ prf₂ seed layout shape depth ds length
        rw [run₂] at run
        cases run
        exact first.trans second.symm
  exact Work.addressCache_eq_of_maps aligned outputs

theorem depth8_seed_addressWorld_same
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : Work.bxKeygenDraws ≤ ds.length)
    {k₁ k₂ : StatefulSecretKey} {tr₁ tr₂ : Trace} {t₁ t₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂))
    (input : Bytes) :
    Work.addressWorld tr₁ input = Work.addressWorld tr₂ input := by
  simp [Work.addressWorld,
    depth8_seed_addressCache_same sk₁ sk₂ prf₁ prf₂ seed layout
      depth length run₁ run₂]

private theorem depth8_keygen_address_unique
    (sk prf seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    {ds : List Digest} {k : StatefulSecretKey}
    {tr : Trace} {last : Table}
    (run : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (k,tr,last)) :
    (tr.map (Work.inputAddress ∘ Entry.input)).Nodup := by
  cases shape : layout.shape with
  | ux =>
      have h := Work.ux_keygen_addresses_unique
        (ROM.world last).digest sk prf seed layout shape depth
      simpa [Work.addresses,ROM.sampled_audit run] using h
  | bx =>
      have h := Work.bx_keygen_addresses_unique
        (ROM.world last).digest sk prf seed layout shape depth
      simpa [Work.addresses,ROM.sampled_audit run] using h

/-- Corresponding cached keygen calls return the same digest even when their
    raw inputs differ because a secret seed word changed. -/
theorem depth8_seed_keygen_cached_address_same
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : Work.bxKeygenDraws ≤ ds.length)
    {k₁ k₂ : StatefulSecretKey} {tr₁ tr₂ : Trace} {t₁ t₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂))
    {a₁ a₂ : Bytes}
    (member₁ : a₁ ∈ Replay.inputs (ROM.world t₁).digest
      (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout))
    (member₂ : a₂ ∈ Replay.inputs (ROM.world t₂).digest
      (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout))
    (sameAddress : Work.inputAddress a₁ = Work.inputAddress a₂) :
    (ROM.world t₁).digest a₁ = (ROM.world t₂).digest a₂ := by
  have distinct₁ := depth8_keygen_address_unique sk₁ prf₁ seed layout
    depth run₁
  have distinct₂ := depth8_keygen_address_unique sk₂ prf₂ seed layout
    depth run₂
  calc
    (ROM.world t₁).digest a₁ = Work.addressWorld tr₁ a₁ :=
      Work.keygen_world_eq_addressWorld run₁ distinct₁ member₁
    _ = Work.addressWorld tr₂ a₁ :=
      depth8_seed_addressWorld_same sk₁ sk₂ prf₁ prf₂ seed layout
        depth length run₁ run₂ a₁
    _ = Work.addressWorld tr₂ a₂ := by
      simp [Work.addressWorld,sameAddress]
    _ = (ROM.world t₂).digest a₂ :=
      (Work.keygen_world_eq_addressWorld run₂ distinct₂ member₂).symm

end Shrincs.Security.ROM.FirstHidden
