import Proofs.UxDrawPrivacy

namespace Shrincs.Security.Work
open Shared

/-- Apply replacements in list order. Repeated indices are permitted; the
    final replacement at an index wins. -/
def patchDraws (draws : List Digest) (patches : List (Nat × Digest)) :
    List Digest :=
  patches.foldl (fun current patch => current.set patch.1 patch.2) draws

theorem patchDraws_length (draws : List Digest)
    (patches : List (Nat × Digest)) :
    (patchDraws draws patches).length = draws.length := by
  induction patches generalizing draws with
  | nil => rfl
  | cons patch rest ih =>
      simp only [patchDraws,List.foldl_cons]
      rw [← patchDraws,ih,List.length_set]

/-- The secret fields returned by the oracle key generator are exactly its
    arguments, independently of all digest replies. -/
theorem generated_secret_fields (sk prf seed : Node) (layout : Layout)
    {ds : List Digest} {key : StatefulSecretKey} {tr : Trace} {last : Table}
    (run : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (key,tr,last)) :
    key.skSeed = sk ∧ key.skPrf = prf ∧ key.layout = layout := by
  have audited := ROM.sampled_audit run
  have value := congrArg Prod.fst audited
  rw [audit_read] at value
  simp only [Oracle.generateKey,read_bind] at value
  exact ⟨congrArg StatefulSecretKey.skSeed value |>.symm,
    congrArg StatefulSecretKey.skPrf value |>.symm,
    congrArg StatefulSecretKey.layout value |>.symm⟩

/-- Changing any finite number of nonroot digest draws preserves the public
    key of the complete depth-eight UXMSS key generator. This includes
    changes to draws whose descendants are recomputed at different inputs. -/
theorem ux_nonroot_draws_public (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    {ds : List Digest} (length : uxKeygenDraws ≤ ds.length)
    {key : StatefulSecretKey} {tr : Trace} {last : Table}
    (run :
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample
        ⟨[],ds⟩ = some (key,tr,last))
    (patches : List (Nat × Digest))
    (nonroot : ∀ patch ∈ patches,
      patch.1 ≠ 287742 ∧ patch.1 ≠ 292367) :
    ∃ newKey newTrace newTable,
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample
        ⟨[],patchDraws ds patches⟩ =
          some (newKey,newTrace,newTable) ∧
      newKey.publicKey = key.publicKey := by
  induction patches generalizing ds key tr last with
  | nil =>
      exact ⟨key,tr,last,by simpa [patchDraws] using run,rfl⟩
  | cons patch rest ih =>
      have safe := nonroot patch List.mem_cons_self
      obtain ⟨nextKey,nextTrace,nextTable,nextRun,same⟩ :=
        ux_nonroot_draw_public sk prf seed layout shape depth
          length run patch.1 safe.1 safe.2 patch.2
      have nextLength : uxKeygenDraws ≤ (ds.set patch.1 patch.2).length := by
        simpa using length
      obtain ⟨newKey,newTrace,newTable,newRun,finalSame⟩ :=
        ih nextLength nextRun
          (fun item member =>
            nonroot item (List.mem_cons_of_mem _ member))
      refine ⟨newKey,newTrace,newTable,?_,?_⟩
      · simpa [patchDraws] using newRun
      · exact finalSame.trans same

/-- Replacing nonroot keygen draws preserves the complete secret-key value:
    the private seed fields are fixed inputs, and the two public roots are
    fixed by the protected root draws. -/
theorem ux_nonroot_draws_key (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    {ds : List Digest} (length : uxKeygenDraws ≤ ds.length)
    {key : StatefulSecretKey} {tr : Trace} {last : Table}
    (run : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (key,tr,last))
    (patches : List (Nat × Digest))
    (nonroot : ∀ patch ∈ patches,
      patch.1 ≠ 287742 ∧ patch.1 ≠ 292367) :
    ∃ newTrace newTable,
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample
        ⟨[],patchDraws ds patches⟩ = some (key,newTrace,newTable) := by
  obtain ⟨newKey,newTrace,newTable,newRun,publicSame⟩ :=
    ux_nonroot_draws_public sk prf seed layout shape depth length run patches nonroot
  obtain ⟨oldSk,oldPrf,oldLayout⟩ := generated_secret_fields sk prf seed layout run
  obtain ⟨newSk,newPrf,newLayout⟩ := generated_secret_fields sk prf seed layout newRun
  have keySame : newKey = key := by
    cases key with
    | mk kSk kPrf kLayout kPublic =>
      cases newKey with
      | mk nSk nPrf nLayout nPublic =>
        simp only at oldSk oldPrf oldLayout newSk newPrf newLayout publicSame
        cases newSk.trans oldSk.symm
        cases newPrf.trans oldPrf.symm
        cases newLayout.trans oldLayout.symm
        cases publicSame
        rfl
  exact ⟨newTrace,newTable,by rwa [keySame] at newRun⟩

end Shrincs.Security.Work
