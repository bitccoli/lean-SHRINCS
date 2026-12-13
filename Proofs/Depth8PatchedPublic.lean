import Proofs.UxPatchedCausal
import Proofs.BxPatchedCausal
import Proofs.UxDrawPrivacy

namespace Shrincs.Security.ROM.FirstHidden
open Shared Work
set_option exponentiation.threshold 512

/-- A nonroot BXMSS keygen tape patch preserves the returned public key.
    This is the BXMSS counterpart of `ux_nonroot_draw_public`. -/
theorem bx_nonroot_draw_public (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .bx) (depth : layout.depth = 8)
    {ds : List Digest} (length : bxKeygenDraws ≤ ds.length)
    {keyL keyR : StatefulSecretKey} {traceL traceR : Trace}
    {lastL lastR : Table}
    (runL : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (keyL,traceL,lastL))
    (index : Nat) (replacement : Digest)
    (nonSl : index ≠ 287742) (nonSf : index ≠ 419325)
    (runR : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds.set index replacement⟩ = some (keyR,traceR,lastR)) :
    keyL.publicKey = keyR.publicKey := by
  have left := bx_keygen_public shape depth length runL
  have newLength : bxKeygenDraws ≤ (ds.set index replacement).length := by
    simpa using length
  have right := bx_keygen_public shape depth newLength runR
  have slEq : (ds.set index replacement)[287742]? = ds[287742]? :=
    List.getElem?_set_ne nonSl
  have sfEq : (ds.set index replacement)[419325]? = ds[419325]? :=
    List.getElem?_set_ne nonSf
  simp only [bxTapePublic] at left
  simp only [bxTapePublic,slEq,sfEq] at right
  rw [left] at right
  exact Option.some.inj right

/-- A single nonroot keygen patch preserves the public key on either
    depth-eight Bitcoin layout. -/
theorem depth8_nonroot_draw_public (sk prf seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : bxKeygenDraws ≤ ds.length)
    {keyL keyR : StatefulSecretKey} {traceL traceR : Trace}
    {lastL lastR : Table}
    (runL : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (keyL,traceL,lastL))
    (index : Nat) (replacement : Digest)
    (nonSl : index ≠ 287742)
    (nonSf : index ≠ if layout.shape = .ux then 292367 else 419325)
    (runR : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds.set index replacement⟩ = some (keyR,traceR,lastR)) :
    keyL.publicKey = keyR.publicKey := by
  cases shape : layout.shape with
  | ux =>
      have uxLength : uxKeygenDraws ≤ ds.length := by
        dsimp [uxKeygenDraws,bxKeygenDraws] at *
        omega
      have away : index ≠ 292367 := by simpa [shape] using nonSf
      obtain ⟨newKey,newTrace,newTable,newRun,same⟩ :=
        ux_nonroot_draw_public sk prf seed layout shape depth
          uxLength runL index nonSl away replacement
      have keyEq : newKey = keyR := by
        exact congrArg (fun result : StatefulSecretKey × Trace × Table => result.1)
          (Option.some.inj (newRun.symm.trans runR))
      simpa only [keyEq] using same.symm
  | bx =>
      have away : index ≠ 419325 := by simpa [shape] using nonSf
      exact bx_nonroot_draw_public sk prf seed layout shape depth
        length runL index replacement nonSl away runR

/-- The one-patch tape relation on all nonpatched key-generation replies is
    independent of whether the stateful tree uses UXMSS or BXMSS. -/
theorem depth8_keygen_patched_output_agree
    (sk prf seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : bxKeygenDraws ≤ ds.length)
    {keyL keyR : StatefulSecretKey} {traceL traceR : Trace}
    {lastL lastR : Table}
    (runL : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (keyL,traceL,lastL))
    (index : Nat) (replacement : Digest)
    (runR : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds.set index replacement⟩ = some (keyR,traceR,lastR)) :
    ∀ j, j ≠ index →
      (traceL[j]?).map Entry.output = (traceR[j]?).map Entry.output := by
  cases shape : layout.shape with
  | ux =>
      have uxLength : uxKeygenDraws ≤ ds.length := by
        dsimp [uxKeygenDraws,bxKeygenDraws] at *
        omega
      exact ux_keygen_patched_output_agree sk prf seed layout shape depth
        uxLength runL index replacement runR
  | bx =>
      exact bx_keygen_patched_output_agree sk prf seed layout shape depth
        length runL index replacement runR

end Shrincs.Security.ROM.FirstHidden
