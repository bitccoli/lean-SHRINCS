import Proofs.UxMultiDrawPrivacy
import Proofs.GameAllSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option exponentiation.threshold 512

/-- Resampling any finite set of nonroot key-generation draws leaves the
    actual Bitcoin game's adaptive continuation fixed: it receives the same
    secret key and runs the same adversary program. The sampled hash table at
    the start of that continuation changes, so this is a decomposition rather
    than a claim that the later signing or hash transcript is unchanged. -/
theorem ux_game_keygen_resample
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {key : StatefulSecretKey} {keyTrace : Trace} {afterKey : Table}
    (shape : l.shape = .ux) (depth : l.depth = 8)
    (length : Work.uxKeygenDraws ≤ ds.length)
    (keyRun : (Oracle.generateKey (query .keygen)
      (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node)
      (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node)
      (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) l).sample
        ⟨[],ds⟩ = some (key,keyTrace,afterKey))
    (patches : List (Nat × Digest))
    (nonroot : ∀ patch ∈ patches,
      patch.1 ≠ 287742 ∧ patch.1 ≠ 292367) :
    ∃ newTrace newTable,
      (Oracle.generateKey (query .keygen)
        (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node)
        (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node)
        (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) l).sample
          ⟨[],Work.patchDraws ds patches⟩ = some (key,newTrace,newTable) ∧
      (game l b A e r).sample ⟨[],Work.patchDraws ds patches⟩ =
        ((interact key b (b.stateful+b.stateless+b.hash+1) {}
          (A r key.publicKey.bytes) >>= fun result =>
            finish key.publicKey result).sample newTable).map
              (fun (result,tail,last) => (result,newTrace ++ tail,last)) := by
  obtain ⟨newTrace,newTable,newRun⟩ :=
    Work.ux_nonroot_draws_key
      (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node)
      (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node)
      (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node)
      l shape depth length keyRun patches nonroot
  refine ⟨newTrace,newTable,newRun,?_⟩
  change ((Oracle.generateKey (query .keygen)
    (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node)
    (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node)
    (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) l) >>= fun generated =>
      interact generated b (b.stateful+b.stateless+b.hash+1) {}
        (A r generated.publicKey.bytes) >>= fun result =>
          finish generated.publicKey result).sample
            ⟨[],Work.patchDraws ds patches⟩ = _
  rw [sample_bind_trace,newRun]
  cases h : ((interact key b (b.stateful+b.stateless+b.hash+1) {}
      (A r key.publicKey.bytes) >>= fun result =>
        finish key.publicKey result).sample newTable) with
  | none => simp [h,Option.bind]
  | some answer =>
      obtain ⟨result,tail,last⟩ := answer
      simp [h,Option.bind]

end Shrincs.Security.ROM.FirstHidden
