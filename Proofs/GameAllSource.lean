import Proofs.OriginTransport

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512

/-- Decompose one sampled Bitcoin game into the original key generator,
    adaptive interaction, and final inspection. Every admitted signing slice
    is sourced relative to the actual key-generation prefix and is embedded
    in the complete game trace. -/
theorem sampled_game_sign_segments
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last)) :
    let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
    let gen := Oracle.generateKey (query .keygen)
      (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
    ∃ key keyTrace afterKey interTrace afterInter result finalTrace,
      gen.sample ⟨[],ds⟩ = some (key,keyTrace,afterKey) ∧
      (interact key b (b.stateful+b.stateless+b.hash+1) {}
        (A r key.publicKey.bytes)).sample afterKey =
        some (result,interTrace,afterInter) ∧
      (finish key.publicKey result).sample afterInter =
        some (out,finalTrace,last) ∧
      tr = keyTrace ++ interTrace ++ finalTrace ∧
      TraceSourced key [] keyTrace ∧
      ∀ segment ∈ signSegments key b (world afterInter).digest
          (b.stateful+b.stateless+b.hash+1) {}
          (A r key.publicKey.bytes) keyTrace,
        TraceSourced key segment.1 segment.2 ∧
          ∃ suffix, tr = segment.1 ++ segment.2 ++ suffix := by
  let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
  let gen := Oracle.generateKey (query .keygen)
    (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
  change (gen >>= fun key =>
    interact key b (b.stateful+b.stateless+b.hash+1) {}
      (A r key.publicKey.bytes) >>= fun result =>
        finish key.publicKey result).sample ⟨[],ds⟩ = some (out,tr,last) at run
  rw [sample_bind_trace] at run
  cases front : gen.sample ⟨[],ds⟩ with
  | none => simp [front] at run
  | some keyResult =>
    obtain ⟨key,keyTrace,afterKey⟩ := keyResult
    simp [front] at run
    rw [sample_bind_trace] at run
    cases middle : (interact key b (b.stateful+b.stateless+b.hash+1) {}
        (A r key.publicKey.bytes)).sample afterKey with
    | none => simp [middle] at run
    | some interResult =>
      obtain ⟨result,interTrace,afterInter⟩ := interResult
      simp [middle] at run
      cases back : (finish key.publicKey result).sample afterInter with
      | none => simp [back] at run
      | some finalResult =>
        obtain ⟨value,finalTrace,finishTable⟩ := finalResult
        simp [back] at run
        obtain ⟨rfl,rfl,rfl⟩ := run
        refine ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
          front,middle,back,by simp [List.append_assoc],
          sampled_pinned_keygen_sourced front,?_⟩
        intro segment mem
        obtain ⟨source,suffix,embedded⟩ :=
          sampled_all_game_sign_segments middle keyTrace segment mem
        refine ⟨source,⟨suffix ++ finalTrace,?_⟩⟩
        simpa [List.append_assoc] using
          congrArg (fun xs => xs ++ finalTrace) embedded

end Shrincs.Security.ROM.FirstHidden
