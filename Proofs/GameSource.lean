import Proofs.KeygenSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512

theorem bind_front_sourced {p : Query StatefulSecretKey} {f : StatefulSecretKey → Query α}
    {ds : List Digest} {out : α} {tr : Trace} {last : Table}
    (run : (p >>= f).sample ⟨[],ds⟩ = some (out,tr,last))
    (frontSource : ∀ key frontTrace middle,
      p.sample ⟨[],ds⟩ = some (key,frontTrace,middle) →
      TraceSourced key [] frontTrace) :
    ∃ key frontTrace middle suffix,
      p.sample ⟨[],ds⟩ = some (key,frontTrace,middle) ∧
      (f key).sample middle = some (out,suffix,last) ∧
      tr = frontTrace ++ suffix ∧ TraceSourced key [] frontTrace := by
  rw [sample_bind_trace] at run
  cases front : p.sample ⟨[],ds⟩ with
  | none => simp [front] at run
  | some result =>
    obtain ⟨key,frontTrace,middle⟩ := result
    cases back : (f key).sample middle with
    | none => simp [front,back] at run
    | some result =>
      obtain ⟨value,suffix,finish⟩ := result
      simp [front,back] at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      exact ⟨key,frontTrace,middle,suffix,rfl,back,rfl,
        frontSource key frontTrace middle front⟩

private theorem game_shape (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n) :
    let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
    let gen := Oracle.generateKey (query .keygen)
      (node (e.val / 2^256)) (node (e.val / 2^128)) (node e.val) l
    game l b A e r =
      (gen >>= fun key =>
        interact key b (b.stateful+b.stateless+b.hash+1) {}
          (A r key.publicKey.bytes) >>= fun out =>
            finish key.publicKey out) := rfl

theorem game_keygen_prefix_sourced {l : Layout} {b : Budget}
    {A : Adversary n} {e : Fin (2^384)} {r : Fin n}
    {ds : List Digest} {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last)) :
    let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
    let gen := Oracle.generateKey (query .keygen)
      (node (e.val / 2^256)) (node (e.val / 2^128)) (node e.val) l
    ∃ key frontTrace middle suffix,
      gen.sample ⟨[],ds⟩ = some (key,frontTrace,middle) ∧
      tr = frontTrace ++ suffix ∧ TraceSourced key [] frontTrace := by
  let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
  let gen := Oracle.generateKey (query .keygen)
    (node (e.val / 2^256)) (node (e.val / 2^128)) (node e.val) l
  have shape := game_shape l b A e r
  rw [shape] at run
  obtain ⟨key,frontTrace,middle,suffix,genRun,_,traceEq,source⟩ :=
    bind_front_sourced run (fun key frontTrace middle h =>
      sampled_pinned_keygen_sourced h)
  exact ⟨key,frontTrace,middle,suffix,genRun,traceEq,source⟩

end Shrincs.Security.ROM.FirstHidden
