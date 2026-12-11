import Proofs.KeygenAddresses
import Proofs.DigestSpace

namespace Shrincs.Security.Work
open Shared

/-- Changing any one fresh key-generation digest except the two root draws
    leaves the initial public key unchanged, even though later hash inputs
    may depend on the changed digest. Both sides use the actual memoized
    key generator and a complete ideal tape. -/
theorem ux_nonroot_draw_public (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    {ds : List Digest} (length : uxKeygenDraws ≤ ds.length)
    {k tr last} (run :
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[],ds⟩ =
        some (k,tr,last))
    (i : Nat) (notSl : i ≠ 287742) (notSf : i ≠ 292367) (replacement : Digest) :
    ∃ newKey newTrace newTable,
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample
        ⟨[],ds.set i replacement⟩ = some (newKey,newTrace,newTable) ∧
      newKey.publicKey = k.publicKey := by
  have newLength : uxKeygenDraws ≤ (ds.set i replacement).length := by
    simpa using length
  obtain ⟨newKey,newTrace,_,newTable,newRun,_,_,_⟩ :=
    ux_keygen_tape sk prf seed layout shape depth (ds.set i replacement) newLength
  refine ⟨newKey,newTrace,newTable,newRun,?_⟩
  exact (ux_public_same shape depth newLength length
    (List.getElem?_set_ne notSl) (List.getElem?_set_ne notSf) newRun run)

/-- Given the actual initial public key and all other digest draws, an
    unrevealed nonroot draw has a uniform 128-bit prefix. The guess may be
    any function of the public key. -/
theorem ux_nonroot_prefix_guess (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    {ds : List Digest} (length : uxKeygenDraws ≤ ds.length)
    {k tr last} (run :
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[],ds⟩ =
        some (k,tr,last))
    (i : Nat) (notSl : i ≠ 287742) (notSf : i ≠ 292367)
    (guess : StatefulPublicKey → Node) :
    DigestSpace.domain.countP (fun d =>
      ((Oracle.generateKey (query .keygen) sk prf seed layout).sample
        ⟨[],ds.set i d⟩).any (fun (key,_,_) => guess key.publicKey == truncate16 d)) ≤
      2^128 := by
  apply Nat.le_trans (List.countP_mono_left (q := fun d =>
    decide (truncate16 d = guess k.publicKey)) ?_)
    (DigestSpace.prefix_fiber (guess k.publicKey))
  intro d _ hit
  obtain ⟨newKey,newTrace,newTable,newRun,same⟩ :=
    ux_nonroot_draw_public sk prf seed layout shape depth length run i notSl notSf d
  simp only [newRun,Option.any_some,same,beq_iff_eq] at hit
  exact decide_eq_true (hit.symm)

private theorem countP_any_bound (samples : List α) (queries : List β)
    (hit : α → β → Bool) (K : Nat)
    (single : ∀ q ∈ queries, samples.countP (fun s => hit s q) ≤ K) :
    samples.countP (fun s => queries.any (hit s)) ≤ queries.length*K := by
  induction queries with
  | nil => simp
  | cons q qs ih =>
    have union (xs : List α) (p r : α → Bool) :
        xs.countP (fun x => p x || r x) ≤ xs.countP p + xs.countP r := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        cases hp : p x <;> cases hr : r x <;> simp [hp,hr] <;> omega
    have head := single q List.mem_cons_self
    have tail := ih (fun x hx => single x (List.mem_cons_of_mem _ hx))
    simpa only [List.any_cons,List.length_cons,Nat.succ_mul] using
      Nat.le_trans (union samples (fun s => hit s q) (fun s => qs.any (hit s)))
        (by omega)

/-- A fixed batch of queries selected from the public key guesses the prefix
    of one nonroot key-generation draw with probability at most q/2^128. -/
theorem ux_nonroot_prefix_batch (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    {ds : List Digest} (length : uxKeygenDraws ≤ ds.length)
    {k tr last} (run :
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[],ds⟩ =
        some (k,tr,last))
    (i : Nat) (notSl : i ≠ 287742) (notSf : i ≠ 292367)
    (guesses : List (StatefulPublicKey → Node)) :
    DigestSpace.domain.countP (fun d =>
      guesses.any (fun g =>
        ((Oracle.generateKey (query .keygen) sk prf seed layout).sample
          ⟨[],ds.set i d⟩).any (fun (key,_,_) => g key.publicKey == truncate16 d))) ≤
      guesses.length * 2^128 := by
  apply countP_any_bound
  intro q _
  exact ux_nonroot_prefix_guess sk prf seed layout shape depth length run i notSl notSf q

end Shrincs.Security.Work
