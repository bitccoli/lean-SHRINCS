import Proofs.KeygenAddresses
import Proofs.KeyEntropy

namespace Shrincs.Security.Work
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private def seedNode (word : Fin SeedRange) : Node :=
  ⟨beBytes 16 word.val,beBytes_length ..⟩

private theorem seedNode_inj {a b : Fin SeedRange} (same : seedNode a = seedNode b) : a = b := by
  have eq := congrArg (fun x : Node => fromBytes x.val) same
  have ha : a.val < 256^16 := a.isLt
  have hb : b.val < 256^16 := b.isLt
  simp only [seedNode,from_beBytes 16 a.val ha,from_beBytes 16 b.val hb] at eq
  exact Fin.ext eq

/-- On the actual lazy key-generation experiment a guess of the secret seed
    from just the initial public key succeeds on at most one of 2^128 seeds.
    This holds pointwise after fixing the PRF seed, public seed, and ideal tape. -/
theorem ux_blind_seed_guess (prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    (tape : List Digest) (len : uxKeygenDraws ≤ tape.length) (guess : StatefulPublicKey → Node) :
    (List.finRange SeedRange).countP (fun s =>
      ((Oracle.generateKey (query .keygen) (seedNode s) prf seed layout).sample ⟨[],tape⟩).any
        (fun (k,_,_) => guess k.publicKey == seedNode s)) ≤ 1 := by
  cases publicView : uxTapePublic seed tape with
  | none =>
    obtain ⟨k,tr,_,last,record,_,_,_⟩ := ux_keygen_tape (seedNode 0) prf seed layout shape depth tape len
    have observed := ux_keygen_public shape depth len record
    rw [publicView] at observed
    contradiction
  | some pk =>
    let number : Fin SeedRange := ⟨fromBytes (guess pk).val,by
      have b := (beBytes_read (guess pk).val).1
      rw [(guess pk).property] at b
      exact b⟩
    have word : seedNode number = guess pk := by
      apply Subtype.ext
      have bytes := (beBytes_read (guess pk).val).2
      rw [(guess pk).property] at bytes
      exact bytes
    have mono := List.countP_mono_left (l := List.finRange SeedRange)
      (q := fun s => s == number) (p := fun s =>
        ((Oracle.generateKey (query .keygen) (seedNode s) prf seed layout).sample ⟨[],tape⟩).any
          (fun (k,_,_) => guess k.publicKey == seedNode s)) (by
      intro s _ ok
      cases sampled : (Oracle.generateKey (query .keygen) (seedNode s) prf seed layout).sample ⟨[],tape⟩ with
      | none => simp [sampled] at ok
      | some k =>
        obtain ⟨key,tr,last⟩ := k
        have same := (Option.some.inj (publicView.symm.trans (ux_keygen_public shape depth len sampled))).symm
        simp only [sampled,Option.any_some,same,← word,beq_iff_eq] at ok
        exact beq_iff_eq.mpr (seedNode_inj ok.symm))
    refine Nat.le_trans mono ?_
    rw [← List.count_eq_countP']
    have one := (List.nodup_finRange SeedRange).count (a := number)
    simp [one,List.mem_finRange]

private def seedSuffix (input : Bytes) : Node :=
  ((sized 16 (input.drop 86)).toOption).getD ⟨List.replicate 16 0,by simp⟩

/-- An initial public query guessed from the actual key alone has chance at
    most 2^-128 of naming any of the key generator's secret-seed PRF inputs.
    Both padded PRF address formats occupy the first 86 bytes. The event is
    bounded over all prefixes of that length, so it includes both trees. -/
theorem ux_blind_prf_input (prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    (tape : List Digest) (len : uxKeygenDraws ≤ tape.length) (guess : StatefulPublicKey → Bytes) :
    (List.finRange SeedRange).countP (fun s =>
      ((Oracle.generateKey (query .keygen) (seedNode s) prf seed layout).sample ⟨[],tape⟩).any
        (fun (k,_,_) => guess k.publicKey == (guess k.publicKey).take 86 ++ (seedNode s).val)) ≤ 1 := by
  apply Nat.le_trans (List.countP_mono_left ?_)
    (ux_blind_seed_guess prf seed layout shape depth tape len (seedSuffix ∘ guess))
  intro s _ eq
  cases run : (Oracle.generateKey (query .keygen) (seedNode s) prf seed layout).sample ⟨[],tape⟩ with
  | none => simp [run] at eq
  | some res =>
    obtain ⟨k,tr,h⟩ := res
    simp only [run,Option.any_some,beq_iff_eq,Function.comp_apply] at eq ⊢
    let a := guess k.publicKey
    change a = (a.take 86) ++ (seedNode s).val at eq
    have al : (a.take 86).length = 86 := by
      have e := congrArg List.length eq
      simp only [List.length_append,List.length_take,(seedNode s).property] at e
      exact by simp only [List.length_take]; omega
    have suffix : a.drop 86 = (seedNode s).val := by
      exact (congrArg (List.drop 86) eq).trans (List.drop_left' al)
    change seedSuffix a = seedNode s
    unfold seedSuffix
    rw [suffix]
    simp only [sized,(seedNode s).property,↓reduceDIte,Except.toOption,Option.getD_some]

theorem countP_any_le (samples : List α) (queries : List β)
    (hit : α → β → Bool)
    (single : ∀ q ∈ queries, samples.countP (fun s => hit s q) ≤ 1) :
    samples.countP (fun s => queries.any (hit s)) ≤ queries.length := by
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
    simpa only [List.any_cons,List.length_cons] using
      Nat.le_trans (union samples (fun s => hit s q) (fun s => qs.any (hit s)))
        (by omega)

private def blindPrfHit (prf seed : Node) (layout : Layout) (tape : List Digest)
    (s : Fin SeedRange) (q : StatefulPublicKey → Bytes) : Bool :=
  ((Oracle.generateKey (query .keygen) (seedNode s) prf seed layout).sample ⟨[],tape⟩).any
    (fun (k,_,_) => q k.publicKey == (q k.publicKey).take 86 ++ (seedNode s).val)

/-- A fixed batch of initial queries chosen from the actual public key has
    at most one matching secret seed per query. -/
theorem ux_blind_prf_batch (prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    (tape : List Digest) (len : uxKeygenDraws ≤ tape.length)
    (queries : List (StatefulPublicKey → Bytes)) :
    (List.finRange SeedRange).countP (fun s =>
      queries.any (blindPrfHit prf seed layout tape s)) ≤
      queries.length := by
  apply countP_any_le
  intro q _
  exact ux_blind_prf_input prf seed layout shape depth tape len q


end Shrincs.Security.Work
