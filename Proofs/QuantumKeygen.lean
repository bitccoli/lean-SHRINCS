import Statements.QuantumHiddenSearch
import Proofs.KeygenAddresses
import Proofs.TargetOrigins
import Proofs.KeyEntropy
import Proofs.KeygenSeedDomain

namespace Shrincs.Security.MultiKey
open Quantum Shared Work
set_option exponentiation.threshold 512

/-- Program the actual private table and retain a common function everywhere
    else. Validity of the key snapshots only needs consistency on queried inputs. -/
def patchPrivate (cache : List (Bytes × Digest)) (baseline : Bytes → Digest) (a : Bytes) :=
  (cache.lookup a).getD (baseline a)

theorem patch_changed {cache : List (Bytes × Digest)} {baseline : Bytes → Digest} {a : Bytes}
    (h : patchPrivate cache baseline a ≠ baseline a) : (cache.lookup a).isSome = true := by
  cases eq : cache.lookup a with
  | none => simp [patchPrivate,eq] at h
  | some v => rfl

/-- Unlike a bound based on measuring the entire register, this comparison
    uses only the incidence of the programmed private inputs at each address. -/
def privateLookupStep (worlds : List α) (privateTable : α → List (Bytes × Digest))
    (baseline : Bytes → Digest) (encode : Nat → Bytes) (incidence work width address : Nat)
    (bound : ∀ i, worlds.countP (fun u => ((privateTable u).lookup (encode i)).isSome) ≤ incidence)
    (prior : Hybrid worlds (work+width+address) (4*incidence)) :
    Hybrid worlds (work+width+address) (4*incidence) :=
  lookupStep worlds (fun u => patchPrivate (privateTable u) baseline) baseline encode
    incidence work width address (fun i =>
      Nat.le_trans (List.countP_mono_left (fun _ _ h =>
        patch_changed (bne_iff_ne.mp h))) (bound i)) prior

/-- Any total extension of a completed keygen tape yields the same secret
    key in the quantum game. This links the private snapshots used for
    programming with the executable key-generation semantics. -/
theorem key_snapshot {l : Layout} {e : Fin (2^384)} {ds k tr last} (H : Bytes → Digest)
    (run : (ROM.keyProgram l e).sample ⟨[],ds⟩ = some (k,tr,last))
    (agree : Extends last.answers H) :
    @keyFromTape ⟨H⟩ l e = k := by
  have audit := ROM.audit_of_sample run H (fun row member =>
    agree _ _ ((sample_lookup run).1 row member))
  have value := congrArg Prod.fst audit
  change ((ROM.keyProgram l e).audit H).1 = k at value
  rw [audit_read] at value
  letI : HashSemantics := ⟨H⟩
  exact (ROM.keyProgram_read l e).symm.trans value

/-- All signing oracles in the joint experiment start from the keys returned
    by their snapshots whenever a single oracle extends all of the tables.
    Compatibility is explicit, including when two keys share an input. -/
theorem play_from_snapshots {users work addr rounds calls : Nat}
    (layout : Fin users → Layout) (b : Fin users → Budget)
    (A : (Fin users → Bytes) → Circuit users (work+256+addr))
    (entropy : Fin users → Fin (2^384)) (tapes : Fin users → List Digest)
    (keys : Fin users → StatefulSecretKey) (traces : Fin users → Trace)
    (tables : Fin users → Table) (H : Bytes → Digest)
    (run : ∀ i, (ROM.keyProgram (layout i) (entropy i)).sample ⟨[],tapes i⟩ =
      some (keys i,traces i,tables i))
    (agree : ∀ i, Extends (tables i).answers H) :
    @play ⟨H⟩ users layout b work addr rounds calls A entropy =
      @compile ⟨H⟩ users work addr keys b rounds calls (fun _ => {})
        (A (fun i => (keys i).publicKey.bytes)) := by
  have e : (fun i => @keyFromTape ⟨H⟩ (layout i) (entropy i)) = keys :=
    funext (fun i => key_snapshot H (run i) (agree i))
  unfold play
  rw [e]

private theorem sample_table_origin {p : Query α} {t x tr last} {row : Bytes × Digest}
    (run : p.sample t = some (x,tr,last)) (mem : row ∈ last.answers) :
    row ∈ t.answers ∨ row ∈ tr.map (fun e => (e.input,e.output)) := by
  induction p generalizing t x tr last with
  | done => cases run; exact Or.inl mem
  | ask role a next ih =>
    simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨⟨d,u⟩,ans,⟨v,es,final⟩,sub,eq⟩ := run
    cases eq
    rcases ih d sub mem with here | later
    · unfold Table.answer at ans
      split at ans
      · cases ans; exact Or.inl here
      · split at ans
        · contradiction
        · cases ans
          rcases List.mem_cons.mp here with eq | old
          · exact Or.inr (List.mem_cons.mpr (Or.inl eq))
          · exact Or.inl old
    · exact Or.inr (List.mem_cons_of_mem _ later)

theorem key_tables_disjoint {seed₁ seed₂ sk₁ sk₂ prf₁ prf₂ : Node} {l₁ l₂ : Layout}
    {ds₁ ds₂ k₁ k₂ tr₁ tr₂ t₁ t₂}
    (runs₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed₁ l₁).sample ⟨[],ds₁⟩ = some (k₁,tr₁,t₁))
    (runs₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed₂ l₂).sample ⟨[],ds₂⟩ = some (k₂,tr₂,t₂))
    (seeds : seed₁ ≠ seed₂) {a : Bytes} :
    a ∈ t₁.answers.map Prod.fst → a ∉ t₂.answers.map Prod.fst := by
  intro a₁ a₂
  obtain ⟨⟨p₁,d₁⟩,m₁,eq₁⟩ := List.mem_map.mp a₁
  obtain ⟨⟨p₂,d₂⟩,m₂,eq₂⟩ := List.mem_map.mp a₂
  dsimp only at eq₁ eq₂
  subst p₁
  subst p₂
  have inTrace {a : Bytes} {d : Digest} {tr : Trace}
      (mem : (a,d) ∈ tr.map (fun e => (e.input,e.output))) : a ∈ tr.map Entry.input := by
    obtain ⟨entry,h,e⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨entry,h,congrArg Prod.fst e⟩
  have h₁ := keygen_sample_seed_domain runs₁ (inTrace ((sample_table_origin runs₁ m₁).resolve_left (by simp)))
  have h₂ := keygen_sample_seed_domain runs₂ (inTrace ((sample_table_origin runs₂ m₂).resolve_left (by simp)))
  exact seeds (Subtype.ext (h₁.symm.trans h₂))

private theorem lookup_union {ι : Type} [DecidableEq ι] (keys : List ι) (tables : ι → Table)
    (apart : ∀ i j, i ≠ j → ∀ a ∈ (tables i).answers.map Prod.fst,
      a ∉ (tables j).answers.map Prod.fst)
    {i : ι} (inKeys : i ∈ keys) {a : Bytes} {d : Digest}
    (cached : (tables i).answers.lookup a = some d) :
    (keys.flatMap fun i => (tables i).answers).lookup a = some d := by
  induction keys with
  | nil => cases inKeys
  | cons j keys ih =>
    rw [List.flatMap_cons,List.lookup_append]
    by_cases eq : j = i
    · subst j
      simp [cached]
    · have mem : a ∈ (tables i).answers.map Prod.fst := by
        obtain ⟨ls,rs,all,_⟩ := List.lookup_eq_some_iff.mp cached
        simp [all]
      have no : (tables j).answers.lookup a = none := by
        cases h : (tables j).answers.lookup a with
        | none => rfl
        | some v =>
          obtain ⟨ls,rs,all,_⟩ := List.lookup_eq_some_iff.mp h
          exact False.elim (apart i j (Ne.symm eq) a mem (by simp [all]))
      simp only [no]
      exact ih ((List.mem_cons.mp inKeys).resolve_left (Ne.symm eq))

/-- Distinct public seeds give one well-defined programmed oracle for all
    actual key snapshots. The classical signing and final verification
    procedures and the coherent query circuit use that same oracle. -/
theorem play_distinct_seed_snapshots {users work addr rounds calls : Nat}
    (layout : Fin users → Layout) (b : Fin users → Budget)
    (A : (Fin users → Bytes) → Circuit users (work+256+addr))
    (entropy : Fin users → Fin (2^384)) (tapes : Fin users → List Digest)
    (keys : Fin users → StatefulSecretKey) (traces : Fin users → Trace)
    (tables : Fin users → Table) (outside : Bytes → Digest)
    (distinct : ∀ i j, i ≠ j → (splitSeed (entropy i)).2.2 ≠ (splitSeed (entropy j)).2.2)
    (run : ∀ i, (ROM.keyProgram (layout i) (entropy i)).sample ⟨[],tapes i⟩ =
      some (keys i,traces i,tables i)) :
    let H := patchPrivate ((List.finRange users).flatMap fun i => (tables i).answers) outside
    @play ⟨H⟩ users layout b work addr rounds calls A entropy =
      @compile ⟨H⟩ users work addr keys b rounds calls (fun _ => {})
        (A (fun i => (keys i).publicKey.bytes)) := by
  intro H
  apply play_from_snapshots layout b A entropy tapes keys traces tables H run
  have apart (i j : Fin users) (different : i ≠ j) (a : Bytes)
      (left : a ∈ (tables i).answers.map Prod.fst) : a ∉ (tables j).answers.map Prod.fst := by
    let e₁ := entropy i
    let e₂ := entropy j
    let node := fun (v : Nat) => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
    have seeds : node e₁.val ≠ node e₂.val := by
      intro eq
      apply distinct i j different
      apply Fin.ext
      change e₁.val % SeedRange = e₂.val % SeedRange
      have bytes := congrArg (fun w : Node => w.val) eq
      change beBytes 16 e₁.val = beBytes 16 e₂.val at bytes
      rw [← seedWordBytes 16 e₁.val,← seedWordBytes 16 e₂.val] at bytes
      have project := congrArg fromBytes bytes
      simpa only [from_beBytes 16 _ (Nat.mod_lt _ (by decide : 0 < 256^16))] using project
    exact key_tables_disjoint (l₁ := layout i) (l₂ := layout j) (run i) (run j) seeds left
  intro i a d cached
  exact show H a = d by unfold H patchPrivate; rw [lookup_union _ tables apart (List.mem_finRange i) cached]; rfl


/-- The shared-table construction can discard repeated public seeds in an
    eight-key deployment at a loss of at most 2^-122. The input is independent
    uniform public seed words, before any signing or oracle queries. -/
theorem eight_public_seed_collision :
    let domain := List.finRange SeedRange
    (Grinding.draws domain 8).countP (fun tape => decide (¬ tape.Nodup)) * 2^122 ≤ domain.length^8 := by
  intro domain
  have one (x : Fin SeedRange) :
      domain.countP (fun k => decide (id k = x)) ≤ 1 := by
    have h := (List.nodup_finRange SeedRange).count (a := x)
    have eq : domain.countP (fun k => decide (id k = x)) = domain.count x := by
      rw [List.count_eq_countP]
      exact List.countP_congr (fun k _ => by simp)
    rw [eq]
    simpa [domain,List.mem_finRange] using Nat.le_of_eq h
  have h := Probability.duplicate_game domain id 8 1 one
  have size : domain.length = 2^128 := by simp [domain,SeedRange]
  simp only [List.map_id,size] at h ⊢
  apply Nat.le_of_mul_le_mul_right (c := 64) _ (by decide)
  rw [Nat.mul_assoc,show (2:Nat)^122 * 64 = 2^128 by decide]
  exact h


end Shrincs.Security.MultiKey
