import Proofs.HiddenChronology
import Proofs.KeyPrediction
import Proofs.ReplayPhase

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

attribute [local irreducible] game Oracle.generateKey

/-- A candidate's eligible input appears in the public replay portion of the
    audited SHRINCS game, including the WOTS steps inside a compressed gate. -/
theorem candidate_public {l b} {A : Adversary n} {e r ds pk t x tr last a}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some ((pk,some (t,x,true)),tr,last))
    (mem : a ∈ inputs (world last).digest (inspect pk x)) :
    ∃ entry ∈ tr, ordinary entry.phase = true ∧ entry.input = a := by
  letI := world last
  obtain ⟨z,hm,eq⟩ := List.mem_map.mp mem
  have hz := inspect_public pk x evalHash z hm
  have replay : z ∈ ((inspectAll pk (x::t.issued)).audit evalHash).2 := by
    simp only [inspectAll,audit_bind]
    exact List.mem_append_left _ hm
  let gen := keyProgram l e
  let act := fun (k : StatefulSecretKey) => interact k b (b.stateful+b.stateless+b.hash+1) {} (A r k.publicKey.bytes)
  let program := gen >>= fun k => act k >>= finish k.publicKey
  have audit : program.audit evalHash = ((pk,some (t,x,true)),tr) := by
    simpa only [program,gen,act,game,keyProgram,evalHash] using sampled_audit run
  have result := congrArg Prod.fst audit
  change (program.audit evalHash).1 = (pk,some (t,x,true)) at result
  rw [audit_read] at result
  simp only [program,read_bind,finish_read,Prod.mk.injEq] at result
  obtain ⟨hk,ho⟩ := result
  have trace := congrArg Prod.snd audit
  change (program.audit evalHash).2 = tr at trace
  simp only [program,audit_bind,ho,hk,finish,pure,Query.audit,List.append_nil] at trace
  refine ⟨z,?_,by simp [hz,ordinary],eq⟩
  rw [← trace]
  exact List.mem_append_right _ (List.mem_append_right _ replay)

/-- This partitions the residual operand match by its first public use.
    Prequeries and previously released inputs require different reductions
    from a query that names an unreleased cached operand. -/
theorem no_hit_operand_origin {l b} {A : Adversary n} {e r ds pk t x tr last}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some ((pk,some (t,x,true)),tr,last))
    (op : operand (pk,some (t,x,true)) tr last = true)
    (no : actualHit l b A e r ds = false) :
    letI := world last
    let release := released pk (bitcoinSchedule l b A e r)
    ∃ o a y before entry after, opening pk x = some o ∧ y ∈ exposedTargets pk t ∧
    Eligible pk t o a y ∧ (∃ producer ∈ produces tr y, producer.input = a) ∧
      (∀ producer ∈ produces tr y, producer.input = a) ∧
      tr = before ++ entry::after ∧ truncate16 entry.output = y ∧
      ordinary entry.phase = true ∧
      entry.input = a ∧ (a ∉ before.map Entry.input ∨ release before.reverse a = true) := by
  classical
  letI := world last
  let release := released pk (bitcoinSchedule l b A e r)
  change _ = false at no
  simp only [actualHit,run,Option.any_some] at no
  have done : stopped true release (game l b A e r) ⟨[],ds⟩ [] =
      .done (pk,some (t,x,true)) (tr.reverse ++ []) := by
    rcases sample_prefix run release [] with ok | ⟨_,_,_,_,_,_,hit⟩
    · exact ok
    · rw [hit] at no
      contradiction
  have clean := (clear_iff_no_hit release run (past := []) (by simp)).mpr done
  obtain ⟨o,opened,y,target,z,producer,eligible,unique⟩ : OperandMatch pk t x tr := by
    simpa [operand] using op
  have member := eligible_input opened eligible
  obtain ⟨prior,here,after,splitTrace,role,eq,first⟩ :=
    first_public_split (candidate_public run member)
  have valid : clear release [] (prior ++ here::after) := splitTrace ▸ clean
  have choice := first_public_use release valid role (fun p hp h => first p hp (h.trans eq))
  have hereMem : here ∈ tr := by rw [splitTrace]; simp
  have sameOutput : here.output = z.output :=
    repeated_inputs run hereMem (List.mem_filter.mp producer).1 eq
  have outputMatch : truncate16 here.output = y := by
    rw [sameOutput]
    exact of_decide_eq_true (List.mem_filter.mp producer).2
  exact ⟨o,z.input,y,prior,here,after,opened,target,eligible,
    ⟨z,producer,rfl⟩,fun v hv => unique v hv,splitTrace,outputMatch,role,eq,
    by simpa [eq] using choice⟩

end Shrincs.Security.ROM.FirstHidden
