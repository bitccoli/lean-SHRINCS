import Proofs.ResidualSplit
import Proofs.TargetOrigins
import Proofs.KeygenPhase

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
attribute [local irreducible] game keyFromTape

/-- A fixed raw operand's first trace use is an ordinary query. -/
def FirstOrdinaryOperand (tr : Trace) (a : Bytes) : Prop :=
  ∃ before entry after, tr = before ++ entry :: after ∧
    ordinary entry.phase = true ∧ entry.input = a ∧
    a ∉ before.map Entry.input

/-- The target of a fresh public operand query must have been produced by an
    honest invocation of that same raw input. The fresh witness retains the
    unique-producer property from the actual operand event. -/
theorem fresh_prequery_honest_input
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (fresh : FreshPrequery pk t x tr last) :
    letI : HashSemantics := world last
    ∃ o a y, opening pk x = some o ∧ y ∈ exposedTargets pk t ∧
      Eligible pk t o a y ∧ HonestInput (keyProgram l e) t a ∧
      ∃ before entry after, tr = before ++ entry::after ∧
        ordinary entry.phase = true ∧ entry.input = a ∧
        a ∉ before.map Entry.input := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,before,entry,after,opened,target,eligible,producer,unique,
    split,outputMatch,role,input,freshBefore⟩ := fresh
  have audited := sampled_audit run
  have result : (game l b A e r).read evalHash =
      (pk,some (t,x,true)) := by
    rw [← audit_read]
    exact congrArg Prod.fst audited
  obtain ⟨v,mem,source,targetEq⟩ := target_origin result y target
  have traceEq : ((game l b A e r).audit evalHash).2 = tr :=
    congrArg Prod.snd audited
  have memTrace : v ∈ tr.map Entry.input := by
    rw [← traceEq]
    exact mem
  obtain ⟨row,rowMem,rowInput⟩ := List.mem_map.mp memTrace
  have rowOutput : truncate16 row.output = y := by
    have consistent := audit_consistent evalHash (game l b A e r) row
      (by rw [traceEq]; exact rowMem)
    change truncate16 (evalHash v) = y at targetEq
    rw [← rowInput] at targetEq
    exact consistent ▸ targetEq
  have rowProducer : row ∈ produces tr y :=
    List.mem_filter.mpr ⟨rowMem,decide_eq_true rowOutput⟩
  have same : row.input = a := unique row rowProducer
  refine ⟨o,a,y,opened,target,eligible,?_,before,entry,after,
    split,role,input,freshBefore⟩
  have va : v = a := rowInput.symm.trans same
  simpa [va] using source

/-- A private prefix lies before the first public row in a trace. -/
private theorem private_prefix_before
    {pref suffix before after : Trace} {entry : Entry}
    (split : pref ++ suffix = before ++ entry::after)
    (priv : ∀ row ∈ pref, ordinary row.phase = false)
    (pub : ordinary entry.phase = true) :
    ∀ row ∈ pref, row ∈ before := by
  induction pref generalizing before with
  | nil => simp
  | cons head tail ih =>
    cases before with
    | nil =>
      have headEq : head = entry := by
        have eq : head :: (tail ++ suffix) = entry :: after := by simpa using split
        exact (List.cons.inj eq).1
      have bad := priv head List.mem_cons_self
      rw [headEq,pub] at bad
      contradiction
    | cons prior rest =>
      have headEq : head = prior := List.cons.inj split |>.1
      have tailEq : tail ++ suffix = rest ++ entry::after := List.cons.inj split |>.2
      intro row member
      rcases List.mem_cons.mp member with rfl | later
      · exact List.mem_cons.mpr (Or.inl headEq)
      · exact List.mem_cons_of_mem _ (ih tailEq (fun v hv => priv v (List.mem_cons_of_mem _ hv)) row later)

/-- The key-generation calls are a prefix of the actual audited game. -/
private theorem game_keygen_audit_prefix
    [HashSemantics]
    (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n) :
    ∃ suffix,
      ((game l b A e r).audit evalHash).2 =
        ((keyProgram l e).audit evalHash).2 ++ suffix := by
  unfold game keyProgram
  rw [audit_bind]
  exact ⟨_,rfl⟩

private theorem keyProgram_private
    [HashSemantics]
    (l : Layout) (e : Fin (2^384)) :
    ∀ row ∈ ((keyProgram l e).audit evalHash).2,
      ordinary row.phase = false := by
  intro row member
  unfold keyProgram at member
  have phase := Shared.phase_generate_key .keygen
    (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node)
    (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node)
    (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node)
    l evalHash row member
  rw [phase]
  rfl

/-- The first public use of a raw input cannot be a key-generation call. -/
private theorem first_public_not_keygen
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    {a : Bytes} {before after : Trace} {entry : Entry}
    (split : tr = before ++ entry::after)
    (role : ordinary entry.phase = true)
    (freshBefore : a ∉ before.map Entry.input) :
    letI : HashSemantics := world last
    a ∉ inputs evalHash (keyProgram l e) := by
  letI : HashSemantics := world last
  have audited := sampled_audit run
  have traceEq : ((game l b A e r).audit evalHash).2 = tr :=
    congrArg Prod.snd audited
  obtain ⟨suffix,whole⟩ := game_keygen_audit_prefix l b A e r
  intro belongs
  obtain ⟨row,rowMem,rowInput⟩ := List.mem_map.mp belongs
  have beforeMem := private_prefix_before
    (whole.symm.trans traceEq |>.trans split) (keyProgram_private l e) role row rowMem
  exact freshBefore (List.mem_map.mpr ⟨row,beforeMem,rowInput⟩)

/-- A fresh public operand query cannot name a key-generation input. -/
theorem fresh_prequery_not_keygen
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (fresh : FreshPrequery pk t x tr last) :
    letI : HashSemantics := world last
    ∃ a before entry after,
      tr = before ++ entry::after ∧ ordinary entry.phase = true ∧
      entry.input = a ∧ a ∉ before.map Entry.input ∧
      a ∉ inputs evalHash (keyProgram l e) := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,before,entry,after,opened,target,eligible,producer,_,
    split,outputMatch,role,input,freshBefore⟩ := fresh
  exact ⟨a,before,entry,after,split,role,input,freshBefore,
    first_public_not_keygen run split role freshBefore⟩

/-- In a fresh residual, the target's honest source is either a
    signing call or an inspection of an issued signature. Key generation is
    excluded by the actual execution order. -/
theorem fresh_prequery_postkey_origin
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (fresh : FreshPrequery pk t x tr last) :
    letI : HashSemantics := world last
    ∃ o a y, opening pk x = some o ∧
      y ∈ exposedTargets pk t ∧ Eligible pk t o a y ∧
      a ∉ inputs evalHash (keyProgram l e) ∧
      ((∃ z ∈ t.issued, ∃ q rand,
      let k := (keyProgram l e).read evalHash
      let p := Oracle.sign (query .signing) z.message z.context k q rand
      p.read evalHash = .ok z.signature ∧ a ∈ inputs evalHash p) ∨
      a ∈ inputs evalHash
        (inspectAll ((keyProgram l e).read evalHash).publicKey t.issued)) ∧
      FirstOrdinaryOperand tr a := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,opened,target,eligible,source,before,entry,after,
    split,role,input,freshBefore⟩ :=
    fresh_prequery_honest_input run fresh
  have notKeygen := first_public_not_keygen run split role freshBefore
  rcases source with keygen | postkey
  · exact False.elim (notKeygen keygen)
  · exact ⟨o,a,y,opened,target,eligible,notKeygen,postkey,
      before,entry,after,split,role,input,freshBefore⟩

end Shrincs.Security.ROM.FirstHidden
