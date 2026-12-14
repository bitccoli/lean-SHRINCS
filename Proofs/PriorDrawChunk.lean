import Proofs.PriorHitStatelessPublish
import Proofs.PriorDrawGoodFiber
import Proofs.InspectAllOmit
import Proofs.VerifiedReplayDedup

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

private theorem hidden_releaseFor_new_chunk
    (base : Disclosure) (a₀ : Bytes) (d : Digest)
    (past : Trace) (s : Table) (role : Phase) (a : Bytes)
    (hanchor : base past a₀ = false)
    (hnew : hidden (releaseFor a₀ d base) past s role a = true)
    (hold : hidden base past s role a = false) :
    truncate16 d ∈ fullStopChunks a := by
  have hord : ordinary role = true := by
    simp only [hidden, Bool.and_eq_true] at hnew
    exact hnew.1.1
  have hlook : (s.answers.lookup a).isSome = true := by
    simp only [hidden, Bool.and_eq_true] at hnew
    exact hnew.2
  have hrelVisible : visible (releaseFor a₀ d base) past a = false := by
    simp only [hidden, Bool.and_eq_true, Bool.not_eq_true'] at hnew
    exact hnew.1.2
  have hbaseVisible : visible base past a = true := by
    by_cases hv : visible base past a = true
    · exact hv
    · have hfalse : visible base past a = false := Bool.eq_false_iff.mpr hv
      simp [hidden, hord, hlook, hfalse] at hold
  have hpast : past.any (fun e => ordinary e.phase && e.input == a) = false := by
    unfold visible at hrelVisible
    cases h : past.any (fun e => ordinary e.phase && e.input == a) with
    | false => rfl
    | true => simp [h] at hrelVisible
  have hbase : base past a = true := by
    unfold visible at hbaseVisible
    simpa only [hpast, Bool.or_false] using hbaseVisible
  have hrel : releaseFor a₀ d base past a = false := by
    unfold visible at hrelVisible
    simpa only [hpast, Bool.or_false] using hrelVisible
  have hne : a ≠ a₀ := by
    intro eq
    subst a
    rw [hanchor] at hbase
    cases hbase
  by_cases hchunk : truncate16 d ∈ fullStopChunks a
  · exact hchunk
  · simp [releaseFor, hbase, hne, hchunk] at hrel

/-- Tightening disclosure with a hidden draw cannot introduce an earlier
    ordinary hidden stop on an unrelated input: every such new stop contains
    the draw's 16-byte prefix in a counted raw query chunk. -/
theorem jointPublicQueries_releaseFor_contains_chunk_of_hidden
    (base : Disclosure) (a₀ : Bytes) (d : Digest)
    (hanchor : ∀ past, base past a₀ = false)
    {α : Type} (p : Query α) (s : Table) (past : Trace)
    (stopPast : Trace) (stopRole : Phase) (pubA : Bytes)
    (stop : jointStopped base p s past = .hiddenHit stopPast stopRole pubA)
    (chunk : truncate16 d ∈ fullStopChunks pubA) :
    ∃ a ∈ jointPublicQueries (releaseFor a₀ d base) p s past,
      truncate16 d ∈ fullStopChunks a := by
  induction p generalizing s past stopPast stopRole pubA with
  | done _ =>
      simp [jointStopped] at stop
  | ask role a next ih =>
      by_cases hrel : hidden (releaseFor a₀ d base) past s role a = true
      · have hbase : hidden base past s role a = true ∨
          hidden base past s role a = false := by
          cases h : hidden base past s role a <;> simp
        have hchunk : truncate16 d ∈ fullStopChunks a := by
          rcases hbase with hb | hb
          · simp only [jointStopped, hb] at stop
            cases stop
            exact chunk
          · exact hidden_releaseFor_new_chunk base a₀ d past s role a
              (hanchor past) hrel hb
        refine ⟨a, ?_, hchunk⟩
        simp [jointPublicQueries, hrel]
      · have hrelFalse : hidden (releaseFor a₀ d base) past s role a = false :=
          Bool.eq_false_iff.mpr hrel
        have hbaseFalse : hidden base past s role a = false := by
          by_cases hb : hidden base past s role a = true
          · have hb' : hidden (releaseFor a₀ d base) past s role a = true := by
              simp only [hidden, Bool.and_eq_true, Bool.not_eq_true'] at hb ⊢
              rcases hb with ⟨⟨hr, hv⟩, hl⟩
              refine ⟨⟨hr, ?_⟩, hl⟩
              unfold visible at hv ⊢
              cases hp : past.any (fun e => ordinary e.phase && e.input == a) with
              | true => simp [hp] at hv
              | false =>
                  have hba : base past a = false := by simpa [hp] using hv
                  simp [releaseFor, hp, hba]
            exact False.elim (hrel hb')
          · exact Bool.eq_false_iff.mpr hb
        simp only [jointStopped, hbaseFalse] at stop
        by_cases hpre : prequeryReuse past role a = true
        · simp [hpre] at stop
        · have hpreFalse : prequeryReuse past role a = false :=
            Bool.eq_false_iff.mpr hpre
          simp only [hpreFalse] at stop
          cases hans : s.answer a with
          | none => simp [hans] at stop
          | some pair =>
              rcases pair with ⟨reply, nextS⟩
              simp only [hans] at stop
              obtain ⟨a', member, hit⟩ :=
                ih reply nextS (⟨role,a,reply⟩ :: past)
                  stopPast stopRole pubA stop chunk
              refine ⟨a', ?_, hit⟩
              simp only [jointPublicQueries, hrelFalse, hpreFalse, hans]
              cases hr : ordinary role
              · exact member
              · exact List.mem_cons_of_mem _ member

/-- A fresh ordinary row that occurs in the base stopped query list is
    retained under `releaseFor`, unless an earlier newly hidden row already
    exposes the same draw chunk. This formulation handles a later private
    prequery-reuse stop without reasoning at that later clock. -/
theorem jointPublicQueries_releaseFor_contains_chunk_of_entry
    (base : Disclosure) (a₀ : Bytes) (d : Digest)
    {α : Type} (p : Query α) (s last : Table) (past tr : Trace) (val : α)
    (hrun : p.sample s = some (val, tr, last))
    (trBefore trAfter : Trace) (pubEntry : Entry)
    (hsplit : tr = trBefore ++ pubEntry :: trAfter)
    (hord : ordinary pubEntry.phase = true)
    (hchunk : truncate16 d ∈ fullStopChunks pubEntry.input)
    (hmemBase : pubEntry.input ∈ jointPublicQueries base p s past)
    (hfresh : pubEntry.input ∉
      (trBefore.filter (fun e => ordinary e.phase)).map Entry.input)
    (hanchor : ∀ past', past'.length ≤ past.length + trBefore.length →
      base past' a₀ = false) :
    ∃ a ∈ jointPublicQueries (releaseFor a₀ d base) p s past,
      truncate16 d ∈ fullStopChunks a := by
  induction p generalizing s last past tr val trBefore trAfter pubEntry with
  | done _ =>
      cases hrun
      simp at hsplit
  | ask role a next ih =>
      simp only [Query.sample, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at hrun
      obtain ⟨⟨reply, nextS⟩, hans, ⟨value, tail, final⟩, htail, eq⟩ := hrun
      cases eq
      cases trBefore with
      | nil =>
          simp only [List.nil_append] at hsplit
          have hhead := (List.cons.inj hsplit).1
          have hain : a = pubEntry.input := by
            exact congrArg Entry.input hhead
          have hordRole : ordinary role = true := by
            have h := congrArg (fun e : Entry => ordinary e.phase) hhead
            exact h.trans hord
          have hchunkA : truncate16 d ∈ fullStopChunks a := by
            rw [hain]
            exact hchunk
          by_cases hrel : hidden (releaseFor a₀ d base) past s role a = true
          · refine ⟨a, ?_, hchunkA⟩
            simp [jointPublicQueries, hrel]
          · have hrelFalse : hidden (releaseFor a₀ d base) past s role a = false :=
              Bool.eq_false_iff.mpr hrel
            have hpre : prequeryReuse past role a = false := by
              simp [prequeryReuse, hordRole]
            refine ⟨a, ?_, hchunkA⟩
            simp [jointPublicQueries, hrelFalse, hpre, hans, hordRole]
      | cons head rest =>
          simp only [List.cons_append] at hsplit
          have hhead : head = ⟨role, a, reply⟩ := (List.cons.inj hsplit).1.symm
          have hsplitTail : tail = rest ++ pubEntry :: trAfter :=
            (List.cons.inj hsplit).2
          have hne : ordinary role = true → a ≠ pubEntry.input := by
            intro hr heq
            apply hfresh
            simp [hhead, hr, heq]
          have hbaseFalse : hidden base past s role a = false := by
            by_cases hb : hidden base past s role a = true
            · have hr : ordinary role = true := by
                simp only [hidden, Bool.and_eq_true] at hb
                exact hb.1.1
              have hm : pubEntry.input = a := by
                simpa [jointPublicQueries, hb] using hmemBase
              exact False.elim ((hne hr) hm.symm)
            · exact Bool.eq_false_iff.mpr hb
          by_cases hrel : hidden (releaseFor a₀ d base) past s role a = true
          · have hchunkA := hidden_releaseFor_new_chunk base a₀ d past s role a
              (hanchor past (by simp)) hrel hbaseFalse
            refine ⟨a, ?_, hchunkA⟩
            simp [jointPublicQueries, hrel]
          · have hrelFalse : hidden (releaseFor a₀ d base) past s role a = false :=
              Bool.eq_false_iff.mpr hrel
            have hpreFalse : prequeryReuse past role a = false := by
              by_cases hp : prequeryReuse past role a = true
              · simp [jointPublicQueries, hbaseFalse, hp] at hmemBase
              · exact Bool.eq_false_iff.mpr hp
            have hmemTail : pubEntry.input ∈
                jointPublicQueries base (next reply) nextS
                  (⟨role, a, reply⟩ :: past) := by
              simp only [jointPublicQueries, hbaseFalse, hpreFalse, hans] at hmemBase
              cases hr : ordinary role with
              | false =>
                  simpa only [hr, Bool.false_eq_true, ↓reduceIte] using hmemBase
              | true =>
                  simp only [hr, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
                    at hmemBase
                  rcases hmemBase with eq | mem
                  · exact False.elim ((hne hr) eq.symm)
                  · exact mem
            have hfreshTail : pubEntry.input ∉
                (rest.filter (fun e => ordinary e.phase)).map Entry.input := by
              intro mem
              apply hfresh
              simp only [List.filter_cons, hhead]
              cases hr : ordinary role <;> simp [hr, mem]
            have hanchorTail : ∀ past',
                past'.length ≤ (⟨role, a, reply⟩ :: past).length + rest.length →
                base past' a₀ = false := by
              intro past' hlen
              apply hanchor past'
              simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm,
                Nat.add_left_comm] using hlen
            obtain ⟨a', hmem, hh⟩ := ih reply nextS final
              (⟨role, a, reply⟩ :: past) tail value htail
              rest trAfter pubEntry hsplitTail hord hchunk hmemTail hfreshTail hanchorTail
            refine ⟨a', ?_, hh⟩
            simp only [jointPublicQueries, hrelFalse, hpreFalse, hans]
            cases hr : ordinary role
            · exact hmem
            · exact List.mem_cons_of_mem _ hmem

/-- The sampled Bitcoin game instance of the entry lemma. It isolates the
    remaining work to proving that the published-signature schedule keeps
    `firstInput` unreleased through the earlier public entry. -/
theorem sampled_prior_entry_releaseFor_contains_chunk
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ =
      some ((pk, some (t, x, true)), tr, last))
    (pubBefore : Trace) (pubEntry : Entry) (pubAfter : Trace)
    (split : tr = pubBefore ++ pubEntry :: pubAfter)
    (ordinaryEntry : ordinary pubEntry.phase = true)
    (member : pubEntry.input ∈ sampledJointQueries l b A e r ds)
    (fresh : pubEntry.input ∉
      (pubBefore.filter (fun row => ordinary row.phase)).map Entry.input)
    (firstInput : Bytes) (d : Digest)
    (chunk : truncate16 d ∈ fullStopChunks pubEntry.input)
    (anchor : letI : HashSemantics := world last
      ∀ past, past.length ≤ pubBefore.length →
        released pk (bitcoinSchedule l b A e r) past firstInput = false) :
    letI : HashSemantics := world last
    ∃ a ∈ jointPublicQueries
      (releaseFor firstInput d (released pk (bitcoinSchedule l b A e r)))
      (game l b A e r) ⟨[], ds⟩ [],
      truncate16 d ∈ fullStopChunks a := by
  letI : HashSemantics := world last
  have member' : pubEntry.input ∈ jointPublicQueries
      (released pk (bitcoinSchedule l b A e r))
      (game l b A e r) ⟨[], ds⟩ [] := by
    rw [← sampledJointQueries_of_winning_run run]
    exact member
  exact jointPublicQueries_releaseFor_contains_chunk_of_entry
    (released pk (bitcoinSchedule l b A e r)) firstInput d
    (game l b A e r) ⟨[], ds⟩ last [] tr
    (pk, some (t, x, true)) run pubBefore pubAfter pubEntry
    split ordinaryEntry chunk member' fresh (by
      intro past hp
      apply anchor past
      simpa using hp)

/-- A response schedule cannot release an input before a clock if every
    response at or before that clock omits it from inspection and grinding. -/
theorem released_false_through_clock [HashSemantics]
    (pk : StatefulPublicKey) (events : Schedule) (a : Bytes) (clock : Nat)
    (noReplay : ∀ ev ∈ events, ev.1 ≤ clock →
      ∀ z, signed ev = some z →
        a ∉ inputs evalHash (inspect pk z) ∧ publicGrind pk z a = false)
    (past : Trace) (pastLe : past.length ≤ clock) :
    released pk events past a = false := by
  cases h : released pk events past a with
  | false => rfl
  | true =>
      obtain ⟨ev, evMem, evClock, z, signedZ, replay⟩ :=
        (released_iff pk events past a).mp h
      have no := noReplay ev evMem (Nat.le_trans evClock pastLe) z signedZ
      rcases replay with inInspect | inGrind
      · exact False.elim (no.1 inInspect)
      · exact False.elim (by rw [no.2] at inGrind; cases inGrind)

end Shrincs.Security.ROM.FirstHidden
