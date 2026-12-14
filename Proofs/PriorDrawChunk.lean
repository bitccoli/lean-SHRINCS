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

section
attribute [local irreducible] Oracle.generateKey Oracle.verify Oracle.sign

private theorem notDoneOfStop {o : JointOutcome α} (h : o.isStop = true) :
    ∀ v past, o ≠ .done v past := by
  rintro v past rfl
  cases h

private theorem splitSample {p : Query α} {f : α → Query β}
    {s last : Table} {tr : Trace} {out : β}
    (h : (p >>= f).sample s = some (out,tr,last)) :
    ∃ v front mid back, p.sample s = some (v,front,mid) ∧
      (f v).sample mid = some (out,back,last) ∧ tr = front ++ back := by
  rw [sample_bind_trace] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨v,front,mid⟩,hp,⟨_,back,_⟩,hf,eq⟩ := h
  cases eq
  exact ⟨v,front,mid,back,hp,hf,rfl⟩

/-- A publication that shortens the query list leaves all ordinary rows
    of a trace prefix ending strictly after the protected clock. -/
private theorem until_or_cut [HashSemantics] (rel : Disclosure) (v : Node)
    (k : StatefulSecretKey) (b : Budget) (clock : Nat)
    (fuel : Nat) (t : Transcript) (prog : Program) (s : Table) (past : Trace)
    {out : Option (Transcript × Triple × Bool)} {tr : Trace} {last : Table}
    (hs : (interact k b fuel t prog).sample s = some (out,tr,last))
    (agree : ∀ row ∈ tr, evalHash row.input = row.output)
    (safe : ∀ ev ∈ responses k b fuel t prog past.length, ev.1 ≤ clock →
      ∀ z, signed ev = some z → v ∉ sigNodes z.signature) :
    let qs := jointPublicQueriesUntilPublish rel v k b fuel t prog s past
    qs = jointPublicQueries rel (interact k b fuel t prog) s past ∨
      ∃ cut : Trace, cut <+: tr ∧ clock < past.length + cut.length ∧
        qs = ordinaryInputs cut := by
  induction fuel generalizing t prog s past tr with
  | zero => exact Or.inl rfl
  | succ n ih =>
    cases prog with
    | finish => exact Or.inl rfl
    | hash a next =>
      simp only [interact, jointPublicQueriesUntilPublish] at hs ⊢
      by_cases over : t.direct + Cost.blocks a.length > b.hash
      · simp only [over, ↓reduceIte]; exact Or.inl rfl
      simp only [over, ↓reduceIte, query, Bind.bind, Query.bind, jointPublicQueries] at hs ⊢
      by_cases hit : hidden rel past s .direct a = true
      · simp [hit]
      have noRe : prequeryReuse past .direct a = false := by simp [prequeryReuse,ordinary]
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at hs
      obtain ⟨⟨d,u⟩,ans,⟨_,tail,_⟩,sub,eq⟩ := hs
      cases eq
      have he : evalHash a = d := agree _ List.mem_cons_self
      simp only [responses,Nat.le_of_not_gt over,↓reduceIte,he] at safe
      simp only [hit,noRe,Bool.false_eq_true,↓reduceIte,ans,ordinary]
      rcases ih _ _ u (⟨.direct,a,d⟩ :: past) sub
          (fun row m => agree row (List.mem_cons_of_mem _ m))
          (fun ev m => safe ev (List.mem_cons_of_mem _ m)) with same | ⟨cut,pre,lt,hq⟩
      · exact Or.inl (congrArg (List.cons a) same)
      · refine Or.inr ⟨⟨.direct,a,d⟩ :: cut,List.cons_prefix_cons.mpr ⟨rfl,pre⟩,?_,
          congrArg (List.cons a) hq⟩
        simp only [List.length_cons] at lt ⊢
        omega
    | sign req next =>
      generalize hr : (if req.reserve then Wallet.reserve k.layout t.wallet
        else (t.wallet,none)) = res
      simp only [interact, jointPublicQueriesUntilPublish, responses, hr] at safe hs ⊢
      by_cases over : t.stateful + res.2.isSome.toNat > b.stateful ||
                      t.stateless + res.2.isNone.toNat > b.stateless
      · simp only [over, ↓reduceIte]; exact Or.inl rfl
      simp only [over, Bool.false_eq_true, ↓reduceIte] at safe hs ⊢
      let p := Oracle.sign (query .signing) req.message req.context k
        (res.2.map (·.counter)) req.randomness
      obtain ⟨ans,front,u,back,hp,sub,rfl⟩ := splitSample hs
      have priv : PrivOnly p := privOnly_sign ..
      rcases joint_sample_stop_or_done rel hp past with stop | done
      · rw [jointPublicQueries_priv_bind_not_done rel priv _ s past (notDoneOfStop stop)]
        simp only [hp]
        cases hj : jointStopped rel p s past <;>
          first | exact Or.inl rfl | exact (notDoneOfStop stop _ _ hj).elim
      rw [jointPublicQueries_priv_bind_completed rel priv _ s u past front ans hp done]
      have aud : p.audit evalHash = (ans,front) :=
        audit_of_sample hp evalHash (fun row m => agree row (List.mem_append_left _ m))
      have ha : Shrincs.sign req.message req.context k.bytes
          (res.2.map (·.counter)) req.randomness = ans := by
        have rd : p.read evalHash = ans := by rw [← audit_read,aud]
        rw [Shared.read_sign,Oracle.sign_sha256] at rd
        exact rd
      have nil : ordinaryInputs front = [] := by
        simpa only [aud] using privOnly_audit_ordinary_nil evalHash priv
      have len : (front.reverse ++ past).length = past.length + front.length := by
        simp [Nat.add_comm]
      simp only [p] at aud
      simp only [ha,aud] at safe
      simp only [hp,done]
      by_cases publish : ∃ sig, ans = .ok sig ∧ v ∈ sigNodes sig
      · obtain ⟨sig,rfl,mem⟩ := publish
        have lt : clock < past.length + front.length :=
          Nat.lt_of_not_ge fun le => safe _ List.mem_cons_self le
            ⟨req.context,req.message,sig⟩ rfl mem
        exact Or.inr ⟨front,List.prefix_append ..,lt,by simp [mem,nil]⟩
      rcases ih _ _ u (front.reverse ++ past) sub
          (fun row m => agree row (List.mem_append_right _ m))
          (by rw [len]; exact fun ev m => safe ev (List.mem_cons_of_mem _ m)) with
          same | ⟨cut,pre,lt,hq⟩
      · left
        cases ans with
        | error => exact same
        | ok sig =>
          have nh : v ∉ sigNodes sig := fun mem => publish ⟨sig,rfl,mem⟩
          simpa only [nh,decide_false,Bool.false_eq_true,↓reduceIte] using same
      · obtain ⟨rest,rfl⟩ := pre
        refine Or.inr ⟨front ++ cut,⟨rest,List.append_assoc ..⟩,?_,?_⟩
        · rw [len] at lt
          simpa only [List.length_append,Nat.add_assoc] using lt
        rw [ordinaryInputs_append,nil,List.nil_append]
        cases ans with
        | error => exact hq
        | ok sig =>
          have nh : v ∉ sigNodes sig := fun mem => publish ⟨sig,rfl,mem⟩
          simpa only [nh,decide_false,Bool.false_eq_true,↓reduceIte] using hq

private theorem game_agrees {p : Query α} {s last : Table} {out : α} {tr : Trace}
    (hs : p.sample s = some (out,tr,last)) :
    letI : HashSemantics := world last
    ∀ row ∈ tr, evalHash row.input = row.output := by
  intro row m
  change (last.answers.lookup row.input).getD _ = row.output
  rw [(sample_lookup hs).1 row m]
  rfl

/-- A base stop excludes issued replay. Candidate inspection only repeats
    the successful verifier's ordinary inputs. -/
private theorem base_member_interaction
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (hs : (game l b A e r).sample ⟨[],ds⟩ = some ((pk,some (t,x,true)),tr,last))
    (stop : letI : HashSemantics := world last
      (jointStopped (released pk (bitcoinSchedule l b A e r))
        (game l b A e r) ⟨[],ds⟩ []).isStop = true)
    {a : Bytes} (m : a ∈ sampledJointQueries l b A e r ds) :
    letI : HashSemantics := world last
    let k := keyFromTape l e
    a ∈ ordinaryInputs ((interact k b (b.stateful+b.stateless+b.hash+1) {}
      (A r k.publicKey.bytes)).audit evalHash).2 := by
  letI : HashSemantics := world last
  let k := keyFromTape l e
  let fuel := b.stateful+b.stateless+b.hash+1
  let prog := A r k.publicKey.bytes
  let act := interact k b fuel {} prog
  rw [sampledJointQueries_of_winning_run hs,
    sampled_winning_joint_stop_queries_before_issued hs stop] at m
  obtain ⟨pre,_,_,hp,_,split⟩ := sampled_game_before_issued_replay_split hs
  have aud := audit_of_sample hp evalHash
    (fun row mem => game_agrees hs row (by rw [split]; exact List.mem_append_left _ mem))
  have h : a ∈ ordinaryInputs ((gameBeforeIssued l b A e r).audit evalHash).2 := by
    rw [aud]
    exact (jointPublicQueries_prefix_sample _ hp).subset m
  have rd : (game l b A e r).read evalHash = (pk,some (t,x,true)) := by
    rw [← audit_read]
    exact congrArg Prod.fst (sampled_audit hs)
  rw [ROM.result,Shared.experiment_result] at rd
  obtain ⟨⟨u,y⟩,played,eq⟩ := Option.map_eq_some_iff.mp (Prod.mk.inj rd).2
  obtain ⟨rfl,rfl,ok⟩ := (show u = t ∧ y = x ∧ Shrincs.verify y.message y.signature
      y.context k.publicKey.bytes = true by simpa only [Prod.mk.injEq] using eq)
  have result : act.read evalHash = some (u,y,true) := by
    unfold act
    rw [Shared.interact_result]
    change (play l b A e r).map _ = _
    rw [played]
    simp only [Option.map_some,ok]
  have valid : (Oracle.verify (query .verification) y.message y.signature
      y.context k.publicKey.bytes).read evalHash = true := by
    rw [Shared.read_verify,Oracle.verify_sha256]
    exact ok
  rw [gameBeforeIssued_ordinary_inputs_of_success l b A e r u y result] at h
  rcases List.mem_append.mp h with inside | replay
  · exact inside
  have ord := interact_ordinary_inputs k b fuel {} prog 0
  change ordinaryInputs (act.audit evalHash).2 = _ ++ candidateVerifyInputs k (act.read evalHash) at ord
  rw [result] at ord
  change a ∈ ordinaryInputs (act.audit evalHash).2
  rw [ord]
  exact List.mem_append_right _ (verified_inspection_inputs_subset _ _ valid replay)

private theorem ordinary_of_cut {tr before after cut : Trace} {row : Entry}
    (split : tr = before ++ row :: after) (ord : ordinary row.phase = true)
    (pre : cut <+: tr) (lt : before.length < cut.length) :
    row.input ∈ ordinaryInputs cut := by
  have h : before ++ [row] <+: tr := by rw [split]; exact ⟨after, List.append_assoc ..⟩
  have h' := List.prefix_of_prefix_length_le h pre (by simpa using Nat.succ_le_of_lt lt)
  exact List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨h'.subset (by simp),ord⟩,rfl⟩

/-- The time bound includes signatures returned at the clock immediately
    preceding the ordinary row. No hypothesis is needed for later signatures. -/
theorem qs_prior_contains_chunk
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (hs : (game l b A e r).sample ⟨[],ds⟩ = some ((pk,some (t,x,true)),tr,last))
    {idx : Nat} {pref : DrawPrefix} {d : Digest}
    (slot : ds[idx]? = some d)
    (draw : beforeFreshDraw (game l b A e r) ⟨[],ds⟩ idx = some pref)
    {before after : Trace} {row : Entry}
    (split : tr = before ++ row :: after) (ord : ordinary row.phase = true)
    (member : row.input ∈ sampledJointQueries l b A e r ds)
    (fresh : row.input ∉ ordinaryInputs before)
    (chunk : truncate16 d ∈ fullStopChunks row.input)
    (stop : letI : HashSemantics := world last
      (jointStopped (released pk (bitcoinSchedule l b A e r))
        (game l b A e r) ⟨[],ds⟩ []).isStop = true)
    (anchor : letI : HashSemantics := world last
      ∀ past, past.length ≤ before.length →
        released pk (bitcoinSchedule l b A e r) past pref.input = false)
    (safe : letI : HashSemantics := world last
      ∀ ev ∈ bitcoinSchedule l b A e r, ev.1 ≤ before.length →
        ∀ z, signed ev = some z → truncate16 d ∉ sigNodes z.signature) :
    truncate16 d ∈ alignedFullStopChunks (qs_prior l b A e r idx ds) := by
  letI : HashSemantics := world last
  let k := keyFromTape l e
  let fuel := b.stateful+b.stateless+b.hash+1
  let prog := A r k.publicKey.bytes
  let act := interact k b fuel {} prog
  let rel := releaseFor pref.input d (released k.publicKey (bitcoinSchedule l b A e r))
  obtain ⟨key,gen,s,body,u,out,fin,hg,hi,_,eq,_,_⟩ := sampled_game_sign_segments hs
  change (keyProgram l e).sample ⟨[],ds⟩ = some (key,gen,s) at hg
  have ag := game_agrees hs
  rw [eq] at ag
  have ga := audit_of_sample hg evalHash (fun row m =>
    ag row (List.mem_append_left _ (List.mem_append_left _ m)))
  have keyEq : key = k := by
    have rd : (keyProgram l e).read evalHash = key := by rw [← audit_read,ga]
    rw [keyProgram,Shared.read_generateKey,Oracle.generateKey_sha256] at rd
    exact rd.symm
  subst key
  change act.sample s = some (out,body,u) at hi
  have agree : ∀ row ∈ body, evalHash row.input = row.output :=
    fun row m => ag row (List.mem_append_left _ (List.mem_append_right _ m))
  have priv : PrivOnly (keyProgram l e) := privOnly_generateKey _ _ _ l
  have safe' : ∀ ev ∈ responses k b fuel {} prog gen.reverse.length, ev.1 ≤ before.length →
      ∀ z, signed ev = some z → truncate16 d ∉ sigNodes z.signature := by
    rw [List.length_reverse, ← show ((keyProgram l e).audit evalHash).2.length =
      gen.length by rw [ga]]
    exact safe
  simp only [qs_prior,slot,hs,draw,hg]
  change truncate16 d ∈ alignedFullStopChunks
    (jointPublicQueriesUntilPublish rel (truncate16 d) k b fuel {} prog s gen.reverse)
  rcases until_or_cut rel (truncate16 d) k b before.length fuel {} prog s gen.reverse
      hi agree safe' with same | ⟨cut,pre,lt,hq⟩
  · rw [same]
    rcases joint_sample_stop_or_done rel hi gen.reverse with hit | done
    · obtain ⟨a,mem,ha⟩ := sampled_prior_entry_releaseFor_contains_chunk hs before row after
        split ord member fresh pref.input d chunk anchor
      rw [sampled_game_public_key hs] at mem
      change a ∈ jointPublicQueries rel (keyProgram l e >>= fun key =>
        interact key b fuel {} (A r key.publicKey.bytes) >>= finish key.publicKey) ⟨[],ds⟩ [] at mem
      have gd := privOnly_joint_done_no_public rel priv (past := []) (fun _ h => by cases h) hg
      rw [jointPublicQueries_priv_bind_completed rel priv _ _ _ _ _ _ hg gd,
        List.append_nil, jointPublicQueries_bind_not_done rel act _ _ _ (notDoneOfStop hit)] at mem
      exact List.mem_flatMap.mpr ⟨a,List.mem_eraseDups.mpr mem,ha⟩
    · have m := base_member_interaction hs stop member
      change row.input ∈ ordinaryInputs (act.audit evalHash).2 at m
      rw [audit_of_sample hi evalHash agree] at m
      rw [jointPublicQueries_done_eq_trace rel act _ _ _ _ _ hi done]
      exact List.mem_flatMap.mpr ⟨row.input,List.mem_eraseDups.mpr m,chunk⟩
  · have pre' : gen ++ cut <+: tr := by
      obtain ⟨rest,rfl⟩ := pre
      rw [eq]
      exact ⟨rest ++ fin,by simp only [List.append_assoc]⟩
    have m := ordinary_of_cut split ord pre' (by simpa using lt)
    have nil : ordinaryInputs gen = [] := by
      simpa only [ga] using privOnly_audit_ordinary_nil evalHash priv
    rw [ordinaryInputs_append,nil,List.nil_append] at m
    rw [hq]
    exact List.mem_flatMap.mpr ⟨row.input,List.mem_eraseDups.mpr m,chunk⟩

/-- Call site for the two exclusions obtained from each issued signature. -/
theorem qs_prior_contains_chunk_of_no_publication
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple} {tr : Trace} {last : Table}
    (hs : (game l b A e r).sample ⟨[],ds⟩ = some ((pk,some (t,x,true)),tr,last))
    {idx : Nat} {pref : DrawPrefix} {d : Digest}
    (slot : ds[idx]? = some d)
    (draw : beforeFreshDraw (game l b A e r) ⟨[],ds⟩ idx = some pref)
    {before after : Trace} {row : Entry}
    (split : tr = before ++ row :: after) (ord : ordinary row.phase = true)
    (member : row.input ∈ sampledJointQueries l b A e r ds)
    (fresh : row.input ∉ ordinaryInputs before)
    (chunk : truncate16 d ∈ stopChunks row.input)
    (stop : letI : HashSemantics := world last
      (jointStopped (released pk (bitcoinSchedule l b A e r))
        (game l b A e r) ⟨[],ds⟩ []).isStop = true)
    (nc : ¬ IsControlOrRootInput pk.seed pref.input)
    (exclude : letI : HashSemantics := world last
      ∀ ev ∈ bitcoinSchedule l b A e r, ev.1 ≤ before.length →
        ∀ z, signed ev = some z →
          truncate16 d ∉ sigNodes z.signature ∧
          pref.input ∉ inputs evalHash (inspect pk z)) :
    truncate16 d ∈ alignedFullStopChunks (qs_prior l b A e r idx ds) := by
  letI : HashSemantics := world last
  exact qs_prior_contains_chunk hs slot draw split ord member fresh
    (stopChunks_subset_fullStopChunks chunk) stop
    (released_false_through_clock _ _ _ _ fun ev m le z hz =>
      ⟨(exclude ev m le z hz).2, publicGrind_false_of_not_controlOrRoot nc⟩)
    (fun ev m le z hz => (exclude ev m le z hz).1)

end

end Shrincs.Security.ROM.FirstHidden
