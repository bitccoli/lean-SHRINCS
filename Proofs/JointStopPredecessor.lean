import Proofs.JointStopSource
import Proofs.FutureChunkWitness
import Proofs.WinningJointPublicCost

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

/-! ### 1. First occurrence and earliest private occurrence of a raw input -/

/-- Every trace row has an earliest occurrence of its raw input in `tr`,
    which is a fresh cache miss (`input ∉ before.map Entry.input`). -/
theorem first_occurrence_split (tr : Trace) (idx : Nat) (row : Entry)
    (atIdx : tr[idx]? = some row) :
    ∃ (firstIdx : Nat) (firstRow : Entry) (before after : Trace),
      firstIdx ≤ idx ∧
      tr = before ++ firstRow :: after ∧
      before.length = firstIdx ∧
      firstRow.input = row.input ∧
      row.input ∉ before.map Entry.input := by
  induction tr generalizing idx with
  | nil => simp at atIdx
  | cons head tail ih =>
      by_cases same : head.input = row.input
      · exact ⟨0,head,[],tail,Nat.zero_le _,rfl,rfl,same,by simp⟩
      · cases idx with
        | zero =>
            simp at atIdx
            exact False.elim (same (congrArg Entry.input atIdx))
        | succ n =>
            simp only [List.getElem?_cons_succ] at atIdx
            obtain ⟨fi,fr,bef,aft,hle,hsplit,hlen,hinput,hfresh⟩ := ih n atIdx
            refine ⟨fi + 1,fr,head :: bef,aft,Nat.succ_le_succ hle,
              by simp [hsplit],by simp [hlen],hinput,?_⟩
            intro mem
            rcases List.mem_cons.mp mem with eq | rest
            · exact same eq.symm
            · exact hfresh rest

/-- Every private trace row has an earliest private occurrence of its raw input
    at or before its index. -/
theorem earliest_private_occurrence (tr : Trace) (idx : Nat) (row : Entry)
    (atIdx : tr[idx]? = some row) (priv : ordinary row.phase = false) :
    ∃ (privIdx : Nat) (privRow : Entry),
      privIdx ≤ idx ∧
      tr[privIdx]? = some privRow ∧
      privRow.input = row.input ∧
      ordinary privRow.phase = false ∧
      ∀ e ∈ tr.take privIdx, e.input = row.input → ordinary e.phase = true := by
  induction tr generalizing idx with
  | nil => simp at atIdx
  | cons head tail ih =>
      by_cases hit : head.input = row.input ∧ ordinary head.phase = false
      · exact ⟨0,head,Nat.zero_le _,rfl,hit.1,hit.2,by simp⟩
      · cases idx with
        | zero =>
            simp at atIdx
            subst atIdx
            exact False.elim (hit ⟨rfl,priv⟩)
        | succ n =>
            simp only [List.getElem?_cons_succ] at atIdx
            obtain ⟨pi,pr,hle,hat,hin,hpriv,hno⟩ := ih n atIdx
            refine ⟨pi + 1,pr,Nat.succ_le_succ hle,by simpa using hat,hin,hpriv,?_⟩
            intro e he eqIn
            simp only [List.take_succ_cons,List.mem_cons] at he
            rcases he with rfl | rest
            · cases hord : ordinary e.phase with
              | true => rfl
              | false => exact False.elim (hit ⟨eqIn,hord⟩)
            · exact hno e rest eqIn

/-! ### 2. Joint stop excludes earlier public-before-private rows -/

private theorem jointStopped_no_earlier_prequery_aux
    (release : Disclosure) (p : Query α) (s last : Table) (past : Trace)
    (val : α) (tr : Trace) (stopPast : Trace) (stopRole : Phase) (stopInput : Bytes)
    (run : p.sample s = some (val,tr,last))
    (stop : jointStopped release p s past = .hiddenHit stopPast stopRole stopInput ∨
            jointStopped release p s past = .prequeryReuse stopPast stopRole stopInput) :
    ∀ (j : Nat) (row : Entry),
      j < stopPast.length - past.length →
      tr[j]? = some row →
      prequeryReuse ((tr.take j).reverse ++ past) row.phase row.input = false := by
  induction p generalizing s last past val tr with
  | done _ =>
      cases run
      rcases stop with h | h <;> simp [jointStopped] at h
  | ask role a next ih =>
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,ans,⟨v,es,ft⟩,sub,eq⟩ := run
      cases eq
      by_cases hhit : hidden release past s role a = true
      · have hp : stopPast = past := by
          rcases stop with h | h <;> simp [jointStopped,hhit] at h
          exact h.1.symm
        intro j _ hj _
        rw [hp] at hj
        omega
      by_cases hreuse : prequeryReuse past role a = true
      · have hp : stopPast = past := by
          rcases stop with h | h <;> simp [jointStopped,hhit,hreuse] at h
          exact h.1.symm
        intro j _ hj _
        rw [hp] at hj
        omega
      have tailStop :
          jointStopped release (next d) u (⟨role,a,d⟩::past) =
            .hiddenHit stopPast stopRole stopInput ∨
          jointStopped release (next d) u (⟨role,a,d⟩::past) =
            .prequeryReuse stopPast stopRole stopInput := by
        rcases stop with h | h
        · left; simpa [jointStopped,hhit,hreuse,ans] using h
        · right; simpa [jointStopped,hhit,hreuse,ans] using h
      intro j row hj hat
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at hat
          subst hat
          simpa using Bool.eq_false_iff.mpr hreuse
      | succ k =>
          simp only [List.getElem?_cons_succ] at hat
          have hk : k < stopPast.length - (⟨role,a,d⟩::past).length := by
            simp only [List.length_cons]
            omega
          have h := ih d u ft (⟨role,a,d⟩::past) v es sub tailStop k row hk hat
          simpa only [List.take_succ_cons,List.reverse_cons,List.append_assoc,
            List.singleton_append] using h

/-- Before a joint stop at `stopPast`, no earlier private row in `tr` can have
    its first occurrence in `tr` be an ordinary (public) query. -/
theorem joint_stop_earlier_private_not_public_first
    (release : Disclosure) {p : Query α} {s last : Table} {val : α} {tr : Trace}
    {stopPast : Trace} {stopRole : Phase} {stopInput : Bytes}
    (run : p.sample s = some (val,tr,last))
    (stop : jointStopped release p s [] = .hiddenHit stopPast stopRole stopInput ∨
            jointStopped release p s [] = .prequeryReuse stopPast stopRole stopInput)
    {j firstIdx : Nat} {row firstRow : Entry} {before after : Trace}
    (hj : j < stopPast.length)
    (hat : tr[j]? = some row)
    (hpriv : ordinary row.phase = false)
    (hsplit : tr = before ++ firstRow :: after)
    (hlen : before.length = firstIdx)
    (hinput : firstRow.input = row.input)
    (hfresh : row.input ∉ before.map Entry.input) :
    ordinary firstRow.phase = false := by
  cases hord : ordinary firstRow.phase with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨privIdx,privRow,hle,hprivAt,hprivIn,hprivRole,hnoPriv⟩ :=
        earliest_private_occurrence tr j row hat hpriv
      have hprivLt : privIdx < stopPast.length := by omega
      have hnoReuse := jointStopped_no_earlier_prequery_aux release p s last []
        val tr stopPast stopRole stopInput run stop privIdx privRow
        (by simpa using hprivLt) hprivAt
      have hfirstLt : firstIdx < privIdx := by
        apply Classical.byContradiction
        intro hge
        have hle' : privIdx ≤ firstIdx := by omega
        rcases Nat.lt_or_eq_of_le hle' with hlt | heq
        · have hmem : privRow ∈ tr.take firstIdx := by
            rw [List.mem_take_iff_getElem]
            have hp := List.getElem?_eq_some_iff.mp hprivAt
            have hp1 : privIdx < tr.length := hp.1
            exact ⟨privIdx,by omega,hp.2⟩
          have hbef : tr.take firstIdx = before := by
            rw [hsplit,← hlen,List.take_append_length]
          rw [hbef] at hmem
          exact hfresh (List.mem_map.mpr ⟨privRow,hmem,hprivIn⟩)
        · subst heq
          have hfirstAt : tr[privIdx]? = some firstRow := by
            rw [hsplit,List.getElem?_append_right (by omega),hlen,Nat.sub_self]
            rfl
          rw [hfirstAt] at hprivAt
          cases Option.some.inj hprivAt
          rw [hord] at hprivRole
          cases hprivRole
      have hfirstMem : firstRow ∈ tr.take privIdx := by
        have htrLen : firstIdx < tr.length := by
          rw [hsplit,List.length_append,List.length_cons,hlen]; omega
        rw [List.mem_take_iff_getElem]
        refine ⟨firstIdx,by omega,?_⟩
        have hAt : tr[firstIdx]? = some firstRow := by
          rw [hsplit,List.getElem?_append_right (by omega),hlen,Nat.sub_self]
          rfl
        exact (List.getElem?_eq_some_iff.mp hAt).2
      have hpubSeen : ((tr.take privIdx).reverse.any fun e =>
          ordinary e.phase && e.input == privRow.input) = true := by
        apply List.any_eq_true.mpr
        refine ⟨firstRow,List.mem_reverse.mpr hfirstMem,?_⟩
        simp [hord,hinput,hprivIn]
      have hnoPrivSeen : ((tr.take privIdx).reverse.any fun e =>
          !ordinary e.phase && e.input == privRow.input) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        simp only [List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',
          beq_iff_eq,List.mem_reverse] at h
        obtain ⟨e,he,hnp,heq⟩ := h
        have htrue := hnoPriv e he (heq.trans hprivIn)
        rw [htrue] at hnp
        cases hnp
      simp only [prequeryReuse,publicBeforePrivate,List.append_nil,
        hprivRole,hpubSeen,hnoPrivSeen] at hnoReuse
      cases hnoReuse

/-! ### 3. Joint-stop predecessor timing dichotomy at the first public query clock -/

/-- Given any joint stop at `stopPast` (`.hiddenHit` or `.prequeryReuse`), its
    first public query at `pubBefore.length`, and any earlier private predecessor
    row `parent < stopPast.length` in `tr`:
    1. The first occurrence `firstIdx ≤ parent` of `parent`'s raw input is
       always **private** (never ordinary) and corresponds to an exact fresh
       tape coordinate `idx` of `beforeFreshDraw` with `firstRow.output = ds[idx]`.
    2. Because `firstRow` is private while the first public query is ordinary,
       **either** `pubBefore.length < firstIdx` (future fresh draw strictly after
       the first public query, regardless of intervening signatures), **or**
       `firstIdx < pubBefore.length` (prior private fresh draw strictly before
       the first public query). -/
theorem joint_stop_predecessor_timing
    (release : Disclosure) {p : Query α} {ds : List Digest}
    {val : α} {tr : Trace} {last : Table}
    {stopPast : Trace} {stopRole : Phase} {stopInput : Bytes}
    (run : p.sample ⟨[],ds⟩ = some (val,tr,last))
    (stop : jointStopped release p ⟨[],ds⟩ [] = .hiddenHit stopPast stopRole stopInput ∨
            jointStopped release p ⟨[],ds⟩ [] = .prequeryReuse stopPast stopRole stopInput)
    {pubBefore pubAfter : Trace} {pubEntry : Entry}
    (pubSplit : tr = pubBefore ++ pubEntry :: pubAfter)
    (pubOrd : ordinary pubEntry.phase = true)
    {parent : Nat} {parentRow : Entry}
    (parentLt : parent < stopPast.length)
    (parentAt : tr[parent]? = some parentRow)
    (parentPriv : ordinary parentRow.phase = false) :
    ∃ (firstIdx : Nat) (firstRow : Entry) (beforeDraw afterDraw : Trace),
      firstIdx ≤ parent ∧
      tr = beforeDraw ++ firstRow :: afterDraw ∧
      beforeDraw.length = firstIdx ∧
      firstRow.input = parentRow.input ∧
      firstRow.output = parentRow.output ∧
      ordinary firstRow.phase = false ∧
      (∃ (idx : Nat) (within : idx < ds.length) (pref : DrawPrefix),
         beforeFreshDraw p ⟨[],ds⟩ idx = some pref ∧
         pref.trace = beforeDraw ∧
         firstRow.output = ds[idx]'within) ∧
      (pubBefore.length < firstIdx ∨ firstIdx < pubBefore.length) := by
  obtain ⟨firstIdx,firstRow,beforeDraw,afterDraw,hle,hsplit,hlen,hin,hfresh⟩ :=
    first_occurrence_split tr parent parentRow parentAt
  have hpriv := joint_stop_earlier_private_not_public_first release run stop
    parentLt parentAt parentPriv hsplit hlen hin hfresh
  have hfirstMem : firstRow ∈ tr := by rw [hsplit]; simp
  have hparentMem : parentRow ∈ tr := by
    have := List.getElem?_eq_some_iff.mp parentAt
    rw [← this.2]
    exact List.getElem_mem this.1
  have houtEq : firstRow.output = parentRow.output := by
    have h1 := (sample_lookup run).1 firstRow hfirstMem
    have h2 := (sample_lookup run).1 parentRow hparentMem
    rw [hin] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  have hdraw := beforeFreshDraw_of_first_occurrence run beforeDraw afterDraw firstRow
    hsplit (hin.symm ▸ hfresh)
  have hne : firstIdx ≠ pubBefore.length := by
    intro heq
    have hAt1 : tr[firstIdx]? = some firstRow := by
      rw [hsplit,List.getElem?_append_right (by omega),hlen,Nat.sub_self]; rfl
    have hAt2 : tr[pubBefore.length]? = some pubEntry := by
      rw [pubSplit,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
    rw [heq,hAt2] at hAt1
    cases Option.some.inj hAt1
    rw [hpriv] at pubOrd
    cases pubOrd
  exact ⟨firstIdx,firstRow,beforeDraw,afterDraw,hle,hsplit,hlen,hin,houtEq,hpriv,hdraw,
    Nat.lt_or_gt_of_ne hne.symm⟩

end Shrincs.Security.ROM.FirstHidden
