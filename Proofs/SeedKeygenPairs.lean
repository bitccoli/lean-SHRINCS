import Proofs.SeedSwap
import Proofs.SeedCoupling

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Pair the two actual keygen rows at the same tape index. -/
def tracePairs (left right : Trace) : List (Bytes × Bytes) :=
  (left.zip right).map fun (l,r) => (l.input,r.input)

def SwappedTrace (swap : Bytes → Bytes) (left right : Trace) : Prop :=
  right.map Entry.input = (left.map Entry.input).map swap

theorem tracePairs_eq_swap {swap : Bytes → Bytes} {left right : Trace}
    (aligned : SwappedTrace swap left right) :
    tracePairs left right = left.map (fun e => (e.input,swap e.input)) := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rfl
      | cons e rest => simp [SwappedTrace] at aligned
  | cons e rest ih =>
      cases right with
      | nil => simp [SwappedTrace] at aligned
      | cons f more =>
          have first : f.input = swap e.input := by
            simpa [SwappedTrace] using congrArg List.head? aligned
          have tail : SwappedTrace swap rest more := by
            simpa [SwappedTrace] using congrArg List.tail aligned
          change (e.input,f.input) :: tracePairs rest more =
            (e.input,swap e.input) :: rest.map (fun row => (row.input,swap row.input))
          rw [first,ih tail]

theorem tracePairs_swap (left right : Trace) :
    (tracePairs left right).map Prod.swap = tracePairs right left := by
  induction left generalizing right with
  | nil => cases right <;> rfl
  | cons e rest ih =>
      cases right with
      | nil => rfl
      | cons f more =>
          change (f.input,e.input) :: (tracePairs rest more).map Prod.swap =
            (f.input,e.input) :: tracePairs more rest
          rw [ih]

theorem pairedRows_tracePairs
    {left right : Trace} {sL sR : Table}
    (outputs : left.map Entry.output = right.map Entry.output)
    (cachedL : ∀ e ∈ left, sL.answers.lookup e.input = some e.output)
    (cachedR : ∀ e ∈ right, sR.answers.lookup e.input = some e.output) :
    PairedRows (tracePairs left right) sL sR := by
  induction left generalizing right with
  | nil =>
      intro aL aR member
      simp [tracePairs] at member
  | cons eL rest ih =>
      cases right with
      | nil => simp at outputs
      | cons eR more =>
          have sameOutput : eL.output = eR.output := by
            simpa using congrArg List.head? outputs
          have restOutputs : rest.map Entry.output = more.map Entry.output := by
            simpa using congrArg List.tail outputs
          have restCachedL : ∀ e ∈ rest,
              sL.answers.lookup e.input = some e.output := by
            intro e mem
            exact cachedL e (List.mem_cons_of_mem _ mem)
          have restCachedR : ∀ e ∈ more,
              sR.answers.lookup e.input = some e.output := by
            intro e mem
            exact cachedR e (List.mem_cons_of_mem _ mem)
          intro aL aR member
          change (aL,aR) ∈
            (eL.input,eR.input) :: tracePairs rest more at member
          rcases List.mem_cons.mp member with first | later
          · cases first
            exact ⟨eL.output,cachedL eL (List.mem_cons_self ..),
              sameOutput ▸ cachedR eR (List.mem_cons_self ..)⟩
          · exact ih restOutputs restCachedL restCachedR aL aR later

/-- A same-tape keygen output alignment initializes the paired cache rows.
    Showing that each right key equals `swapSecret` of its left key is a
    separate raw-input theorem. -/
theorem sampled_keygen_trace_pairs
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    {ds : List Digest} {k₁ k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Trace} {t₁ t₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂))
    (outputs : tr₁.map Entry.output = tr₂.map Entry.output) :
    PairedRows (tracePairs tr₁ tr₂) t₁ t₂ :=
  pairedRows_tracePairs outputs (sample_lookup run₁).1
    (sample_lookup run₂).1

/-- The same ideal tape supplies paired cached replies at every depth-eight
    keygen index for UXMSS and BXMSS. -/
theorem depth8_seed_keygen_trace_pairs
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : Work.bxKeygenDraws ≤ ds.length)
    {k₁ k₂ : StatefulSecretKey} {tr₁ tr₂ : Trace} {t₁ t₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂)) :
    PairedRows (tracePairs tr₁ tr₂) t₁ t₂ := by
  have outputs : tr₁.map Entry.output = tr₂.map Entry.output := by
    cases shape : layout.shape with
    | ux =>
        have len : Work.uxKeygenDraws ≤ ds.length := by
          dsimp [Work.uxKeygenDraws,Work.bxKeygenDraws] at *
          omega
        have first := Work.ux_keygen_output_trace sk₁ prf₁ seed layout
          shape depth len run₁
        have second := Work.ux_keygen_output_trace sk₂ prf₂ seed layout
          shape depth len run₂
        exact first.trans second.symm
    | bx =>
        obtain ⟨_,_,_,_,run,outLen,_,first⟩ :=
          Work.bx_keygen_tape sk₁ prf₁ seed layout shape depth ds length
        rw [run₁] at run
        cases run
        obtain ⟨_,_,_,_,run,_,_,second⟩ :=
          Work.bx_keygen_tape sk₂ prf₂ seed layout shape depth ds length
        rw [run₂] at run
        cases run
        exact first.trans second.symm
  exact sampled_keygen_trace_pairs sk₁ sk₂ prf₁ prf₂ seed layout
    run₁ run₂ outputs

/-- Once raw keygen inputs are aligned by `swap`, the left post-keygen cache
    satisfies closure. The reverse cache-to-trace direction comes from
    `sample_answers_subset`, not from `sample_lookup`. -/
theorem sampled_keygen_left_closure
    (sk₁ prf₁ seed : Node) (layout : Layout)
    (swap : Bytes → Bytes)
    {ds : List Digest} {k₁ : StatefulSecretKey}
    {tr₁ tr₂ : Trace} {t₁ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (aligned : SwappedTrace swap tr₁ tr₂) :
    PairedClosure IsSeedBearing swap (tracePairs tr₁ tr₂)
      t₁ tr₁.reverse := by
  intro a relevant cached
  have keyMember : a ∈ t₁.answers.map Prod.fst := by
    obtain ⟨row,member,eq⟩ := List.lookup_isSome_iff.mp cached
    exact List.mem_map.mpr ⟨row,member,(beq_iff_eq.mp eq).symm⟩
  have traceMember : a ∈ tr₁.map Entry.input := by
    rcases Work.sample_answers_subset run₁ a keyMember with initial | traced
    · cases initial
    · exact traced
  obtain ⟨row,member,same⟩ := List.mem_map.mp traceMember
  subst a
  right
  rw [tracePairs_eq_swap aligned]
  exact List.mem_map.mpr ⟨row,member,rfl⟩

theorem sampled_keygen_right_closure
    (sk₂ prf₂ seed : Node) (layout : Layout)
    (swap : Bytes → Bytes)
    {ds : List Digest} {k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Trace} {t₂ : Table}
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂))
    (aligned : SwappedTrace swap tr₂ tr₁) :
    PairedClosure IsSeedBearing swap
      ((tracePairs tr₁ tr₂).map Prod.swap) t₂ tr₂.reverse := by
  rw [tracePairs_swap]
  exact sampled_keygen_left_closure sk₂ prf₂ seed layout swap run₂ aligned

/-- Raw-key alignment makes the two keygen caches agree on every input
    outside the seed-bearing class. This needs alignment in both directions:
    a key may occur only in the right cache. -/
theorem sampled_keygen_divergences_seed_bearing
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    {ds : List Digest} {k₁ k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Trace} {t₁ t₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂))
    (aligned₁ : SwappedTrace (swapSecret sk₂ prf₂) tr₁ tr₂)
    (aligned₂ : SwappedTrace (swapSecret sk₁ prf₁) tr₂ tr₁)
    (paired : PairedRows (tracePairs tr₁ tr₂) t₁ t₂) :
    ∀ a ∈ cacheDivergences t₁ t₂, IsSeedBearing a := by
  intro a divergent
  by_cases bearing : IsSeedBearing a
  · exact bearing
  exfalso
  have notBearing : ¬ IsSeedBearing a := bearing
  have leftToRight : ∀ d, t₁.answers.lookup a = some d →
      t₂.answers.lookup a = some d := by
    intro d found
    have support : a ∈ t₁.answers.map Prod.fst := by
      obtain ⟨row,member,eq⟩ := List.lookup_isSome_iff.mp
        (by simp [found] : (t₁.answers.lookup a).isSome = true)
      exact List.mem_map.mpr ⟨row,member,(beq_iff_eq.mp eq).symm⟩
    rcases Work.sample_answers_subset run₁ a support with initial | traced
    · cases initial
    have member : (a,a) ∈ tracePairs tr₁ tr₂ := by
      rw [tracePairs_eq_swap aligned₁]
      obtain ⟨row,mem,eq⟩ := List.mem_map.mp traced
      subst a
      simpa [swapSecret_of_not_seed_bearing sk₂ prf₂ row.input notBearing]
        using List.mem_map.mpr
          (show ∃ e ∈ tr₁, (e.input,swapSecret sk₂ prf₂ e.input) =
            (row.input,swapSecret sk₂ prf₂ row.input) from ⟨row,mem,rfl⟩)
    obtain ⟨d',leftFound,rightFound⟩ := paired a a member
    rw [found] at leftFound
    cases Option.some.inj leftFound
    exact rightFound
  have rightToLeft : ∀ d, t₂.answers.lookup a = some d →
      t₁.answers.lookup a = some d := by
    intro d found
    have support : a ∈ t₂.answers.map Prod.fst := by
      obtain ⟨row,member,eq⟩ := List.lookup_isSome_iff.mp
        (by simp [found] : (t₂.answers.lookup a).isSome = true)
      exact List.mem_map.mpr ⟨row,member,(beq_iff_eq.mp eq).symm⟩
    rcases Work.sample_answers_subset run₂ a support with initial | traced
    · cases initial
    have member : (a,a) ∈ (tracePairs tr₁ tr₂).map Prod.swap := by
      rw [tracePairs_swap,tracePairs_eq_swap aligned₂]
      obtain ⟨row,mem,eq⟩ := List.mem_map.mp traced
      subst a
      simpa [swapSecret_of_not_seed_bearing sk₁ prf₁ row.input notBearing]
        using List.mem_map.mpr
          (show ∃ e ∈ tr₂, (e.input,swapSecret sk₁ prf₁ e.input) =
            (row.input,swapSecret sk₁ prf₁ row.input) from ⟨row,mem,rfl⟩)
    obtain ⟨d',rightFound,leftFound⟩ :=
      (show PairedRows ((tracePairs tr₁ tr₂).map Prod.swap) t₂ t₁ from by
        intro x y mem
        have reversed : (y,x) ∈ tracePairs tr₁ tr₂ := by
          obtain ⟨⟨left,right⟩,inPairs,equal⟩ := List.mem_map.mp mem
          simp only [Prod.swap,Prod.mk.injEq] at equal
          obtain ⟨rfl,rfl⟩ := equal
          exact inPairs
        obtain ⟨v,hl,hr⟩ := paired y x reversed
        exact ⟨v,hr,hl⟩) a a member
    rw [found] at rightFound
    cases Option.some.inj rightFound
    exact leftFound
  have equal : t₁.answers.lookup a = t₂.answers.lookup a := by
    cases h : t₁.answers.lookup a with
    | some d => exact (leftToRight d h) ▸ rfl
    | none =>
        cases h' : t₂.answers.lookup a with
        | none => simp
        | some d => have := rightToLeft d h'; rw [h] at this; cases this
  have unequal : t₁.answers.lookup a ≠ t₂.answers.lookup a := by
    simpa using (List.mem_filter.mp divergent).2
  exact unequal equal

end Shrincs.Security.ROM.FirstHidden
