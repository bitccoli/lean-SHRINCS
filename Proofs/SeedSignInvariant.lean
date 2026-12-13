import Proofs.CacheTraceExact
import Proofs.SeedQuerySwap

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- The table, trace, and paired-key facts needed at each adaptive signer
    step under a change of private seeds. -/
structure SeedSignInv (sk₁ sk₂ prf₁ prf₂ : Node)
    (forbidden : List Bytes) (pairs : List (Bytes × Bytes))
    (sL sR : Table) (pastL pastR : Trace) : Prop where
  rel : SignRel forbidden sL sR pastL pastR
  forbSeed : ∀ a ∈ forbidden, IsSeedBearing a
  forbCached : ∀ a ∈ forbidden,
    (sL.answers.lookup a).isSome = true ∨
    (sR.answers.lookup a).isSome = true
  paired : PairedRows pairs sL sR
  closedL : PairedClosure IsSeedBearing (swapSecret sk₂ prf₂)
    pairs sL pastL
  closedR : PairedClosure IsSeedBearing (swapSecret sk₁ prf₁)
    (pairs.map Prod.swap) sR pastR
  exactL : CacheTraceExact sL pastL
  exactR : CacheTraceExact sR pastR

theorem cached_support_preserve
    {sL sR nextL nextR : Table} {aL aR : Bytes} {d : Digest}
    (ansL : sL.answer aL = some (d,nextL))
    (ansR : sR.answer aR = some (d,nextR))
    {forbidden : List Bytes}
    (cached : ∀ a ∈ forbidden,
      (sL.answers.lookup a).isSome = true ∨
      (sR.answers.lookup a).isSome = true) :
    ∀ a ∈ forbidden,
      (nextL.answers.lookup a).isSome = true ∨
      (nextR.answers.lookup a).isSome = true := by
  intro a member
  rcases cached a member with hL | hR
  · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hL
    exact Or.inl (Option.isSome_iff_exists.mpr
      ⟨v,(answer_keeps_lookup ansL).2 a v hv⟩)
  · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hR
    exact Or.inr (Option.isSome_iff_exists.mpr
      ⟨v,(answer_keeps_lookup ansR).2 a v hv⟩)

/-- Once the raw input swap theorem is available, both depth-eight keygen
    layouts initialize the complete signer invariant without more keygen
    unfolding. -/
theorem depth8_seed_initial_signInv
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : Work.bxKeygenDraws ≤ ds.length)
    {k₁ k₂ : StatefulSecretKey} {tr₁ tr₂ : Trace} {t₁ t₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂))
    (aligned₁ : SwappedTrace (swapSecret sk₂ prf₂) tr₁ tr₂)
    (aligned₂ : SwappedTrace (swapSecret sk₁ prf₁) tr₂ tr₁) :
    k₁.publicKey = k₂.publicKey ∧
    SeedSignInv sk₁ sk₂ prf₁ prf₂ (cacheDivergences t₁ t₂)
      (tracePairs tr₁ tr₂) t₁ t₂ tr₁.reverse tr₂.reverse := by
  obtain ⟨samePk,rel⟩ :=
    depth8_seed_initial_signRel sk₁ sk₂ prf₁ prf₂ seed layout
      depth length run₁ run₂
  let pairs := tracePairs tr₁ tr₂
  have paired := depth8_seed_keygen_trace_pairs sk₁ sk₂ prf₁ prf₂
    seed layout depth length run₁ run₂
  refine ⟨samePk,⟨rel,?_,cacheDivergences_support t₁ t₂,
    paired,?_,?_,?_,?_⟩⟩
  · exact sampled_keygen_divergences_seed_bearing sk₁ sk₂ prf₁ prf₂
      seed layout run₁ run₂ aligned₁ aligned₂ paired
  · exact sampled_keygen_left_closure sk₁ prf₁ seed layout
      (swapSecret sk₂ prf₂) run₁ aligned₁
  · exact sampled_keygen_right_closure sk₂ prf₂ seed layout
      (swapSecret sk₁ prf₁) run₂ aligned₂
  · exact sampled_keygen_cacheTraceExact sk₁ prf₁ seed layout run₁
  · exact sampled_keygen_cacheTraceExact sk₂ prf₂ seed layout run₂

/-- The same-tape keygen theorem discharges both raw-key alignment premises
    of the signer invariant for UXMSS and BXMSS. -/
theorem depth8_seed_initial_signInv_closed
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : Work.bxKeygenDraws ≤ ds.length)
    {k₁ k₂ : StatefulSecretKey} {tr₁ tr₂ : Trace} {t₁ t₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂)) :
    k₁.publicKey = k₂.publicKey ∧
    SeedSignInv sk₁ sk₂ prf₁ prf₂ (cacheDivergences t₁ t₂)
      (tracePairs tr₁ tr₂) t₁ t₂ tr₁.reverse tr₂.reverse := by
  obtain ⟨aligned₁,aligned₂⟩ := depth8_seed_keygen_swapped
    sk₁ sk₂ prf₁ prf₂ seed layout depth length run₁ run₂
  exact depth8_seed_initial_signInv sk₁ sk₂ prf₁ prf₂ seed layout
    depth length run₁ run₂ aligned₁ aligned₂

/-- A common private input outside the seed-bearing class preserves the
    whole signer invariant, whether the oracle answer is cached or fresh. -/
theorem SeedSignInv.common_private_step
    {sk₁ sk₂ prf₁ prf₂ : Node}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : SeedSignInv sk₁ sk₂ prf₁ prf₂ forbidden pairs
      sL sR pastL pastR)
    (role : Phase) (priv : ordinary role = false)
    (a : Bytes) (notBearing : ¬ IsSeedBearing a) :
    (sL.answer a = none ∧ sR.answer a = none) ∨
    ∃ d nextL nextR,
      sL.answer a = some (d,nextL) ∧
      sR.answer a = some (d,nextR) ∧
      SeedSignInv sk₁ sk₂ prf₁ prf₂ forbidden
        ((a,a)::pairs) nextL nextR
        (⟨role,a,d⟩::pastL) (⟨role,a,d⟩::pastR) := by
  have outside : a ∉ forbidden := by
    intro member
    exact notBearing (inv.forbSeed a member)
  rcases inv.rel.private_same_pair role priv a outside with empty | paired
  · exact Or.inl empty
  · obtain ⟨d,nextL,nextR,ansL,ansR,nextRel⟩ := paired
    have swapL : swapSecret sk₂ prf₂ a = a :=
      swapSecret_of_not_seed_bearing sk₂ prf₂ a notBearing
    have swapR : swapSecret sk₁ prf₁ a = a :=
      swapSecret_of_not_seed_bearing sk₁ prf₁ a notBearing
    have oldPairs := inv.paired.preserve_answers ansL ansR
    have nextPairs : PairedRows ((a,a)::pairs) nextL nextR := by
      intro x y member
      rcases List.mem_cons.mp member with first | later
      · cases first
        exact ⟨d,(answer_keeps_lookup ansL).1,
          (answer_keeps_lookup ansR).1⟩
      · exact oldPairs x y later
    refine Or.inr ⟨d,nextL,nextR,ansL,ansR,
      ⟨nextRel,inv.forbSeed,
        cached_support_preserve ansL ansR inv.forbCached,
        nextPairs,?_,?_,?_,?_⟩⟩
    · simpa only [swapL] using
        inv.closedL.private_answer role priv a d ansL
    · simpa only [List.map_cons,Prod.swap,swapR] using
        inv.closedR.private_answer role priv a d ansR
    · exact inv.exactL.answer role ansL
    · exact inv.exactR.answer role ansR

/-- A seed-bearing private pair has matching cache status and reply until
    joint execution stops for an earlier public prequery. -/
theorem SeedSignInv.seed_private_step
    {sk₁ sk₂ prf₁ prf₂ : Node}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : SeedSignInv sk₁ sk₂ prf₁ prf₂ forbidden pairs
      sL sR pastL pastR)
    (role : Phase) (priv : ordinary role = false)
    (aL aR : Bytes)
    (bearingL : IsSeedBearing aL) (bearingR : IsSeedBearing aR)
    (swapL : swapSecret sk₂ prf₂ aL = aR)
    (swapR : swapSecret sk₁ prf₁ aR = aL)
    (reuseL : prequeryReuse pastL role aL = false)
    (reuseR : prequeryReuse pastR role aR = false) :
    (sL.answer aL = none ∧ sR.answer aR = none) ∨
    ∃ d nextL nextR,
      sL.answer aL = some (d,nextL) ∧
      sR.answer aR = some (d,nextR) ∧
      SeedSignInv sk₁ sk₂ prf₁ prf₂
        (if sL.answers.lookup aL = none then aL :: aR :: forbidden
          else forbidden)
        ((aL,aR)::pairs) nextL nextR
        (⟨role,aL,d⟩::pastL) (⟨role,aR,d⟩::pastR) := by
  cases cachedL : sL.answers.lookup aL with
  | some d =>
      have member := inv.closedL.cached_pair role priv aL bearingL
        (by simp [cachedL]) reuseL
      rw [swapL] at member
      obtain ⟨d',leftCached,rightCached⟩ := inv.paired aL aR member
      have sameDigest : d' = d := Option.some.inj
        (leftCached.symm.trans cachedL)
      subst d'
      obtain ⟨ansL,ansR,nextRel⟩ :=
        inv.rel.private_cached_pair role priv aL aR d cachedL rightCached
      have nextPairs : PairedRows ((aL,aR)::pairs) sL sR := by
        intro x y mem
        rcases List.mem_cons.mp mem with head | tail
        · cases head
          exact ⟨d,cachedL,rightCached⟩
        · exact inv.paired x y tail
      refine Or.inr ⟨d,sL,sR,ansL,ansR,
        ⟨nextRel,inv.forbSeed,inv.forbCached,
          nextPairs,?_,?_,?_,?_⟩⟩
      · simpa only [swapL] using
          inv.closedL.private_answer role priv aL d ansL
      · simpa only [List.map_cons,Prod.swap,swapR] using
          inv.closedR.private_answer role priv aR d ansR
      · exact inv.exactL.answer role ansL
      · exact inv.exactR.answer role ansR
  | none =>
      have missR : sR.answers.lookup aR = none := by
        cases cachedR : sR.answers.lookup aR with
        | none => rfl
        | some d =>
            have member := inv.closedR.cached_pair role priv aR bearingR
              (by simp [cachedR]) reuseR
            rw [swapR] at member
            obtain ⟨_,_,leftCached⟩ :=
              (show PairedRows (pairs.map Prod.swap) sR sL from by
                intro x y mem
                obtain ⟨⟨left,right⟩,inPairs,eq⟩ := List.mem_map.mp mem
                simp only [Prod.swap,Prod.mk.injEq] at eq
                obtain ⟨rfl,rfl⟩ := eq
                obtain ⟨v,hl,hr⟩ := inv.paired left right inPairs
                exact ⟨v,hr,hl⟩) aR aL member
            rw [cachedL] at leftCached
            cases leftCached
      cases fresh : sL.fresh with
      | nil =>
          have freshR : sR.fresh = [] := inv.rel.away.fresh.symm.trans fresh
          exact Or.inl ⟨by simp [Table.answer,cachedL,fresh],
            by simp [Table.answer,missR,freshR]⟩
      | cons d rest =>
          obtain ⟨nextL,nextR,ansL,ansR,nextRel,nextPairs⟩ :=
            paired_private_fresh_pair inv.rel inv.paired role priv
              aL aR d rest cachedL missR fresh
          have nextForb : ∀ a ∈ aL :: aR :: forbidden,
              IsSeedBearing a := by
            intro a mem
            rcases List.mem_cons.mp mem with first | later
            · simpa [first] using bearingL
            rcases List.mem_cons.mp later with second | prior
            · simpa [second] using bearingR
            · exact inv.forbSeed a prior
          refine Or.inr ⟨d,nextL,nextR,ansL,ansR,
            ⟨nextRel,nextForb,?_,nextPairs,?_,?_,?_,?_⟩⟩
          · intro a member
            rcases List.mem_cons.mp member with first | later
            · subst a
              exact Or.inl (by simp [(answer_keeps_lookup ansL).1])
            rcases List.mem_cons.mp later with second | old
            · subst a
              exact Or.inr (by simp [(answer_keeps_lookup ansR).1])
            · exact cached_support_preserve ansL ansR inv.forbCached a old
          · simpa only [swapL] using
              inv.closedL.private_answer role priv aL d ansL
          · simpa only [List.map_cons,Prod.swap,swapR] using
              inv.closedR.private_answer role priv aR d ansR
          · exact inv.exactL.answer role ansL
          · exact inv.exactR.answer role ansR

/-- An ordinary query outside the differing private cache keys keeps the
    complete invariant, including ordinary-first provenance. -/
theorem SeedSignInv.ordinary_step
    {sk₁ sk₂ prf₁ prf₂ : Node}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : SeedSignInv sk₁ sk₂ prf₁ prf₂ forbidden pairs
      sL sR pastL pastR)
    (role : Phase) (ord : ordinary role = true)
    (a : Bytes) (outside : a ∉ forbidden) :
    (sL.answer a = none ∧ sR.answer a = none) ∨
    ∃ d nextL nextR,
      sL.answer a = some (d,nextL) ∧
      sR.answer a = some (d,nextR) ∧
      SeedSignInv sk₁ sk₂ prf₁ prf₂ forbidden pairs
        nextL nextR (⟨role,a,d⟩::pastL) (⟨role,a,d⟩::pastR) := by
  rcases inv.rel.ordinary_pair role ord a outside with empty | paired
  · exact Or.inl empty
  · obtain ⟨d,nextL,nextR,ansL,ansR,nextRel⟩ := paired
    refine Or.inr ⟨d,nextL,nextR,ansL,ansR,
      ⟨nextRel,inv.forbSeed,
        cached_support_preserve ansL ansR inv.forbCached,
        inv.paired.preserve_answers ansL ansR,
        ?_,?_,?_,?_⟩⟩
    · exact inv.exactL.ordinary_closure inv.closedL role ord a d ansL
    · exact inv.exactR.ordinary_closure inv.closedR role ord a d ansR
    · exact inv.exactL.answer role ansL
    · exact inv.exactR.answer role ansR

end Shrincs.Security.ROM.FirstHidden
