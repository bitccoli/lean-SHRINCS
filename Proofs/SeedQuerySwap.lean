import Proofs.SeedKeygenConstructors
import Proofs.SeedKeygenPairs

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Two query programs ask secret-swapped raw keys when supplied the same
    oracle reply at every call. -/
inductive Query.SwapRel (swap : Bytes → Bytes) (R : α → β → Prop) :
    Query α → Query β → Prop where
  | done (left : α) (right : β) (related : R left right) :
      SwapRel swap R (.done left) (.done right)
  | ask (role : Phase) (left right : Bytes)
      (name : right = swap left)
      (nextL : Digest → Query α) (nextR : Digest → Query β)
      (next : ∀ d, SwapRel swap R (nextL d) (nextR d)) :
      SwapRel swap R (.ask role left nextL) (.ask role right nextR)

theorem Query.SwapRel.bind {swap : Bytes → Bytes}
    {R : α → β → Prop} {S : γ → δ → Prop}
    {left : Query α} {right : Query β}
    (related : SwapRel swap R left right)
    (nextL : α → Query γ) (nextR : β → Query δ)
    (next : ∀ x y, R x y → SwapRel swap S (nextL x) (nextR y)) :
    SwapRel swap S (left >>= nextL) (right >>= nextR) := by
  induction related with
  | done x y h => exact next x y h
  | ask role aL aR eq l r _ ih =>
      exact .ask role aL aR eq _ _ ih

theorem Query.SwapRel.audit_inputs
    {swap : Bytes → Bytes} {R : α → β → Prop}
    {left : Query α} {right : Query β}
    (related : SwapRel swap R left right)
    (hashL hashR : Bytes → Digest)
    (outputs : ((left.audit hashL).2.map Entry.output) =
      ((right.audit hashR).2.map Entry.output)) :
    (right.audit hashR).2.map Entry.input =
      ((left.audit hashL).2.map Entry.input).map swap := by
  induction related with
  | done => rfl
  | ask role aL aR eq nextL nextR _ ih =>
      have first : hashL aL = hashR aR := by
        simpa [Query.audit] using congrArg List.head? outputs
      have tail :
          (((nextL (hashL aL)).audit hashL).2.map Entry.output) =
          (((nextR (hashR aR)).audit hashR).2.map Entry.output) := by
        simpa [Query.audit] using congrArg List.tail outputs
      simp only [Query.audit,List.map_cons]
      rw [← first,eq]
      exact congrArg (List.cons (swap aL)) (ih (hashL aL) (by simpa [first] using tail))

theorem Query.SwapRel.hash_trunc (swap : Bytes → Bytes)
    (role : Phase) (left right : Bytes) (name : right = swap left) :
    SwapRel swap Eq
      (truncate16 <$> query role left)
      (truncate16 <$> query role right) := by
  change SwapRel swap Eq
    (.ask role left (fun d => .done (truncate16 d)))
    (.ask role right (fun d => .done (truncate16 d)))
  exact .ask role left right name _ _ (fun d => .done _ _ rfl)

theorem Query.SwapRel.walk
    {swap : Bytes → Bytes}
    (stepL stepR : Nat → Node → Query Node)
    (stepRel : ∀ j v, SwapRel swap Eq (stepL j v) (stepR j v))
    (start : Nat) (value : Node) (n : Nat) :
    SwapRel swap Eq
      (WotsC.walk stepL start value n)
      (WotsC.walk stepR start value n) := by
  induction n generalizing start value with
  | zero => exact .done _ _ rfl
  | succ n ih =>
      change SwapRel swap Eq
        (stepL start value >>= fun next => WotsC.walk stepL (start+1) next n)
        (stepR start value >>= fun next => WotsC.walk stepR (start+1) next n)
      apply (stepRel start value).bind
      intro x y same
      subst y
      exact ih (start+1) x

theorem Query.SwapRel.mapM
    {swap : Bytes → Bytes} {α β : Type}
    (fL fR : α → Query β)
    (step : ∀ x, SwapRel swap Eq (fL x) (fR x))
    (xs : List α) :
    SwapRel swap Eq (xs.mapM fL) (xs.mapM fR) := by
  induction xs with
  | nil => exact .done _ _ rfl
  | cons x rest ih =>
      simp only [List.mapM_cons]
      apply (step x).bind
      intro a b same
      subst b
      apply ih.bind
      intro as bs equal
      subst bs
      exact .done _ _ rfl

theorem Query.SwapRel.sfSecret (role : Phase) (kL kR : StatefulSecretKey)
    (sameSeed : kL.publicKey.seed = kR.publicKey.seed)
    (sameLayout : kL.layout = kR.layout)
    (p : Position) (chain : Nat) :
    SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
      (Oracle.sfSecret (query role) kL p chain)
      (Oracle.sfSecret (query role) kR p chain) := by
  change SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
    (truncate16 <$> query role (paddedSeed kL.publicKey.seed ++
      addressBytes p (.prf kL.layout.shape.tag kL.layout.depth.toUInt8 chain.toUInt32) ++
      kL.skSeed.val))
    (truncate16 <$> query role (paddedSeed kR.publicKey.seed ++
      addressBytes p (.prf kR.layout.shape.tag kR.layout.depth.toUInt8 chain.toUInt32) ++
      kR.skSeed.val))
  apply Query.SwapRel.hash_trunc
  symm
  simpa [addressBytes,← sameSeed,← sameLayout] using
    swapSecret_prf kL.publicKey.seed kL.skSeed kR.skSeed kR.skPrf p _
      (Or.inr (Or.inr rfl))

theorem Query.SwapRel.slSecret (role : Phase) (skL skR prfR seed : Node)
    (site : Stateless.Site) (chain : Nat) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.slSecret (query role) seed skL site chain)
      (Oracle.slSecret (query role) seed skR site chain) := by
  change SwapRel (swapSecret skR prfR) Eq
    (truncate16 <$> query role (paddedSeed seed ++
      statelessAddressBytes site.position
        (.wotsPrf site.keypair.toUInt32 chain.toUInt32) ++ skL.val))
    (truncate16 <$> query role (paddedSeed seed ++
      statelessAddressBytes site.position
        (.wotsPrf site.keypair.toUInt32 chain.toUInt32) ++ skR.val))
  apply Query.SwapRel.hash_trunc
  symm
  exact swapSecret_prf seed skL skR prfR site.position _ (Or.inl rfl)

theorem Query.SwapRel.sfStep (role : Phase) (skR prfR seed : Node)
    (p : Position) (chain step : Nat) (value : Node) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.sfStep (query role) seed p chain step value)
      (Oracle.sfStep (query role) seed p chain step value) := by
  let a := paddedSeed seed ++ addressBytes p
    (.chain chain.toUInt32 step.toUInt32) ++ value.val
  change SwapRel (swapSecret skR prfR) Eq
    (truncate16 <$> query role a) (truncate16 <$> query role a)
  exact Query.SwapRel.hash_trunc _ _ a a
    (swapSecret_of_not_seed_bearing skR prfR a
      (sfStep_not_seed_bearing seed p _ _ _)).symm

theorem Query.SwapRel.slStep (role : Phase) (skR prfR seed : Node)
    (site : Stateless.Site) (chain step : Nat) (value : Node) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.slStep (query role) seed site chain step value)
      (Oracle.slStep (query role) seed site chain step value) := by
  let a := paddedSeed seed ++ statelessAddressBytes site.position
    (.chain site.keypair.toUInt32 chain.toUInt32 step.toUInt32) ++ value.val
  change SwapRel (swapSecret skR prfR) Eq
    (truncate16 <$> query role a) (truncate16 <$> query role a)
  exact Query.SwapRel.hash_trunc _ _ a a
    (swapSecret_of_not_seed_bearing skR prfR a
      (slStep_not_seed_bearing seed site _ _ _)).symm

theorem Query.SwapRel.sfParent (role : Phase) (skR prfR seed : Node)
    (p : Position) (left right : Node) :
    SwapRel (swapSecret skR prfR) Eq
      (parentHash (query role) seed p left right)
      (parentHash (query role) seed p left right) := by
  let a := paddedSeed seed ++ addressBytes p .tree ++
    (left.val ++ right.val)
  change SwapRel (swapSecret skR prfR) Eq
    (truncate16 <$> query role a) (truncate16 <$> query role a)
  exact Query.SwapRel.hash_trunc _ _ a a
    (swapSecret_of_not_seed_bearing skR prfR a
      (sfParent_not_seed_bearing seed p _)).symm

theorem Query.SwapRel.slParent (role : Phase) (skR prfR seed : Node)
    (p : Position) (height index : Nat) (left right : Node) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.slParent (query role) seed p height index left right)
      (Oracle.slParent (query role) seed p height index left right) := by
  let a := paddedSeed seed ++ statelessAddressBytes p
    (.xmss height.toUInt32 index.toUInt32) ++
    (left.val ++ right.val)
  change SwapRel (swapSecret skR prfR) Eq
    (truncate16 <$> query role a) (truncate16 <$> query role a)
  exact Query.SwapRel.hash_trunc _ _ a a
    (swapSecret_of_not_seed_bearing skR prfR a
      (slParent_not_seed_bearing seed p _ _ _)).symm

theorem Query.SwapRel.sfLeaf (role : Phase) (kL kR : StatefulSecretKey)
    (sameSeed : kL.publicKey.seed = kR.publicKey.seed)
    (sameLayout : kL.layout = kR.layout)
    (loc : Location) :
    SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
      (Oracle.sfLeaf (query role) kL loc)
      (Oracle.sfLeaf (query role) kR loc) := by
  let p := loc.position
  let fL : Nat → Query Node := fun c =>
    Oracle.sfSecret (query role) kL p c >>= fun v =>
      WotsC.walk (Oracle.sfStep (query role) kL.publicKey.seed p c) 0 v 15
  let fR : Nat → Query Node := fun c =>
    Oracle.sfSecret (query role) kR p c >>= fun v =>
      WotsC.walk (Oracle.sfStep (query role) kR.publicKey.seed p c) 0 v 15
  have each (c : Nat) :
      SwapRel (swapSecret kR.skSeed kR.skPrf) Eq (fL c) (fR c) := by
    apply (Query.SwapRel.sfSecret role kL kR sameSeed sameLayout p c).bind
    intro vL vR same
    subst vR
    apply Query.SwapRel.walk
    intro j v
    simpa only [← sameSeed] using
      Query.SwapRel.sfStep role kR.skSeed kR.skPrf kL.publicKey.seed p c j v
  have tips := Query.SwapRel.mapM fL fR each (List.range 32)
  change SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
    ((List.range 32).mapM fL >>= fun values =>
      truncate16 <$> query role (paddedSeed kL.publicKey.seed ++
        addressBytes p .wotsPk ++ values.flatMap Subtype.val))
    ((List.range 32).mapM fR >>= fun values =>
      truncate16 <$> query role (paddedSeed kR.publicKey.seed ++
        addressBytes p .wotsPk ++ values.flatMap Subtype.val))
  apply tips.bind
  intro valuesL valuesR same
  subst valuesR
  let a := paddedSeed kL.publicKey.seed ++ addressBytes p .wotsPk ++
    valuesL.flatMap Subtype.val
  have name : a = swapSecret kR.skSeed kR.skPrf a :=
    (swapSecret_of_not_seed_bearing kR.skSeed kR.skPrf a
      (sfLeaf_not_seed_bearing kL.publicKey.seed p _)).symm
  simpa only [← sameSeed] using
    Query.SwapRel.hash_trunc (swapSecret kR.skSeed kR.skPrf)
      role a a name

theorem Query.SwapRel.slLeaf (role : Phase) (skL skR prfR seed : Node)
    (p : Position) (index : Nat) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.slLeaf (query role) seed skL p index)
      (Oracle.slLeaf (query role) seed skR p index) := by
  let site : Stateless.Site := ⟨p,index⟩
  let fL : Nat → Query Node := fun c =>
    Oracle.slSecret (query role) seed skL site c >>= fun v =>
      WotsC.walk (Oracle.slStep (query role) seed site c) 0 v 15
  let fR : Nat → Query Node := fun c =>
    Oracle.slSecret (query role) seed skR site c >>= fun v =>
      WotsC.walk (Oracle.slStep (query role) seed site c) 0 v 15
  have each (c : Nat) :
      SwapRel (swapSecret skR prfR) Eq (fL c) (fR c) := by
    apply (Query.SwapRel.slSecret role skL skR prfR seed site c).bind
    intro vL vR same
    subst vR
    apply Query.SwapRel.walk
    intro j v
    exact Query.SwapRel.slStep role skR prfR seed site c j v
  have tips := Query.SwapRel.mapM fL fR each (List.range 35)
  change SwapRel (swapSecret skR prfR) Eq
    ((List.range 35).mapM fL >>= fun values =>
      truncate16 <$> query role (paddedSeed seed ++
        statelessAddressBytes p (.wotsPk index.toUInt32) ++
        values.flatMap Subtype.val))
    ((List.range 35).mapM fR >>= fun values =>
      truncate16 <$> query role (paddedSeed seed ++
        statelessAddressBytes p (.wotsPk index.toUInt32) ++
        values.flatMap Subtype.val))
  apply tips.bind
  intro valuesL valuesR same
  subst valuesR
  let a := paddedSeed seed ++
    statelessAddressBytes p (.wotsPk index.toUInt32) ++
      valuesL.flatMap Subtype.val
  have name : a = swapSecret skR prfR a :=
    (swapSecret_of_not_seed_bearing skR prfR a
      (slLeaf_not_seed_bearing seed ⟨p,index⟩ _)).symm
  exact Query.SwapRel.hash_trunc (swapSecret skR prfR) role a a name

theorem Query.SwapRel.tree
    {swap : Bytes → Bytes}
    (leafL leafR : Nat → Query Node)
    (parentL parentR : Nat → Nat → Node → Node → Query Node)
    (leafRel : ∀ i, SwapRel swap Eq (leafL i) (leafR i))
    (parentRel : ∀ h i l r,
      SwapRel swap Eq (parentL h i l r) (parentR h i l r))
    (height index : Nat) :
    SwapRel swap Eq
      (Oracle.tree leafL parentL height index)
      (Oracle.tree leafR parentR height index) := by
  induction height generalizing index with
  | zero => exact leafRel index
  | succ n ih =>
      change SwapRel swap Eq
        (Oracle.tree leafL parentL n (2*index) >>= fun l =>
          Oracle.tree leafL parentL n (2*index+1) >>= fun r =>
            parentL (n+1) index l r)
        (Oracle.tree leafR parentR n (2*index) >>= fun l =>
          Oracle.tree leafR parentR n (2*index+1) >>= fun r =>
            parentR (n+1) index l r)
      apply (ih (2*index)).bind
      intro lL lR sameL
      subst lR
      apply (ih (2*index+1)).bind
      intro rL rR sameR
      subst rR
      exact parentRel (n+1) index lL rL

theorem Query.SwapRel.fxValue (role : Phase) (kL kR : StatefulSecretKey)
    (sameSeed : kL.publicKey.seed = kR.publicKey.seed)
    (sameLayout : kL.layout = kR.layout)
    (loc : Location) (height : Nat) :
    SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
      (Oracle.fxValue (query role) kL loc height)
      (Oracle.fxValue (query role) kR loc height) := by
  induction height generalizing loc with
  | zero => exact Query.SwapRel.sfLeaf role kL kR sameSeed sameLayout loc
  | succ n ih =>
      by_cases shortcut : kL.layout.shape = .ux ∧ loc.index = 1
      · have shortcutR : kR.layout.shape = .ux ∧ loc.index = 1 := by
          simpa only [sameLayout] using shortcut
        simp only [Oracle.fxValue,shortcut,shortcutR]
        exact Query.SwapRel.sfLeaf role kL kR sameSeed sameLayout loc
      · have shortcutR : ¬(kR.layout.shape = .ux ∧ loc.index = 1) := by
          simpa only [sameLayout] using shortcut
        simp only [Oracle.fxValue,shortcut,shortcutR,ite_false]
        change SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
          (Oracle.fxValue (query role) kL (Fxmss.child loc 0) n >>=
            fun l => Oracle.fxValue (query role) kL (Fxmss.child loc 1) n >>=
              fun r => parentHash (query role) kL.publicKey.seed
                loc.position l r)
          (Oracle.fxValue (query role) kR (Fxmss.child loc 0) n >>=
            fun l => Oracle.fxValue (query role) kR (Fxmss.child loc 1) n >>=
              fun r => parentHash (query role) kR.publicKey.seed
                loc.position l r)
        apply (ih (Fxmss.child loc 0)).bind
        intro lL lR sameL
        subst lR
        apply (ih (Fxmss.child loc 1)).bind
        intro rL rR sameR
        subst rR
        simpa only [← sameSeed] using
          Query.SwapRel.sfParent role kR.skSeed kR.skPrf
            kL.publicKey.seed loc.position lL rL

theorem Query.SwapRel.fxOpening (role : Phase)
    (kL kR : StatefulSecretKey)
    (sameSeed : kL.publicKey.seed = kR.publicKey.seed)
    (sameLayout : kL.layout = kR.layout)
    (target loc : Location) (height : Nat) :
    SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
      (Oracle.fxOpening (query role) kL target loc height)
      (Oracle.fxOpening (query role) kR target loc height) := by
  induction height generalizing loc with
  | zero => exact .done _ _ rfl
  | succ n ih =>
      by_cases shortcut : kL.layout.shape = .ux ∧ loc.index = 1
      · have shortcutR : kR.layout.shape = .ux ∧ loc.index = 1 := by
          simpa only [sameLayout] using shortcut
        simp only [Oracle.fxOpening,shortcut,shortcutR]
        exact .done _ _ rfl
      · have shortcutR : ¬(kR.layout.shape = .ux ∧ loc.index = 1) := by
          simpa only [sameLayout] using shortcut
        simp only [Oracle.fxOpening,shortcut,shortcutR,ite_false]
        let bit := target.index.testBit (target.depth - (loc.depth+1))
        change SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
          (Oracle.fxOpening (query role) kL target
            (Fxmss.child loc bit.toNat) n >>= fun opt =>
              match opt with
              | some tail => Oracle.fxValue (query role) kL
                  (Fxmss.child loc (!bit).toNat) n >>= fun v =>
                    pure (some (tail ++ [v]))
              | _ => pure none)
          (Oracle.fxOpening (query role) kR target
            (Fxmss.child loc bit.toNat) n >>= fun opt =>
              match opt with
              | some tail => Oracle.fxValue (query role) kR
                  (Fxmss.child loc (!bit).toNat) n >>= fun v =>
                    pure (some (tail ++ [v]))
              | _ => pure none)
        apply (ih (Fxmss.child loc bit.toNat)).bind
        intro optL optR same
        subst optR
        cases optL with
        | none => exact .done _ _ rfl
        | some tail =>
            apply (Query.SwapRel.fxValue role kL kR sameSeed sameLayout
              (Fxmss.child loc (!bit).toNat) n).bind
            intro vL vR sameV
            subst vR
            exact .done _ _ rfl

theorem Query.SwapRel.chains
    {swap : Bytes → Bytes}
    (secretL secretR : Nat → Query Node)
    (stepL stepR : Nat → Nat → Node → Query Node)
    (secretRel : ∀ c, SwapRel swap Eq (secretL c) (secretR c))
    (stepRel : ∀ c j v,
      SwapRel swap Eq (stepL c j v) (stepR c j v))
    (chain : Nat) (digits : List Nat) :
    SwapRel swap Eq
      (Oracle.chains secretL stepL chain digits)
      (Oracle.chains secretR stepR chain digits) := by
  induction digits generalizing chain with
  | nil => exact .done _ _ rfl
  | cons digit rest ih =>
      change SwapRel swap Eq
        (secretL chain >>= fun v =>
          WotsC.walk (stepL chain) 0 v digit >>= fun tip =>
            Oracle.chains secretL stepL (chain+1) rest >>= fun tips =>
              pure (tip::tips))
        (secretR chain >>= fun v =>
          WotsC.walk (stepR chain) 0 v digit >>= fun tip =>
            Oracle.chains secretR stepR (chain+1) rest >>= fun tips =>
              pure (tip::tips))
      apply (secretRel chain).bind
      intro vL vR sameV
      subst vR
      have walked := Query.SwapRel.walk (stepL chain) (stepR chain)
        (stepRel chain) 0 vL digit
      apply walked.bind
      intro tipL tipR sameTip
      subst tipR
      apply (ih (chain+1)).bind
      intro tipsL tipsR sameTips
      subst tipsR
      exact .done _ _ rfl

/-- The complete executable keygen programs have corresponding raw-input
    names under any common stream of oracle replies. -/
theorem Query.SwapRel.generateKey
    (skL skR prfL prfR seed : Node) (layout : Layout) :
    SwapRel (swapSecret skR prfR)
      (fun kL kR : StatefulSecretKey => kL.publicKey = kR.publicKey)
      (Oracle.generateKey (query .keygen) skL prfL seed layout)
      (Oracle.generateKey (query .keygen) skR prfR seed layout) := by
  let leafL : Nat → Query Node :=
    Oracle.slLeaf (query .keygen) seed skL ⟨4,0⟩
  let leafR : Nat → Query Node :=
    Oracle.slLeaf (query .keygen) seed skR ⟨4,0⟩
  let parent : Nat → Nat → Node → Node → Query Node :=
    Oracle.slParent (query .keygen) seed ⟨4,0⟩
  have slTree : SwapRel (swapSecret skR prfR) Eq
      (Oracle.tree leafL parent Params.xmssHeight 0)
      (Oracle.tree leafR parent Params.xmssHeight 0) := by
    apply Query.SwapRel.tree
    · intro i
      exact Query.SwapRel.slLeaf .keygen skL skR prfR seed ⟨4,0⟩ i
    · intro h i l r
      exact Query.SwapRel.slParent .keygen skR prfR seed ⟨4,0⟩ h i l r
  change SwapRel (swapSecret skR prfR)
    (fun kL kR : StatefulSecretKey => kL.publicKey = kR.publicKey)
    (Oracle.tree leafL parent Params.xmssHeight 0 >>= fun sl =>
      let base : StatefulSecretKey := ⟨skL,prfL,layout,⟨seed,sl,seed⟩⟩
      Oracle.fxValue (query .keygen) base Fxmss.root layout.depth >>=
        fun sf => pure {base with publicKey := ⟨seed,sl,sf⟩})
    (Oracle.tree leafR parent Params.xmssHeight 0 >>= fun sl =>
      let base : StatefulSecretKey := ⟨skR,prfR,layout,⟨seed,sl,seed⟩⟩
      Oracle.fxValue (query .keygen) base Fxmss.root layout.depth >>=
        fun sf => pure {base with publicKey := ⟨seed,sl,sf⟩})
  apply slTree.bind
  intro slL slR sameSl
  subst slR
  let baseL : StatefulSecretKey := ⟨skL,prfL,layout,⟨seed,slL,seed⟩⟩
  let baseR : StatefulSecretKey := ⟨skR,prfR,layout,⟨seed,slL,seed⟩⟩
  have sfTree := Query.SwapRel.fxValue .keygen baseL baseR rfl rfl
    Fxmss.root layout.depth
  apply sfTree.bind
  intro sfL sfR sameSf
  subst sfR
  exact .done _ _ rfl

/-- Actual depth-eight keygen traces from the same ideal tape align their
    serialized raw inputs in both seed-swap directions. -/
theorem depth8_seed_keygen_swapped
    (skL skR prfL prfR seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : Work.bxKeygenDraws ≤ ds.length)
    {kL kR : StatefulSecretKey} {trL trR : Trace} {tL tR : Table}
    (runL : (Oracle.generateKey (query .keygen) skL prfL seed layout).sample
      ⟨[],ds⟩ = some (kL,trL,tL))
    (runR : (Oracle.generateKey (query .keygen) skR prfR seed layout).sample
      ⟨[],ds⟩ = some (kR,trR,tR)) :
    SwappedTrace (swapSecret skR prfR) trL trR ∧
      SwappedTrace (swapSecret skL prfL) trR trL := by
  have outputs : trL.map Entry.output = trR.map Entry.output := by
    cases shape : layout.shape with
    | ux =>
        have len : Work.uxKeygenDraws ≤ ds.length := by
          dsimp [Work.uxKeygenDraws,Work.bxKeygenDraws] at *
          omega
        have first := Work.ux_keygen_output_trace skL prfL seed layout
          shape depth len runL
        have second := Work.ux_keygen_output_trace skR prfR seed layout
          shape depth len runR
        exact first.trans second.symm
    | bx =>
        obtain ⟨_,_,_,_,run,_,_,first⟩ :=
          Work.bx_keygen_tape skL prfL seed layout shape depth ds length
        rw [runL] at run
        cases run
        obtain ⟨_,_,_,_,run,_,_,second⟩ :=
          Work.bx_keygen_tape skR prfR seed layout shape depth ds length
        rw [runR] at run
        cases run
        exact first.trans second.symm
  have auditedL := ROM.sampled_audit runL
  have auditedR := ROM.sampled_audit runR
  have traceL :
      ((Oracle.generateKey (query .keygen) skL prfL seed layout).audit
        (ROM.world tL).digest).2 = trL := congrArg Prod.snd auditedL
  have traceR :
      ((Oracle.generateKey (query .keygen) skR prfR seed layout).audit
        (ROM.world tR).digest).2 = trR := congrArg Prod.snd auditedR
  constructor
  · have aligned := Query.SwapRel.audit_inputs
      (Query.SwapRel.generateKey skL skR prfL prfR seed layout)
      (ROM.world tL).digest (ROM.world tR).digest
      (by simpa only [traceL,traceR] using outputs)
    simpa only [SwappedTrace,traceL,traceR] using aligned
  · have aligned := Query.SwapRel.audit_inputs
      (Query.SwapRel.generateKey skR skL prfR prfL seed layout)
      (ROM.world tR).digest (ROM.world tL).digest
      (by simpa only [traceL,traceR] using outputs.symm)
    simpa only [SwappedTrace,traceL,traceR] using aligned

theorem Query.SwapRel.sfHmac (skR prfL prfR : Node)
    (tail : Bytes) (minimum : 25 ≤ tail.length) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.hmac (query .signing)
        (prfL.val ++ List.replicate 48 255) tail)
      (Oracle.hmac (query .signing)
        (prfR.val ++ List.replicate 48 255) tail) := by
  let keyL := prfL.val ++ List.replicate 48 255
  let keyR := prfR.val ++ List.replicate 48 255
  change SwapRel (swapSecret skR prfR) Eq
    (Query.ask .signing (keyL.map (· ^^^ 0x36) ++ tail)
      (fun inner => truncate16 <$> query .signing
        (keyL.map (· ^^^ 0x5c) ++ inner.val)))
    (Query.ask .signing (keyR.map (· ^^^ 0x36) ++ tail)
      (fun inner => truncate16 <$> query .signing
        (keyR.map (· ^^^ 0x5c) ++ inner.val)))
  apply Query.SwapRel.ask
  · exact (swapSecret_sfHmacInner skR prfL prfR tail minimum).symm
  · intro inner
    exact Query.SwapRel.hash_trunc _ .signing _ _
      (swapSecret_sfHmacOuter skR prfL prfR inner).symm

theorem Query.SwapRel.slHmac (skR prfL prfR : Node)
    (tail : Bytes) (minimum : 25 ≤ tail.length) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.hmac (query .signing)
        (prfL.val ++ List.replicate 48 0) tail)
      (Oracle.hmac (query .signing)
        (prfR.val ++ List.replicate 48 0) tail) := by
  let keyL := prfL.val ++ List.replicate 48 0
  let keyR := prfR.val ++ List.replicate 48 0
  change SwapRel (swapSecret skR prfR) Eq
    (Query.ask .signing (keyL.map (· ^^^ 0x36) ++ tail)
      (fun inner => truncate16 <$> query .signing
        (keyL.map (· ^^^ 0x5c) ++ inner.val)))
    (Query.ask .signing (keyR.map (· ^^^ 0x36) ++ tail)
      (fun inner => truncate16 <$> query .signing
        (keyR.map (· ^^^ 0x5c) ++ inner.val)))
  apply Query.SwapRel.ask
  · exact (swapSecret_slHmacInner skR prfL prfR tail minimum).symm
  · intro inner
    exact Query.SwapRel.hash_trunc _ .signing _ _
      (swapSecret_slHmacOuter skR prfL prfR inner).symm

theorem Query.SwapRel.messageHash (skR prfR r seed root : Node)
    (p : Position) (framed : Bytes)
    (nonzero : seed.val ≠ List.replicate 16 0)
    (ne54 : p.height ≠ 54) (ne201 : p.height ≠ 201)
    (ne92 : p.height ≠ 92) (ne163 : p.height ≠ 163) :
    SwapRel (swapSecret skR prfR) Eq
      (messageHash (query .signing) r seed root p framed)
      (messageHash (query .signing) r seed root p framed) := by
  let inner := r.val ++ seed.val ++ root.val ++ p.bytes ++ framed
  let outer := fun (d : Digest) => r.val ++ seed.val ++ d.val ++ p.bytes
  change SwapRel (swapSecret skR prfR) Eq
    (Query.ask .signing inner (fun d => query .signing (outer d)))
    (Query.ask .signing inner (fun d => query .signing (outer d)))
  apply Query.SwapRel.ask
  · exact (swapSecret_of_not_seed_bearing skR prfR inner
      (message_inner_not_seed_bearing r seed root p framed
        nonzero ne54 ne201 ne92 ne163)).symm
  · intro d
    apply Query.SwapRel.ask
    · exact (swapSecret_of_not_seed_bearing skR prfR (outer d)
        (message_outer_not_seed_bearing r seed d p)).symm
    · intro reply
      exact .done _ _ rfl

theorem Query.SwapRel.grindHash (skR prfR seed : Node)
    (p : Position) (digest : Digest) (counter : UInt16) :
    SwapRel (swapSecret skR prfR) Eq
      (grindHash (query .signing) seed p digest counter)
      (grindHash (query .signing) seed p digest counter) := by
  let a := grindInput seed p digest counter
  change SwapRel (swapSecret skR prfR) Eq
    (truncate16 <$> query .signing a)
    (truncate16 <$> query .signing a)
  exact Query.SwapRel.hash_trunc _ .signing a a
    (swapSecret_of_not_seed_bearing skR prfR a
      (grind_not_seed_bearing seed p digest counter)).symm

theorem Query.SwapRel.map
    {swap : Bytes → Bytes} {α β : Type}
    {left right : Query α}
    (related : SwapRel swap Eq left right) (f : α → β) :
    SwapRel swap Eq (f <$> left) (f <$> right) := by
  apply related.bind
  intro x y same
  subst y
  exact .done _ _ rfl

theorem Query.SwapRel.grind
    {swap : Bytes → Bytes}
    (testL testR : UInt16 → Query (Option (List Nat)))
    (testRel : ∀ c, SwapRel swap Eq (testL c) (testR c))
    (start fuel : Nat) :
    SwapRel swap Eq
      (Oracle.grind testL start fuel)
      (Oracle.grind testR start fuel) := by
  induction fuel generalizing start with
  | zero => exact .done _ _ rfl
  | succ n ih =>
      change SwapRel swap Eq
        (testL start.toUInt16 >>= fun result =>
          match result with
          | some ds => pure (some (start.toUInt16,ds))
          | none => Oracle.grind testL (start+1) n)
        (testR start.toUInt16 >>= fun result =>
          match result with
          | some ds => pure (some (start.toUInt16,ds))
          | none => Oracle.grind testR (start+1) n)
      apply (testRel start.toUInt16).bind
      intro resultL resultR same
      subst resultR
      cases resultL with
      | none => exact ih (start+1)
      | some ds => exact .done _ _ rfl

end Shrincs.Security.ROM.FirstHidden
