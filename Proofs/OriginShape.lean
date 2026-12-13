import Proofs.OriginSelectedTrace
import Proofs.OriginWalk
import Proofs.OriginNodeWalk
import Proofs.OriginKeygen
import Proofs.SelectedDivergence
import Proofs.SampledReduction

namespace Shrincs.Security.ROM.FirstHidden
open Shared

/-- Two source-aware programs have the same hash-call control structure and
    source expressions for every possible pair of oracle replies. Their
    returned values and raw input bytes may differ. -/
inductive OriginQuery.ShapeEq : OriginQuery α → OriginQuery β → Prop where
  | done (left : α) (right : β) : ShapeEq (.done left) (.done right)
  | ask (phase : Phase) (expr : OriginExpr)
      (left : Digest → OriginQuery α) (right : Digest → OriginQuery β)
      (next : ∀ dl dr, ShapeEq (left dl) (right dr)) :
      ShapeEq (.ask phase expr left) (.ask phase expr right)

/-- Shape equality with a relation on the terminal values. -/
inductive OriginQuery.ShapeRel (R : α → β → Prop) :
    OriginQuery α → OriginQuery β → Prop where
  | done (left : α) (right : β) (related : R left right) :
      ShapeRel R (.done left) (.done right)
  | ask (phase : Phase) (expr : OriginExpr)
      (left : Digest → OriginQuery α) (right : Digest → OriginQuery β)
      (next : ∀ dl dr, ShapeRel R (left dl) (right dr)) :
      ShapeRel R (.ask phase expr left) (.ask phase expr right)

theorem OriginQuery.ShapeRel.shapeEq
    {R : α → β → Prop} {left : OriginQuery α} {right : OriginQuery β}
    (h : ShapeRel R left right) : ShapeEq left right := by
  induction h with
  | done => exact .done _ _
  | ask phase expr left right next ih =>
      exact .ask phase expr left right ih

theorem OriginQuery.ShapeRel.bindAt_len
    {R : α → β → Prop} {S : γ → δ → Prop}
    {left : OriginQuery α} {right : OriginQuery β}
    (shape : ShapeRel R left right)
    (keyL keyR : StatefulSecretKey) (pastL pastR : Trace)
    (sameLength : pastL.length = pastR.length)
    (nextL : α → Trace → OriginQuery γ)
    (nextR : β → Trace → OriginQuery δ)
    (nextShape : ∀ valueL valueR trL trR,
      R valueL valueR → trL.length = trR.length →
      ShapeRel S (nextL valueL trL) (nextR valueR trR)) :
    ShapeRel S (left.bindAt keyL pastL nextL)
      (right.bindAt keyR pastR nextR) := by
  induction shape generalizing pastL pastR with
  | done valueL valueR related =>
      exact nextShape valueL valueR pastL pastR related sameLength
  | ask phase expr left right next ih =>
      exact .ask phase expr _ _ (fun dl dr =>
        ih dl dr
          (pastL ++ [⟨phase,expr.eval keyL pastL,dl⟩])
          (pastR ++ [⟨phase,expr.eval keyR pastR,dr⟩])
          (by simp [sameLength]))

/-- Shape equality implies equality of the selected source expression at
    every hash-call coordinate, even when the two oracle tapes and key
    records differ. -/
theorem OriginQuery.ShapeEq.selected_exprs
    {left : OriginQuery α} {right : OriginQuery β}
    (shape : ShapeEq left right) :
    ∀ (keyL keyR : StatefulSecretKey) (pastL pastR : Trace)
      (hashL hashR : Bytes → Digest),
      ((left.selectedAudit keyL pastL hashL).2.map Prod.fst) =
        ((right.selectedAudit keyR pastR hashR).2.map Prod.fst) := by
  induction shape with
  | done => intro _ _ _ _ _ _; rfl
  | ask phase expr left right next ih =>
      intro keyL keyR pastL pastR hashL hashR
      simp only [OriginQuery.selectedAudit,List.map_cons]
      apply congrArg (List.cons expr)
      exact ih (hashL (expr.eval keyL pastL))
        (hashR (expr.eval keyR pastR)) keyL keyR
        (pastL ++ [⟨phase,expr.eval keyL pastL,
          hashL (expr.eval keyL pastL)⟩])
        (pastR ++ [⟨phase,expr.eval keyR pastR,
          hashR (expr.eval keyR pastR)⟩]) hashL hashR

/-- Source-shape alignment is preserved by trace-aware sequential
    composition, provided every pair of terminal continuations aligns. -/
theorem OriginQuery.ShapeEq.bindAt
    {left : OriginQuery α} {right : OriginQuery β}
    (shape : ShapeEq left right)
    (keyL keyR : StatefulSecretKey) (pastL pastR : Trace)
    (nextL : α → Trace → OriginQuery γ)
    (nextR : β → Trace → OriginQuery δ)
    (nextShape : ∀ valueL valueR trL trR,
      ShapeEq (nextL valueL trL) (nextR valueR trR)) :
    ShapeEq (left.bindAt keyL pastL nextL)
      (right.bindAt keyR pastR nextR) := by
  induction shape generalizing pastL pastR with
  | done valueL valueR => exact nextShape valueL valueR pastL pastR
  | ask phase expr left right next ih =>
      exact .ask phase expr _ _ (fun dl dr =>
        ih dl dr
          (pastL ++ [⟨phase,expr.eval keyL pastL,dl⟩])
          (pastR ++ [⟨phase,expr.eval keyR pastR,dr⟩]))

theorem OriginQuery.ShapeEq.bindAt_len
    {left : OriginQuery α} {right : OriginQuery β}
    (shape : ShapeEq left right)
    (keyL keyR : StatefulSecretKey) (pastL pastR : Trace)
    (sameLength : pastL.length = pastR.length)
    (nextL : α → Trace → OriginQuery γ)
    (nextR : β → Trace → OriginQuery δ)
    (nextShape : ∀ valueL valueR trL trR,
      trL.length = trR.length →
      ShapeEq (nextL valueL trL) (nextR valueR trR)) :
    ShapeEq (left.bindAt keyL pastL nextL)
      (right.bindAt keyR pastR nextR) := by
  induction shape generalizing pastL pastR with
  | done valueL valueR => exact nextShape valueL valueR pastL pastR sameLength
  | ask phase expr left right next ih =>
      exact .ask phase expr _ _ (fun dl dr =>
        ih dl dr
          (pastL ++ [⟨phase,expr.eval keyL pastL,dl⟩])
          (pastR ++ [⟨phase,expr.eval keyR pastR,dr⟩])
          (by simp [sameLength]))

/-- A stateful WOTS+C walk selects the same predecessor expression at each
    step regardless of the intermediate hash replies or starting node. -/
theorem sfWalk_shape (phase : Phase) (p : Position)
    (chain producer start n : Nat) (left right : Node) :
    OriginQuery.ShapeEq
      (sfWalkOriginQuery phase p chain producer left start n)
      (sfWalkOriginQuery phase p chain producer right start n) := by
  induction n generalizing producer start left right with
  | zero => exact .done _ _
  | succ n ih =>
      exact .ask phase (sfChainOrigin p chain.toUInt32 start.toUInt32 producer)
        _ _ (fun dl dr => ih (producer+1) (start+1)
          (truncate16 dl) (truncate16 dr))

theorem slWalk_shape (phase : Phase) (site : Stateless.Site)
    (chain producer start n : Nat) (left right : Node) :
    OriginQuery.ShapeEq
      (slWalkOriginQuery phase site chain producer left start n)
      (slWalkOriginQuery phase site chain producer right start n) := by
  induction n generalizing producer start left right with
  | zero => exact .done _ _
  | succ n ih =>
      exact .ask phase (slChainOrigin site chain start producer)
        _ _ (fun dl dr => ih (producer+1) (start+1)
          (truncate16 dl) (truncate16 dr))

/-- In the tagged stateful walk, intermediate node values may differ but the
    next source expression is selected solely from the previous node's source
    coordinate. Equal trace lengths and source labels suffice for shape
    alignment across two oracle tapes. -/
theorem sfWalkNode_shape (phase : Phase) (p : Position) (chain start n : Nat)
    (keyL keyR : StatefulSecretKey) (pastL pastR : Trace)
    (nodeL nodeR : OriginNode)
    (length : pastL.length = pastR.length)
    (source : nodeL.source = nodeR.source) :
    OriginQuery.ShapeEq
      (sfWalkNodeQuery phase keyL pastL p chain start nodeL n)
      (sfWalkNodeQuery phase keyR pastR p chain start nodeR n) := by
  induction n generalizing start pastL pastR nodeL nodeR with
  | zero => exact .done _ _
  | succ n ih =>
      have expr : sfStepFromOriginExpr p chain start nodeL =
          sfStepFromOriginExpr p chain start nodeR := by
        simp [sfStepFromOriginExpr,source]
      simp only [sfWalkNodeQuery]
      rw [expr]
      apply OriginQuery.ShapeEq.ask
      intro dl dr
      exact ih (start+1)
        (pastL ++ [⟨phase,(sfStepFromOriginExpr p chain start nodeR).eval keyL pastL,dl⟩])
        (pastR ++ [⟨phase,(sfStepFromOriginExpr p chain start nodeR).eval keyR pastR,dr⟩])
        (OriginNode.fromReply pastL dl) (OriginNode.fromReply pastR dr)
        (by simp [length]) (by simp [OriginNode.fromReply,length])

theorem sfChainNode_shape (phase : Phase) (key : StatefulSecretKey)
    (pastL pastR : Trace) (p : Position) (chain steps : Nat)
    (length : pastL.length = pastR.length) :
    OriginQuery.ShapeEq
      (sfChainNodeQuery phase key pastL p chain steps)
      (sfChainNodeQuery phase key pastR p chain steps) := by
  change OriginQuery.ShapeEq
    (.ask phase (sfSecretOrigin key p chain)
      (fun dl => sfWalkNodeQuery phase key
        (pastL ++ [⟨phase,(sfSecretOrigin key p chain).eval key pastL,dl⟩])
        p chain 0 (OriginNode.fromReply pastL dl) steps))
    (.ask phase (sfSecretOrigin key p chain)
      (fun dr => sfWalkNodeQuery phase key
        (pastR ++ [⟨phase,(sfSecretOrigin key p chain).eval key pastR,dr⟩])
        p chain 0 (OriginNode.fromReply pastR dr) steps))
  apply OriginQuery.ShapeEq.ask
  intro dl dr
  exact sfWalkNode_shape phase p chain 0 steps key key
    (pastL ++ [⟨phase,(sfSecretOrigin key p chain).eval key pastL,dl⟩])
    (pastR ++ [⟨phase,(sfSecretOrigin key p chain).eval key pastR,dr⟩])
    (OriginNode.fromReply pastL dl) (OriginNode.fromReply pastR dr)
    (by simp [length]) (by simp [OriginNode.fromReply,length])

/-- The tagged walk returns nodes with equal source labels on both tapes. -/
theorem sfWalkNode_rel (phase : Phase) (p : Position) (chain start n : Nat)
    (keyL keyR : StatefulSecretKey) (pastL pastR : Trace)
    (nodeL nodeR : OriginNode)
    (length : pastL.length = pastR.length)
    (source : nodeL.source = nodeR.source) :
    OriginQuery.ShapeRel (fun l r : OriginNode => l.source = r.source)
      (sfWalkNodeQuery phase keyL pastL p chain start nodeL n)
      (sfWalkNodeQuery phase keyR pastR p chain start nodeR n) := by
  induction n generalizing start pastL pastR nodeL nodeR with
  | zero => exact .done _ _ source
  | succ n ih =>
      have expr : sfStepFromOriginExpr p chain start nodeL =
          sfStepFromOriginExpr p chain start nodeR := by
        simp [sfStepFromOriginExpr,source]
      simp only [sfWalkNodeQuery]
      rw [expr]
      apply OriginQuery.ShapeRel.ask
      intro dl dr
      exact ih (start+1)
        (pastL ++ [⟨phase,(sfStepFromOriginExpr p chain start nodeR).eval keyL pastL,dl⟩])
        (pastR ++ [⟨phase,(sfStepFromOriginExpr p chain start nodeR).eval keyR pastR,dr⟩])
        (OriginNode.fromReply pastL dl) (OriginNode.fromReply pastR dr)
        (by simp [length]) (by simp [OriginNode.fromReply,length])

theorem sfChainNode_rel (phase : Phase) (keyL keyR : StatefulSecretKey)
    (pastL pastR : Trace) (p : Position) (chain steps : Nat)
    (layout : keyL.layout = keyR.layout)
    (length : pastL.length = pastR.length) :
    OriginQuery.ShapeRel (fun l r : OriginNode => l.source = r.source)
      (sfChainNodeQuery phase keyL pastL p chain steps)
      (sfChainNodeQuery phase keyR pastR p chain steps) := by
  have expr : sfSecretOrigin keyL p chain = sfSecretOrigin keyR p chain := by
    simp [sfSecretOrigin,layout]
  change OriginQuery.ShapeRel _
    (.ask phase (sfSecretOrigin keyL p chain)
      (fun dl => sfWalkNodeQuery phase keyL
        (pastL ++ [⟨phase,(sfSecretOrigin keyL p chain).eval keyL pastL,dl⟩])
        p chain 0 (OriginNode.fromReply pastL dl) steps))
    (.ask phase (sfSecretOrigin keyR p chain)
      (fun dr => sfWalkNodeQuery phase keyR
        (pastR ++ [⟨phase,(sfSecretOrigin keyR p chain).eval keyR pastR,dr⟩])
        p chain 0 (OriginNode.fromReply pastR dr) steps))
  rw [expr]
  apply OriginQuery.ShapeRel.ask
  intro dl dr
  exact sfWalkNode_rel phase p chain 0 steps keyL keyR
    (pastL ++ [⟨phase,(sfSecretOrigin keyR p chain).eval keyL pastL,dl⟩])
    (pastR ++ [⟨phase,(sfSecretOrigin keyR p chain).eval keyR pastR,dr⟩])
    (OriginNode.fromReply pastL dl) (OriginNode.fromReply pastR dr)
    (by simp [length]) (by simp [OriginNode.fromReply,length])

theorem sfNodeChains_rel (phase : Phase) (keyL keyR : StatefulSecretKey)
    (pastL pastR : Trace) (p : Position) (chain : Nat) (digits : List Nat)
    (layout : keyL.layout = keyR.layout)
    (length : pastL.length = pastR.length) :
    OriginQuery.ShapeRel
      (fun l r : List OriginNode => l.map OriginNode.source = r.map OriginNode.source)
      (sfNodeChainsQuery phase keyL pastL p chain digits)
      (sfNodeChainsQuery phase keyR pastR p chain digits) := by
  induction digits generalizing pastL pastR chain with
  | nil => exact .done _ _ rfl
  | cons digit rest ih =>
      simp only [sfNodeChainsQuery]
      apply OriginQuery.ShapeRel.bindAt_len
        (sfChainNode_rel phase keyL keyR pastL pastR p chain digit layout length)
        keyL keyR pastL pastR length
      intro tipL tipR trL trR sameTip sameLen
      apply OriginQuery.ShapeRel.bindAt_len
        (ih trL trR (chain+1) sameLen)
        keyL keyR trL trR sameLen
      intro tipsL tipsR _ _ sameTips _
      exact .done _ _ (by simp [sameTip,sameTips])

theorem concatNodes_eq_of_sources
    (left right : List OriginNode)
    (sources : left.map OriginNode.source = right.map OriginNode.source) :
    OriginExpr.concatNodes left = OriginExpr.concatNodes right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rfl
      | cons _ _ => simp at sources
  | cons head tail ih =>
      cases right with
      | nil => simp at sources
      | cons other rest =>
          simp only [List.map_cons,List.cons.injEq] at sources
          simp [OriginExpr.concatNodes,sources.1,ih rest sources.2]

theorem sfLeafOrigin_rel (phase : Phase) (keyL keyR : StatefulSecretKey)
    (pastL pastR : Trace) (loc : Location)
    (layout : keyL.layout = keyR.layout)
    (length : pastL.length = pastR.length) :
    OriginQuery.ShapeRel (fun l r : OriginNode => l.source = r.source)
      (sfLeafOriginQuery phase keyL pastL loc)
      (sfLeafOriginQuery phase keyR pastR loc) := by
  simp only [sfLeafOriginQuery]
  apply OriginQuery.ShapeRel.bindAt_len
    (sfNodeChains_rel phase keyL keyR pastL pastR loc.position 0
      (List.replicate 32 15) layout length)
    keyL keyR pastL pastR length
  intro tipsL tipsR trL trR sameTips sameLen
  have expr : sfLeafFromOriginsExpr loc.position tipsL =
      sfLeafFromOriginsExpr loc.position tipsR := by
    simp [sfLeafFromOriginsExpr,concatNodes_eq_of_sources tipsL tipsR sameTips]
  change OriginQuery.ShapeRel _
    (.ask phase (sfLeafFromOriginsExpr loc.position tipsL)
      (fun d => .done (OriginNode.fromReply trL d)))
    (.ask phase (sfLeafFromOriginsExpr loc.position tipsR)
      (fun d => .done (OriginNode.fromReply trR d)))
  rw [expr]
  apply OriginQuery.ShapeRel.ask
  intro dl dr
  exact .done _ _ (by simp [OriginNode.fromReply,sameLen])

theorem sfTreeOrigin_rel (phase : Phase) (keyL keyR : StatefulSecretKey)
    (pastL pastR : Trace) (loc : Location) (height : Nat)
    (layout : keyL.layout = keyR.layout)
    (length : pastL.length = pastR.length) :
    OriginQuery.ShapeRel (fun l r : OriginNode => l.source = r.source)
      (sfTreeOriginQuery phase keyL pastL loc height)
      (sfTreeOriginQuery phase keyR pastR loc height) := by
  induction height generalizing pastL pastR loc with
  | zero => exact sfLeafOrigin_rel phase keyL keyR pastL pastR loc layout length
  | succ n ih =>
      by_cases shortcut : keyL.layout.shape = .ux ∧ loc.index = 1
      · have shortcutR : keyR.layout.shape = .ux ∧ loc.index = 1 := by
          simpa only [layout] using shortcut
        simp only [sfTreeOriginQuery,shortcut,shortcutR]
        exact sfLeafOrigin_rel phase keyL keyR pastL pastR loc layout length
      · have shortcutR : ¬(keyR.layout.shape = .ux ∧ loc.index = 1) := by
          simpa only [layout] using shortcut
        simp only [sfTreeOriginQuery,shortcut,shortcutR,ite_false]
        apply OriginQuery.ShapeRel.bindAt_len
          (ih pastL pastR (Fxmss.child loc 0) length)
          keyL keyR pastL pastR length
        intro left right trL trR sameLeft sameLen
        apply OriginQuery.ShapeRel.bindAt_len
          (ih trL trR (Fxmss.child loc 1) sameLen)
          keyL keyR trL trR sameLen
        intro leftR rightR trLL trRR sameRight sameLenR
        have expr : sfParentFromOriginExpr loc.position left leftR =
            sfParentFromOriginExpr loc.position right rightR := by
          simp [sfParentFromOriginExpr,sameLeft,sameRight]
        change OriginQuery.ShapeRel _
          (.ask phase (sfParentFromOriginExpr loc.position left leftR)
            (fun d => .done (OriginNode.fromReply trLL d)))
          (.ask phase (sfParentFromOriginExpr loc.position right rightR)
            (fun d => .done (OriginNode.fromReply trRR d)))
        rw [expr]
        apply OriginQuery.ShapeRel.ask
        intro dl dr
        exact .done _ _ (by simp [OriginNode.fromReply,sameLenR])

theorem slWalkNode_rel (phase : Phase) (site : Stateless.Site)
    (chain start n : Nat) (keyL keyR : StatefulSecretKey)
    (pastL pastR : Trace) (nodeL nodeR : OriginNode)
    (length : pastL.length = pastR.length)
    (source : nodeL.source = nodeR.source) :
    OriginQuery.ShapeRel (fun l r : OriginNode => l.source = r.source)
      (slWalkNodeQuery phase keyL pastL site chain start nodeL n)
      (slWalkNodeQuery phase keyR pastR site chain start nodeR n) := by
  induction n generalizing start pastL pastR nodeL nodeR with
  | zero => exact .done _ _ source
  | succ n ih =>
      have expr : slStepFromOriginExpr site chain start nodeL =
          slStepFromOriginExpr site chain start nodeR := by
        simp [slStepFromOriginExpr,source]
      simp only [slWalkNodeQuery]
      rw [expr]
      apply OriginQuery.ShapeRel.ask
      intro dl dr
      exact ih (start+1)
        (pastL ++ [⟨phase,(slStepFromOriginExpr site chain start nodeR).eval keyL pastL,dl⟩])
        (pastR ++ [⟨phase,(slStepFromOriginExpr site chain start nodeR).eval keyR pastR,dr⟩])
        (OriginNode.fromReply pastL dl) (OriginNode.fromReply pastR dr)
        (by simp [length]) (by simp [OriginNode.fromReply,length])

theorem slChainNode_rel (phase : Phase) (keyL keyR : StatefulSecretKey)
    (pastL pastR : Trace) (site : Stateless.Site) (chain steps : Nat)
    (length : pastL.length = pastR.length) :
    OriginQuery.ShapeRel (fun l r : OriginNode => l.source = r.source)
      (slChainNodeQuery phase keyL pastL site chain steps)
      (slChainNodeQuery phase keyR pastR site chain steps) := by
  change OriginQuery.ShapeRel _
    (.ask phase (slSecretOrigin site chain)
      (fun dl => slWalkNodeQuery phase keyL
        (pastL ++ [⟨phase,(slSecretOrigin site chain).eval keyL pastL,dl⟩])
        site chain 0 (OriginNode.fromReply pastL dl) steps))
    (.ask phase (slSecretOrigin site chain)
      (fun dr => slWalkNodeQuery phase keyR
        (pastR ++ [⟨phase,(slSecretOrigin site chain).eval keyR pastR,dr⟩])
        site chain 0 (OriginNode.fromReply pastR dr) steps))
  apply OriginQuery.ShapeRel.ask
  intro dl dr
  exact slWalkNode_rel phase site chain 0 steps keyL keyR
    (pastL ++ [⟨phase,(slSecretOrigin site chain).eval keyL pastL,dl⟩])
    (pastR ++ [⟨phase,(slSecretOrigin site chain).eval keyR pastR,dr⟩])
    (OriginNode.fromReply pastL dl) (OriginNode.fromReply pastR dr)
    (by simp [length]) (by simp [OriginNode.fromReply,length])

theorem slNodeChains_rel (phase : Phase) (keyL keyR : StatefulSecretKey)
    (pastL pastR : Trace) (site : Stateless.Site) (chain : Nat)
    (digits : List Nat) (length : pastL.length = pastR.length) :
    OriginQuery.ShapeRel
      (fun l r : List OriginNode => l.map OriginNode.source = r.map OriginNode.source)
      (slNodeChainsQuery phase keyL pastL site chain digits)
      (slNodeChainsQuery phase keyR pastR site chain digits) := by
  induction digits generalizing pastL pastR chain with
  | nil => exact .done _ _ rfl
  | cons digit rest ih =>
      simp only [slNodeChainsQuery]
      apply OriginQuery.ShapeRel.bindAt_len
        (slChainNode_rel phase keyL keyR pastL pastR site chain digit length)
        keyL keyR pastL pastR length
      intro tipL tipR trL trR sameTip sameLen
      apply OriginQuery.ShapeRel.bindAt_len
        (ih trL trR (chain+1) sameLen)
        keyL keyR trL trR sameLen
      intro tipsL tipsR _ _ sameTips _
      exact .done _ _ (by simp [sameTip,sameTips])

theorem slLeafOrigin_rel (phase : Phase) (keyL keyR : StatefulSecretKey)
    (pastL pastR : Trace) (p : Position) (keypair : Nat)
    (length : pastL.length = pastR.length) :
    OriginQuery.ShapeRel (fun l r : OriginNode => l.source = r.source)
      (slLeafOriginQuery phase keyL pastL p keypair)
      (slLeafOriginQuery phase keyR pastR p keypair) := by
  simp only [slLeafOriginQuery]
  apply OriginQuery.ShapeRel.bindAt_len
    (slNodeChains_rel phase keyL keyR pastL pastR ⟨p,keypair⟩ 0
      (List.replicate 35 15) length)
    keyL keyR pastL pastR length
  intro tipsL tipsR trL trR sameTips sameLen
  have expr : slLeafFromOriginsExpr p keypair tipsL =
      slLeafFromOriginsExpr p keypair tipsR := by
    simp [slLeafFromOriginsExpr,concatNodes_eq_of_sources tipsL tipsR sameTips]
  change OriginQuery.ShapeRel _
    (.ask phase (slLeafFromOriginsExpr p keypair tipsL)
      (fun d => .done (OriginNode.fromReply trL d)))
    (.ask phase (slLeafFromOriginsExpr p keypair tipsR)
      (fun d => .done (OriginNode.fromReply trR d)))
  rw [expr]
  apply OriginQuery.ShapeRel.ask
  intro dl dr
  exact .done _ _ (by simp [OriginNode.fromReply,sameLen])

theorem slTreeOrigin_rel (phase : Phase) (keyL keyR : StatefulSecretKey)
    (pastL pastR : Trace) (p : Position) (height index : Nat)
    (length : pastL.length = pastR.length) :
    OriginQuery.ShapeRel (fun l r : OriginNode => l.source = r.source)
      (slTreeOriginQuery phase keyL pastL p height index)
      (slTreeOriginQuery phase keyR pastR p height index) := by
  induction height generalizing pastL pastR index with
  | zero => exact slLeafOrigin_rel phase keyL keyR pastL pastR p index length
  | succ n ih =>
      simp only [slTreeOriginQuery]
      apply OriginQuery.ShapeRel.bindAt_len
        (ih pastL pastR (2*index) length)
        keyL keyR pastL pastR length
      intro left right trL trR sameLeft sameLen
      apply OriginQuery.ShapeRel.bindAt_len
        (ih trL trR (2*index+1) sameLen)
        keyL keyR trL trR sameLen
      intro leftR rightR trLL trRR sameRight sameLenR
      have expr : slParentFromOriginExpr p (n+1) index left leftR =
          slParentFromOriginExpr p (n+1) index right rightR := by
        simp [slParentFromOriginExpr,sameLeft,sameRight]
      change OriginQuery.ShapeRel _
        (.ask phase (slParentFromOriginExpr p (n+1) index left leftR)
          (fun d => .done (OriginNode.fromReply trLL d)))
        (.ask phase (slParentFromOriginExpr p (n+1) index right rightR)
          (fun d => .done (OriginNode.fromReply trRR d)))
      rw [expr]
      apply OriginQuery.ShapeRel.ask
      intro dl dr
      exact .done _ _ (by simp [OriginNode.fromReply,sameLenR])

/-- The pinned key generator selects the same source expression at every
    address on any two oracle tapes, even though roots and raw inputs differ. -/
theorem keygenAtHeight_shape_secrets (height : Nat) (phase : Phase)
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout) :
    OriginQuery.ShapeEq
      (keygenAtHeightOriginQuery height phase sk₁ prf₁ seed layout)
      (keygenAtHeightOriginQuery height phase sk₂ prf₂ seed layout) := by
  let frameL : StatefulSecretKey := ⟨sk₁,prf₁,layout,⟨seed,seed,seed⟩⟩
  let frameR : StatefulSecretKey := ⟨sk₂,prf₂,layout,⟨seed,seed,seed⟩⟩
  change OriginQuery.ShapeEq
    ((slTreeOriginQuery phase frameL [] ⟨4,0⟩ height 0).bindAt frameL []
      (fun sl tr =>
        let base : StatefulSecretKey := ⟨sk₁,prf₁,layout,⟨seed,sl.value,seed⟩⟩
        (sfTreeOriginQuery phase base tr Fxmss.root layout.depth).bindAt frameL tr
          (fun sf _ => .done {base with publicKey := ⟨seed,sl.value,sf.value⟩})))
    ((slTreeOriginQuery phase frameR [] ⟨4,0⟩ height 0).bindAt frameR []
      (fun sl tr =>
        let base : StatefulSecretKey := ⟨sk₂,prf₂,layout,⟨seed,sl.value,seed⟩⟩
        (sfTreeOriginQuery phase base tr Fxmss.root layout.depth).bindAt frameR tr
          (fun sf _ => .done {base with publicKey := ⟨seed,sl.value,sf.value⟩})))
  apply OriginQuery.ShapeRel.shapeEq (R := fun _ _ : StatefulSecretKey => True)
  apply OriginQuery.ShapeRel.bindAt_len
    (slTreeOrigin_rel phase frameL frameR [] [] ⟨4,0⟩ height 0 rfl)
    frameL frameR [] [] rfl
  intro slL slR trL trR _ sameLen
  let baseL : StatefulSecretKey := ⟨sk₁,prf₁,layout,⟨seed,slL.value,seed⟩⟩
  let baseR : StatefulSecretKey := ⟨sk₂,prf₂,layout,⟨seed,slR.value,seed⟩⟩
  apply OriginQuery.ShapeRel.bindAt_len
    (sfTreeOrigin_rel phase baseL baseR trL trR Fxmss.root layout.depth rfl sameLen)
    frameL frameR trL trR sameLen
  intro sfL sfR _ _ _ _
  exact .done _ _ trivial

theorem keygenAtHeight_shape (height : Nat) (phase : Phase)
    (sk prf seed : Node) (layout : Layout) :
    OriginQuery.ShapeEq
      (keygenAtHeightOriginQuery height phase sk prf seed layout)
      (keygenAtHeightOriginQuery height phase sk prf seed layout) := by
  let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
  change OriginQuery.ShapeEq
    ((slTreeOriginQuery phase frame [] ⟨4,0⟩ height 0).bindAt frame []
      (fun sl tr =>
        let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.value,seed⟩⟩
        (sfTreeOriginQuery phase base tr Fxmss.root layout.depth).bindAt frame tr
          (fun sf _ => .done {base with publicKey := ⟨seed,sl.value,sf.value⟩})))
    ((slTreeOriginQuery phase frame [] ⟨4,0⟩ height 0).bindAt frame []
      (fun sl tr =>
        let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.value,seed⟩⟩
        (sfTreeOriginQuery phase base tr Fxmss.root layout.depth).bindAt frame tr
          (fun sf _ => .done {base with publicKey := ⟨seed,sl.value,sf.value⟩})))
  apply OriginQuery.ShapeRel.shapeEq (R := fun _ _ : StatefulSecretKey => True)
  apply OriginQuery.ShapeRel.bindAt_len
    (slTreeOrigin_rel phase frame frame [] [] ⟨4,0⟩ height 0 rfl)
    frame frame [] [] rfl
  intro slL slR trL trR _ sameLen
  let baseL : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,slL.value,seed⟩⟩
  let baseR : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,slR.value,seed⟩⟩
  apply OriginQuery.ShapeRel.bindAt_len
    (sfTreeOrigin_rel phase baseL baseR trL trR Fxmss.root layout.depth rfl sameLen)
    frame frame trL trR sameLen
  intro sfL sfR _ _ _ _
  exact .done _ _ trivial

theorem pinned_keygen_selected_exprs (phase : Phase)
    (sk prf seed : Node) (layout : Layout)
    (hashL hashR : Bytes → Digest) :
    let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
    let program := keygenAtHeightOriginQuery Params.xmssHeight
      phase sk prf seed layout
    ((program.selectedAudit frame [] hashL).2.map Prod.fst) =
      ((program.selectedAudit frame [] hashR).2.map Prod.fst) := by
  exact (keygenAtHeight_shape Params.xmssHeight phase sk prf seed layout).selected_exprs
    _ _ [] [] hashL hashR

/-- Selected keygen source expressions also align when both private seeds
    change. The expression values (raw keys) need a separate swap proof. -/
theorem pinned_keygen_selected_exprs_secrets (phase : Phase)
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    (hashL hashR : Bytes → Digest) :
    let frameL : StatefulSecretKey := ⟨sk₁,prf₁,layout,⟨seed,seed,seed⟩⟩
    let frameR : StatefulSecretKey := ⟨sk₂,prf₂,layout,⟨seed,seed,seed⟩⟩
    let left := keygenAtHeightOriginQuery Params.xmssHeight
      phase sk₁ prf₁ seed layout
    let right := keygenAtHeightOriginQuery Params.xmssHeight
      phase sk₂ prf₂ seed layout
    ((left.selectedAudit frameL [] hashL).2.map Prod.fst) =
      ((right.selectedAudit frameR [] hashR).2.map Prod.fst) := by
  exact (keygenAtHeight_shape_secrets Params.xmssHeight phase
    sk₁ sk₂ prf₁ prf₂ seed layout).selected_exprs _ _ [] [] hashL hashR

/-- Every sampled keygen trace has the constructor's source expressions, and
    the expression sequence is independent of the sampled oracle tape. -/
theorem pinned_keygen_sample_selected (phase : Phase)
    (sk prf seed : Node) (layout : Layout)
    {initial : Table} {key : StatefulSecretKey} {trace : Trace}
    {last : Table}
    (run : (Oracle.generateKey (query phase) sk prf seed layout).sample initial =
      some (key,trace,last)) :
    let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
    let program := keygenAtHeightOriginQuery Params.xmssHeight
      phase sk prf seed layout
    SelectedRows frame [] (program.selectedAudit frame [] (ROM.world last).digest).2 ∧
      (program.selectedAudit frame [] (ROM.world last).digest).2.map Prod.snd = trace := by
  let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
  let program := keygenAtHeightOriginQuery Params.xmssHeight
    phase sk prf seed layout
  obtain ⟨selected,erased⟩ :=
    pinned_keygen_selected phase sk prf seed layout (ROM.world last).digest
  refine ⟨selected,?_⟩
  have audited := ROM.sampled_audit run
  exact (congrArg Prod.snd erased).trans (congrArg Prod.snd audited)

/-- The selected source-expression lists in two actual sampled keygens
    align across different private seeds and either layout. -/
theorem sampled_keygen_selected_exprs_secrets
    (phase : Phase) (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    {initialL initialR : Table} {k₁ k₂ : StatefulSecretKey}
    {tr₁ tr₂ : Trace} {t₁ t₂ : Table}
    (run₁ : (Oracle.generateKey (query phase) sk₁ prf₁ seed layout).sample
      initialL = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query phase) sk₂ prf₂ seed layout).sample
      initialR = some (k₂,tr₂,t₂)) :
    let frameL : StatefulSecretKey := ⟨sk₁,prf₁,layout,⟨seed,seed,seed⟩⟩
    let frameR : StatefulSecretKey := ⟨sk₂,prf₂,layout,⟨seed,seed,seed⟩⟩
    let left := keygenAtHeightOriginQuery Params.xmssHeight
      phase sk₁ prf₁ seed layout
    let right := keygenAtHeightOriginQuery Params.xmssHeight
      phase sk₂ prf₂ seed layout
    let rowsL := (left.selectedAudit frameL [] (ROM.world t₁).digest).2
    let rowsR := (right.selectedAudit frameR [] (ROM.world t₂).digest).2
    SelectedRows frameL [] rowsL ∧ rowsL.map Prod.snd = tr₁ ∧
    SelectedRows frameR [] rowsR ∧ rowsR.map Prod.snd = tr₂ ∧
      rowsL.map Prod.fst = rowsR.map Prod.fst := by
  obtain ⟨sourceL,traceL⟩ :=
    pinned_keygen_sample_selected phase sk₁ prf₁ seed layout run₁
  obtain ⟨sourceR,traceR⟩ :=
    pinned_keygen_sample_selected phase sk₂ prf₂ seed layout run₂
  exact ⟨sourceL,traceL,sourceR,traceR,
    pinned_keygen_selected_exprs_secrets phase
      sk₁ sk₂ prf₁ prf₂ seed layout _ _⟩

/-- In two actual keygen runs, every changed raw input is causally downstream
    of the one changed hash reply. The hypotheses state the tape patch using
    the sampled traces, rather than an abstract oracle transcript. -/
theorem pinned_keygen_sample_divergence_source
    (sk prf seed : Node) (layout : Layout)
    {initialL initialR : Table}
    {keyL keyR : StatefulSecretKey} {traceL traceR : Trace}
    {lastL lastR : Table}
    (runL : (Oracle.generateKey (query .keygen) sk prf seed layout).sample initialL =
      some (keyL,traceL,lastL))
    (runR : (Oracle.generateKey (query .keygen) sk prf seed layout).sample initialR =
      some (keyR,traceR,lastR))
    (patch : Nat)
    (outputs : ∀ i, i ≠ patch →
      (traceL[i]?).map Entry.output = (traceR[i]?).map Entry.output) :
    let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
    let program := keygenAtHeightOriginQuery Params.xmssHeight
      Phase.keygen sk prf seed layout
    let rowsL := (program.selectedAudit frame [] (ROM.world lastL).digest).2
    let rowsR := (program.selectedAudit frame [] (ROM.world lastR).digest).2
    ∀ (j : Nat) (expr : OriginExpr) (leftRow rightRow : Entry),
      rowsL[j]? = some (expr,leftRow) →
      rowsR[j]? = some (expr,rightRow) →
      leftRow.input ≠ rightRow.input →
      patch ∈ expr.replySources := by
  let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
  let program := keygenAtHeightOriginQuery Params.xmssHeight
    Phase.keygen sk prf seed layout
  let rowsL := (program.selectedAudit frame [] (ROM.world lastL).digest).2
  let rowsR := (program.selectedAudit frame [] (ROM.world lastR).digest).2
  obtain ⟨selectedL,mapL⟩ :=
    pinned_keygen_sample_selected .keygen sk prf seed layout runL
  obtain ⟨selectedR,mapR⟩ :=
    pinned_keygen_sample_selected .keygen sk prf seed layout runR
  have sameExprs : rowsL.map Prod.fst = rowsR.map Prod.fst :=
    pinned_keygen_selected_exprs .keygen sk prf seed layout
      (ROM.world lastL).digest (ROM.world lastR).digest
  dsimp only
  apply selected_rows_divergence_names_patch
    (same := (⟨rfl,rfl,rfl⟩ : SameMaterial frame frame)) patch selectedL selectedR
    sameExprs rfl
  intro i away
  simpa only [List.nil_append,mapL,mapR] using outputs i away

end Shrincs.Security.ROM.FirstHidden
