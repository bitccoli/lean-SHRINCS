import Proofs.SeedReleaseSeparation
import Proofs.VerifyInspectInputs

namespace Shrincs.Security.ROM.FirstHidden
open Shared Stateless

set_option maxHeartbeats 1000000

theorem Query.SwapRel.messageHash_role
    (role : Phase) (skR prfR r seed root : Node)
    (p : Position) (framed : Bytes)
    (nonzero : seed.val ≠ List.replicate 16 0)
    (ne54 : p.height ≠ 54) (ne201 : p.height ≠ 201)
    (ne92 : p.height ≠ 92) (ne163 : p.height ≠ 163) :
    SwapRel (swapSecret skR prfR) Eq
      (Shrincs.messageHash (query role) r seed root p framed)
      (Shrincs.messageHash (query role) r seed root p framed) := by
  let inner := r.val ++ seed.val ++ root.val ++ p.bytes ++ framed
  let outer := fun (d : Digest) => r.val ++ seed.val ++ d.val ++ p.bytes
  change SwapRel (swapSecret skR prfR) Eq
    (Query.ask role inner (fun d => query role (outer d)))
    (Query.ask role inner (fun d => query role (outer d)))
  apply Query.SwapRel.ask
  · exact (swapSecret_of_not_seed_bearing skR prfR inner
      (message_inner_not_seed_bearing r seed root p framed
        nonzero ne54 ne201 ne92 ne163)).symm
  · intro d
    apply Query.SwapRel.ask
    · exact (swapSecret_of_not_seed_bearing skR prfR (outer d)
        (message_outer_not_seed_bearing r seed d p)).symm
    · intro _
      exact .done _ _ rfl

theorem Query.SwapRel.grindHash_role
    (role : Phase) (skR prfR seed : Node)
    (p : Position) (digest : Digest) (counter : UInt16) :
    SwapRel (swapSecret skR prfR) Eq
      (Shrincs.grindHash (query role) seed p digest counter)
      (Shrincs.grindHash (query role) seed p digest counter) := by
  let a := grindInput seed p digest counter
  change SwapRel (swapSecret skR prfR) Eq
    (truncate16 <$> query role a)
    (truncate16 <$> query role a)
  exact Query.SwapRel.hash_trunc _ role a a
    (swapSecret_of_not_seed_bearing skR prfR a
      (grind_not_seed_bearing seed p digest counter)).symm

theorem Query.SwapRel.sfRootFromPath_role
    (role : Phase) (skR prfR seed : Node)
    (p : Position) (node : Node) (path : List Node) :
    SwapRel (swapSecret skR prfR) Eq
      (Shrincs.rootFromPath (query role) seed p node path)
      (Shrincs.rootFromPath (query role) seed p node path) := by
  induction path generalizing p node with
  | nil => exact .done _ _ rfl
  | cons sibling rest ih =>
      let parent : Position := ⟨p.height+1,p.index >>> 1⟩
      by_cases even : p.index &&& 1 == 0
      · have rel : SwapRel (swapSecret skR prfR) Eq
            (parentHash (query role) seed parent node sibling >>= fun next =>
              rootFromPath (query role) seed parent next rest)
            (parentHash (query role) seed parent node sibling >>= fun next =>
              rootFromPath (query role) seed parent next rest) := by
          apply (Query.SwapRel.sfParent role skR prfR
            seed parent node sibling).bind
          intro nextL nextR same
          subst nextR
          exact ih parent nextL
        simpa [rootFromPath, even] using rel
      · have rel : SwapRel (swapSecret skR prfR) Eq
            (parentHash (query role) seed parent sibling node >>= fun next =>
              rootFromPath (query role) seed parent next rest)
            (parentHash (query role) seed parent sibling node >>= fun next =>
              rootFromPath (query role) seed parent next rest) := by
          apply (Query.SwapRel.sfParent role skR prfR
            seed parent sibling node).bind
          intro nextL nextR same
          subst nextR
          exact ih parent nextL
        simpa [rootFromPath, even] using rel

theorem Query.SwapRel.selection_role
    (role : Phase) (skR prfR : Node) (pk : StatefulPublicKey)
    (r : Node) (framed : Bytes)
    (framing : framed[0]? = some 0)
    (nonzero : pk.seed.val ≠ List.replicate 16 0) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.selection (query role) pk r framed)
      (Oracle.selection (query role) pk r framed) := by
  let inner := r.val ++ pk.seed.val ++ pk.slRoot.val ++ framed
  let outer := fun (d : Digest) =>
    r.val ++ pk.seed.val ++ d.val ++ [0,0,0,0]
  change SwapRel (swapSecret skR prfR) Eq
    (Query.ask role inner (fun d => selectDigest <$> query role (outer d)))
    (Query.ask role inner (fun d => selectDigest <$> query role (outer d)))
  apply Query.SwapRel.ask
  · exact (swapSecret_of_not_seed_bearing skR prfR inner
      (selection_inner_not_seed_bearing r pk.seed pk.slRoot framed
        framing nonzero)).symm
  · intro d
    apply Query.SwapRel.ask
    · exact (swapSecret_of_not_seed_bearing skR prfR (outer d)
        (selection_outer_not_seed_bearing r pk.seed d)).symm
    · intro _
      exact .done _ _ rfl

theorem Query.SwapRel.layers
    (role : Phase) (seed skR prfR msg : Node)
    (sig : List Node) (sites : List Stateless.Site) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.layers (query role) seed msg sig sites)
      (Oracle.layers (query role) seed msg sig sites) := by
  induction sites generalizing msg sig with
  | nil => exact .done _ _ rfl
  | cons site rest ih =>
      change SwapRel (swapSecret skR prfR) Eq
        (Oracle.xmss (query role) seed site msg (sig.take 44) >>= fun root =>
          Oracle.layers (query role) seed root (sig.drop 44) rest)
        (Oracle.xmss (query role) seed site msg (sig.take 44) >>= fun root =>
          Oracle.layers (query role) seed root (sig.drop 44) rest)
      apply (Query.SwapRel.xmss role seed skR prfR site msg
        (sig.take 44)).bind
      intro rootL rootR same
      subst rootR
      exact ih rootL (sig.drop 44)

theorem Query.SwapRel.wotsRecover_role
    (role : Phase) (skR prfR seed : Node)
    (p : Position) (digest : Digest) (counter : UInt16)
    (values : List Node) :
    SwapRel (swapSecret skR prfR) Eq
      (WotsC.recover (query role) seed p digest counter values)
      (WotsC.recover (query role) seed p digest counter values) := by
  unfold WotsC.recover
  apply (Query.SwapRel.grindHash_role role skR prfR seed p digest counter).bind
  intro wordL wordR same
  subst wordR
  cases digits : wotsDigits wordL with
  | none => exact .done _ _ rfl
  | some ds =>
      by_cases len : values.length != ds.length
      · simp only [len, ite_true]
        exact .done _ _ rfl
      · simp only [len]
        apply (Query.SwapRel.endpoints _ _ (fun c j v =>
          Query.SwapRel.sfStep role skR prfR seed p c j v)
          0 ds values).bind
        intro tipsL tipsR same
        subst tipsR
        cases payload : sized Params.chainBytes (tipsL.flatMap Subtype.val) with
        | error e => exact .done _ _ rfl
        | ok v =>
            apply (Query.SwapRel.hash_trunc _ role _ _
              (swapSecret_of_not_seed_bearing skR prfR _
                (sfLeaf_not_seed_bearing seed p v)).symm).map

theorem Query.SwapRel.verifyStatefulWith_role
    (role : Phase) (skR prfR : Node)
    (message sig ctx pk : Bytes)
    (depth8 : ∀ s, parseStateful sig = some s →
      s.position.height ≠ 54 ∧ s.position.height ≠ 201 ∧
      s.position.height ≠ 92 ∧ s.position.height ≠ 163)
    (nonzero : ∀ key, StatefulPublicKey.parse pk = some key →
      key.seed.val ≠ List.replicate 16 0) :
    SwapRel (swapSecret skR prfR) Eq
      (verifyStatefulWith (query role) message sig ctx pk)
      (verifyStatefulWith (query role) message sig ctx pk) := by
  by_cases longCtx : ctx.length > 255
  · simp [verifyStatefulWith,longCtx]
    exact .done _ _ rfl
  simp only [verifyStatefulWith,longCtx,ite_false]
  cases keyParse : StatefulPublicKey.parse pk with
  | none => simp; exact .done _ _ rfl
  | some key =>
      simp only
      cases sigParse : parseStateful sig with
      | none => simp; exact .done _ _ rfl
      | some s =>
          simp only
          cases frame : boundMessage ctx key.slRoot message with
          | error e => simp; exact .done _ _ rfl
          | ok framed =>
              simp only
              obtain ⟨h54,h201,h92,h163⟩ := depth8 s sigParse
              apply (Query.SwapRel.messageHash_role role skR prfR
                s.randomizer key.seed key.sfRoot s.position framed
                (nonzero key keyParse) h54 h201 h92 h163).bind
              intro digestL digestR same
              subst digestR
              apply (Query.SwapRel.wotsRecover_role role skR prfR
                key.seed s.position digestL s.counter s.chains).bind
              intro leafL leafR same
              subst leafR
              cases leafL with
              | none => exact .done _ _ rfl
              | some leaf =>
                  exact (Query.SwapRel.sfRootFromPath_role role skR prfR
                    key.seed s.position leaf s.path).map
                    (fun root => root.val == key.sfRoot.val)

theorem Query.SwapRel.verifyStateless_role
    (role : Phase) (skR prfR : Node)
    (message ctx pk body : Bytes)
    (nonzero : ∀ key, StatefulPublicKey.parse pk = some key →
      key.seed.val ≠ List.replicate 16 0) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.verify (query role) message (255 :: body) ctx pk)
      (Oracle.verify (query role) message (255 :: body) ctx pk) := by
  simp only [Oracle.verify]
  cases keyParse : StatefulPublicKey.parse pk with
  | none => simp; exact .done _ _ rfl
  | some key =>
      simp only
      cases frame : boundMessage ctx key.sfRoot message with
      | error e => simp; exact .done _ _ rfl
      | ok framed =>
          simp only
          cases sigParse : parseStatelessBody body with
          | none => simp; exact .done _ _ rfl
          | some s =>
              simp only
              obtain ⟨framing,_⟩ := boundMessage_ok_shape ctx message
                key.sfRoot framed frame
              apply (Query.SwapRel.selection_role role skR prfR key
                s.r framed framing (nonzero key keyParse)).bind
              intro selL selR same
              subst selR
              apply (Query.SwapRel.recoverForest role key.seed skR prfR
                selL s.fors.val).bind
              intro rootL rootR same
              subst rootR
              exact (Query.SwapRel.layers role key.seed skR prfR
                rootL s.ht.val selL.sites).map
                (fun root => root.val == key.slRoot.val)

theorem Query.SwapRel.verify_role
    (role : Phase) (skR prfR : Node)
    (message sig ctx pk : Bytes)
    (depth8 : ∀ s, parseStateful sig = some s →
      s.position.height ≠ 54 ∧ s.position.height ≠ 201 ∧
      s.position.height ≠ 92 ∧ s.position.height ≠ 163)
    (nonzero : ∀ key, StatefulPublicKey.parse pk = some key →
      key.seed.val ≠ List.replicate 16 0) :
    SwapRel (swapSecret skR prfR) Eq
      (Oracle.verify (query role) message sig ctx pk)
      (Oracle.verify (query role) message sig ctx pk) := by
  cases sig with
  | nil =>
      exact Query.SwapRel.verifyStatefulWith_role role skR prfR
        message [] ctx pk depth8 nonzero
  | cons head body =>
      by_cases tag : head = 255
      · subst head
        exact Query.SwapRel.verifyStateless_role role skR prfR
          message ctx pk body nonzero
      · simpa [Oracle.verify, tag] using
          (Query.SwapRel.verifyStatefulWith_role role skR prfR
            message (head :: body) ctx pk depth8 nonzero)

end Shrincs.Security.ROM.FirstHidden
