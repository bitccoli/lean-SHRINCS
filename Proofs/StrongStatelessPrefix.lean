import Proofs.StrongForsRecovery

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096

theorem active_selection (k : StatefulSecretKey) (past : Trace)
    (H : Bytes → Digest) (r : Phase) (randomizer : Node)
    (source : PriorProduces past randomizer) (framed : Bytes) :
    ActiveQuerySourced k past H
      (Oracle.selection (query r) k.publicKey randomizer framed) := by
  obtain ⟨i,hi,same⟩ := source
  have sameBytes : past[i].output.val.take 16 = randomizer.val := by
    simpa [truncate16] using congrArg Subtype.val same
  let preBytes : Bytes := randomizer.val ++ k.publicKey.seed.val
  let firstInput := preBytes ++ k.publicKey.slRoot.val ++ framed
  let first : Entry := ⟨r,firstInput,H firstInput⟩
  let secondInput := preBytes ++ (H firstInput).val ++ [0,0,0,0]
  let second : Entry := ⟨r,secondInput,H secondInput⟩
  let randomExpr : OriginExpr := .take 16 (.reply i)
  let firstExpr : OriginExpr :=
    .append (.append randomExpr .publicSeed)
      (.literal (k.publicKey.slRoot.val ++ framed))
  let secondExpr : OriginExpr :=
    .append (.append (.append randomExpr .publicSeed) (.reply past.length))
      (.literal [0,0,0,0])
  change ActiveTraceSourced k past [first,second]
  refine ⟨Or.inr ⟨firstExpr,?_,?_,?_⟩,?_⟩
  · simp [firstExpr,randomExpr,OriginExpr.WellFormed,hi]
  · simp only [firstExpr,randomExpr,OriginExpr.eval]
    rw [List.getElem?_eq_getElem hi]
    simp only [Option.map_some,Option.getD_some]
    rw [sameBytes]
    simp [first,firstInput,preBytes,List.append_assoc]
  · apply OriginExpr.active_append_left
    apply OriginExpr.active_append_left
    exact OriginExpr.active_take16_reply k past i hi
  · refine ⟨Or.inr ⟨secondExpr,?_,?_,?_⟩,trivial⟩
    · simp [secondExpr,randomExpr,OriginExpr.WellFormed]
      omega
    · have hAt : (past ++ [first])[past.length]? = some first := by simp
      have hi' : i < (past ++ [first]).length := by simp; omega
      simp only [secondExpr,randomExpr,OriginExpr.eval]
      rw [List.getElem?_eq_getElem hi',hAt]
      simp only [Option.map_some,Option.getD_some]
      have old : (past ++ [first])[i] = past[i] := by
        simpa using (List.getElem_append_left hi)
      rw [old,sameBytes]
    · apply OriginExpr.active_append_left
      apply OriginExpr.active_append_left
      apply OriginExpr.active_append_left
      exact OriginExpr.active_take16_reply k (past ++ [first]) i (by simp; omega)

theorem active_stateless_sign_prefix (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (framed : Bytes) (rand : Option Node) :
    ActiveQuerySourced k past H
      (Oracle.hmac (query r) (k.skPrf.val ++ List.replicate 48 0)
        ((rand.getD k.publicKey.seed).val ++ framed) >>= fun randomizer =>
        Oracle.selection (query r) k.publicKey randomizer framed) := by
  let hmacQ := Oracle.hmac (query r)
    (k.skPrf.val ++ List.replicate 48 0)
    ((rand.getD k.publicKey.seed).val ++ framed)
  have first := active_hmac_pad k past H r 0
    ((rand.getD k.publicKey.seed).val ++ framed)
  exact active_bind k past H hmacQ _ first.1
    (active_selection k (past ++ (hmacQ.audit H).2) H r
      (hmacQ.read H) first.2 framed)

theorem active_selection_then_recovery (k : StatefulSecretKey)
    (past : Trace) (H : Bytes → Digest) (r : Phase)
    (selectionQ : Query Stateless.Selection)
    (source : ActiveQuerySourced k past H selectionQ)
    (nonempty : (selectionQ.read H).indices ≠ []) :
    ActiveQuerySourced k past H
      (selectionQ >>= fun sel =>
        sel.indices.mapM (Oracle.forsOpen (query r)
          k.publicKey.seed k.skSeed sel.bottom) >>= fun openings =>
          Oracle.recoverForest (query r) k.publicKey.seed sel openings.flatten) := by
  have back := active_recover_from_batch k
    (past ++ (selectionQ.audit H).2) H r (selectionQ.read H) nonempty
  exact active_bind k past H selectionQ _ source back

end Shrincs.Security.ROM.FirstHidden
