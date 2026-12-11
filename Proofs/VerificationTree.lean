import Model.VerificationTree
import Proofs.CostPrimitives
import Statements.Binding

namespace Shrincs.Security

variable [HashSemantics]
open Stateless
attribute [local irreducible] evalHash

private theorem chain_value (seed k m vs) :
    ((chainTree k m vs).eval seed).value =
      let w := (m.eval seed).value
      Binding.Hash16 (paddedSeed seed ++ k.address.val ++
        (WotsC.endpoints (k.step seed) 0 (k.digits w) vs).flatMap Subtype.val) := by
  simp only [chainTree, packed_value, List.map_cons, List.map_map, Function.comp_def, Tree.eval, Op.call,
    List.headD_cons, List.tail_cons, Call.output, Call.block, Block.hash,Block.bytes]
  simp

private theorem path_value (seed addr h i base xs) :
    ((addPath addr h i base xs).eval seed).value =
    Merkle.climb (fun h i l r => Binding.Hash16 (paddedSeed seed ++ (addr h i).val.val ++ (l.val ++ r.val)))
      h i (base.eval seed).value xs := by
  induction xs generalizing h i base with
  | nil => rfl
  | cons x xs ih =>
    simp only [addPath, ih, Merkle.climb, packed_value]
    by_cases side : i%2=0
    · simp [side,Op.call,Call.output,Call.block,Block.hash,Block.bytes,Tree.eval]
    · have odd : i%2 = 1 := by omega
      simp [odd,Op.call,Call.output,Call.block,Block.hash,Block.bytes,Tree.eval]

private theorem sf_value (seed p base xs) :
    ((sfPath p base xs).eval seed).value = rootFromPath evalHash seed p (base.eval seed).value xs := by
  induction xs generalizing p base with
  | nil => rfl
  | cons x xs ih =>
    simp only [sfPath, ih, rootFromPath, bind, packed_value]
    by_cases side : (p.index &&& 1 == 0) = true <;> simp only [side, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, Op.call, Call.output,Call.block,Block.hash,Block.bytes,List.map_cons,List.map_nil,
      Tree.eval,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] <;> rfl

private theorem forest_value (seed s is vs) :
    (forestTrees s is vs).map (fun t => (t.eval seed).value) = forsRoots seed s is vs := by
  induction is generalizing vs with
  | nil => rfl
  | cons i is ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [forestTrees, forsRoots, List.map_cons, ih, path_value,packed_value, Op.call, Call.output, Call.block, Block.hash,Block.bytes, List.map_nil, Tree.eval, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,List.append_nil]
      rfl

private theorem layers_value (seed t vs ss) :
    ((hypertree t vs ss).eval seed).value = recoverLayers seed (t.eval seed).value vs ss := by
  induction ss generalizing t vs with
  | nil => rfl
  | cons s ss ih =>
    have step : WotsKey.step seed (.sl s.position s.keypair.toUInt32) = chainStep seed s := by
      funext c j v
      simp only [WotsKey.step,chainStep,Nat.toUInt32,UInt32.ofNat_toNat]
    simp only [hypertree, ih, recoverLayers, path_value, chain_value,step]
    rfl

theorem sl_value (pk : StatefulPublicKey) (s : Stateless.Signature) (f : Bytes) :
    (((slTree (select pk s.r f) s.fors.val s.ht.val).eval pk.seed).value.val == pk.slRoot.val) =
    Stateless.verify pk f s := by
  simp only [slTree, layers_value, packed_value, forest_value, Stateless.verify]
  rfl

theorem checked_of_verify (pk : StatefulPublicKey) (x : Triple)
    (ok : Shrincs.verify x.message x.signature x.context pk.bytes = true) : (checked pk x).isSome := by
  have verified := ok
  unfold Shrincs.verify at ok
  split at ok
  · rename_i body eq
    simp only [parse_publicKey,Id.run,pure] at ok
    cases fr : boundMessage x.context pk.sfRoot x.message with
    | error e => simp [fr] at ok
    | ok f =>
      simp only [fr] at ok
      cases ps : parseStatelessBody body with
      | none => simp [ps] at ok
      | some s =>
        simp only [ps] at ok
        have dec : decodeSignature x.signature = some (.stateless s) := by rw [eq]; simp [decodeSignature,ps]
        simp only [checked,opening,dec,fr,Except.toOption,bind,Option.bind,pure]
        simp only [Option.filter,Header.root,sl_value,ok,↓reduceIte]; rfl
  · rename_i neg
    have dec : decodeSignature x.signature = Signature.stateful <$> parseStateful x.signature := by
      unfold decodeSignature; split <;> simp_all
    have tag : x.signature.head? ≠ some 255 := by
      cases e : x.signature with
      | nil => simp
      | cons h tail => intro he; cases he; exact neg tail e
    obtain ⟨key,s,f,leaf,hpk,ps,fr,recov,root⟩ := Binding.stateful_opening tag verified
    rw [parse_publicKey] at hpk
    cases hpk
    obtain ⟨ds,dd,len,tips⟩ := Binding.recovered_tips recov
    unfold WotsC.digitsAt at dd
    have hs : decodeSignature x.signature = some (.stateful s) := by rw [dec,ps]; rfl
    simp only [checked,opening,hs,fr,Except.toOption,dd,len,beq_self_eq_true,guard,
      ↓reduceIte,bind,Option.bind,pure]
    have v := congrArg Subtype.val root
    unfold Binding.tipsInput at tips
    simp only [Option.filter,Header.root,sf_value,chain_value,Tree.eval,WotsKey.digits,dd,Option.getD,
      WotsKey.step,WotsKey.address,tips,root,beq_self_eq_true,↓reduceIte]
    rfl

end Shrincs.Security
