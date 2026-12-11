import Lean.Meta.Tactic.Simp.RegisterCommand
import Scheme.Oracle
import Proofs.Hybrid

register_simp_attr shrincs_audit

namespace Shrincs.Oracle
open Stateless
attribute [local irreducible] sha256

@[simp] private theorem tree_id (leaf parent h i) :
    tree (m := Id) leaf parent h i = Merkle.value leaf parent h i := by
  induction h generalizing i <;> simp [tree,Merkle.value,bind, *]
@[simp] private theorem path_id (leaf parent h i n) :
    path (m := Id) leaf parent h i n = Merkle.path leaf parent h i n := by
  induction n generalizing h i <;> simp [path,Merkle.path,bind,pure, *]
@[simp] private theorem climb_id (parent h i v vs) :
    climb (m := Id) parent h i v vs = Merkle.climb parent h i v vs := by
  induction vs generalizing h i v <;> simp [climb,Merkle.climb,bind,pure, *] <;> split <;> simp_all

private theorem mapM_id (f : α → Id β) (xs : List α) : xs.mapM f = xs.map (fun x => Id.run (f x)) := by
  induction xs <;> simp [List.mapM_cons,bind,pure,Id.run, *]

private theorem sf_leaf_id (k : StatefulSecretKey) :
    sfLeaf sha256 k = WotsC.publicLeaf k := by
  funext loc
  simp only [sfLeaf,mapM_id,bind,Functor.map]
  rfl

private theorem fx_id (k : StatefulSecretKey) (p n) :
    fxValue sha256 k p n = Fxmss.value k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed p n := by
  induction n generalizing p with
  | zero => exact congrFun (sf_leaf_id k) p
  | succ n ih =>
    simp only [fxValue,Fxmss.value]
    split <;> simp [bind,ih,sf_leaf_id]

private theorem fx_open_id (k : StatefulSecretKey) (loc p n) :
    fxOpening sha256 k loc p n = Fxmss.opening k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed loc p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [fxOpening,Fxmss.opening,bind,pure,ih,fx_id]
    split
    · rfl
    · cases Fxmss.opening k.layout.shape (WotsC.publicLeaf k) k.publicKey.seed loc
        (Fxmss.child p (loc.index.testBit (loc.depth-(p.depth+1))).toNat) n <;> rfl

private theorem sf_chains_id (k p c ds) :
    chains (sfSecret sha256 k p) (sfStep sha256 k.publicKey.seed p) c ds = WotsC.chains k p c ds := by
  induction ds generalizing c <;> simp [chains,WotsC.chains,bind,pure, *] <;> rfl

private theorem grind_id (test : UInt16 → Id (Option (List Nat))) (start fuel) :
    grind test start fuel = WotsC.grind test start fuel := by
  induction fuel generalizing start with
  | zero => rfl
  | succ n ih => simp only [grind,WotsC.grind,bind,ih]; cases test start.toUInt16 <;> rfl

private theorem sf_sign_id (k loc f) : sfSign sha256 k loc f = signAt k loc f := by
  have hr : hmac sha256 (k.skPrf.val ++ List.replicate 48 255)
      (k.publicKey.seed.val ++ loc.position.bytes ++ f) = k.randomizer loc.position f := by
    simp [hmac,StatefulSecretKey.randomizer,bind,Functor.map,List.append_assoc]
  simp only [sfSign,hr,grind_id,fx_open_id,sf_chains_id,signAt,bind,pure]
  rfl

private theorem sl_leaf_id (seed sk p) :
    slLeaf sha256 seed sk p = xmssLeaf seed sk p := by
  funext i; simp only [slLeaf,mapM_id,bind]; rfl

private theorem sl_xmss_id (seed s msg sig) :
    xmss sha256 seed s msg sig = xmssRecover seed s msg sig := by
  simp only [xmss,bind,climb_id]; rfl

private theorem sl_open_id (seed sk s) : forsOpen sha256 seed sk s = Stateless.forsOpen seed sk s := by
  funext i; simp only [forsOpen,bind,pure,path_id]; rfl

private theorem forest_id (seed s is vs) :
    forest sha256 seed s is vs = forsRoots seed s is vs := by
  induction is generalizing vs with
  | nil => rfl
  | cons i is ih => cases vs <;> simp only [forest,forsRoots,bind,pure,climb_id,ih] <;> rfl

private theorem layers_id (seed msg sig ss) :
    layers sha256 seed msg sig ss = recoverLayers seed msg sig ss := by
  induction ss generalizing sig msg <;> simp [layers,recoverLayers,sl_xmss_id,bind,pure, *]

private theorem sl_chains_id (seed sk s c ds) :
    chains (slSecret sha256 seed sk s) (slStep sha256 seed s) c ds = twValues seed sk s c ds := by
  induction ds generalizing c <;> simp [chains,twValues,bind,pure, *] <;> rfl

private theorem signLayers_id (seed sk msg ss) :
    signLayers sha256 seed sk msg ss = Stateless.signLayers seed sk msg ss := by
  induction ss generalizing msg with
  | nil => rfl
  | cons s ss ih =>
    simp only [signLayers,Stateless.signLayers,sl_chains_id,bind,pure,sl_xmss_id,sl_leaf_id,path_id,ih]; rfl

private theorem sl_sign_id (k f rand) : slSign sha256 k f rand = (Stateless.sign k f rand).bytes := by
  have hr : hmac sha256 (k.skPrf.val ++ List.replicate 48 0) ((rand.getD k.publicKey.seed).val ++ f) =
      randomizer k.skPrf (rand.getD k.publicKey.seed) f := by
    simp [hmac,randomizer,bind,Functor.map,List.append_assoc]
  simp only [slSign,hr,mapM_id,sl_open_id,signLayers_id,bind,pure,recoverForest,forest_id,Stateless.sign,
    Stateless.Signature.bytes,List.flatMap]
  rfl

theorem generateKey_sha256 (sk prf seed layout) :
    generateKey sha256 sk prf seed layout = Shrincs.generateKey sk prf seed layout := by
  simp only [generateKey,bind,pure,tree_id,sl_leaf_id,fx_id]; rfl

theorem sign_sha256 (msg ctx k q rand) :
    sign sha256 msg ctx k q rand = Shrincs.sign msg ctx k.bytes q rand := by
  by_cases ctxBad : ctx.length > 255
  · simp [sign,Shrincs.sign,ctxBad,bind,Except.bind,throw,pure] <;> rfl
  simp only [sign,Shrincs.sign,ctxBad,↓reduceIte,parse_secretKey,bind,pure,Except.bind]
  cases q with
  | none =>
    cases fr : boundMessage ctx k.publicKey.sfRoot msg <;> simp [sl_sign_id] <;> rfl
  | some q =>
    cases chosen : k.layout.select q.toNat with
    | none =>
      cases fr : boundMessage ctx k.publicKey.sfRoot msg <;> simp [chosen,Option.filter,sl_sign_id] <;> rfl
    | some loc =>
      cases fr : boundMessage ctx k.publicKey.slRoot msg <;>
        simp [chosen,Option.filter,fr,sf_sign_id,signStateful,bind,Except.bind] <;> rfl

theorem verify_sha256 (msg sig ctx key) :
    verify sha256 msg sig ctx key = Shrincs.verify msg sig ctx key := by
  cases sig with
  | nil => rfl
  | cons tag body =>
    by_cases h : tag = 255
    · subst tag
      cases hp : StatefulPublicKey.parse key with
      | none => simp [verify,Shrincs.verify,hp,pure,Id.run]
      | some pk =>
        cases fr : boundMessage ctx pk.sfRoot msg <;> cases hs : parseStatelessBody body <;>
          simp only [verify,Shrincs.verify,hp,fr,hs,Id.run,bind,pure,layers_id,recoverForest,forest_id] <;> rfl
    · unfold verify Shrincs.verify
      split <;> simp_all [verifyStateful,Id.run]

end Shrincs.Oracle
