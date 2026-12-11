import Proofs.AuditedGame
import Proofs.SampledOracle

namespace Shrincs.Security.Shared
open Oracle
variable [HashSemantics]
attribute [local irreducible] evalHash WotsC.endpoints WotsC.recover rootFromPath

/-- The state component counts only calls labelled with the requested role. -/
def Query.countedMode (all : Bool) (role : Phase) : Query α → StateM Nat α
  | .done v => pure v
  | .ask r bs next => fun n => (next (evalHash bs)).countedMode all role (if all || decide (r = role) then n + Cost.blocks bs.length else n)

abbrev Query.counted (role : Phase) (p : Query α) := p.countedMode false role

theorem audit_cost_mode (all : Bool) (p : Query α) (role : Phase) (n : Nat) :
    p.countedMode all role n = ((p.audit evalHash).1,n + (if all then chargeAll (p.audit evalHash).2 else charge role (p.audit evalHash).2)) := by
  induction p generalizing n with
  | done => cases all <;> simp [Query.countedMode,Query.audit,charge,chargeAll,pure,StateT.pure]
  | ask r bs next ih =>
    cases all <;> by_cases eq : r = role <;> simp [Query.countedMode,Query.audit,eq,charge,chargeAll,ih,Nat.add_assoc]

theorem audit_cost (p : Query α) (role : Phase) (n : Nat) :
    p.counted role n = ((p.audit evalHash).1,n + charge role (p.audit evalHash).2) :=
  audit_cost_mode false p role n

variable {all : Bool}

@[local shrincs_audit] private theorem counted_bind (p : Query α) (f : α → Query β) (r : Phase) :
    (p >>= f).countedMode all r = (p.countedMode all r >>= fun x => (f x).countedMode all r) := by
  funext n
  induction p generalizing n with
  | done => rfl
  | ask role bs next ih => exact ih _ _
@[local shrincs_audit] private theorem counted_map (p : Query α) (f : α → β) (r : Phase) :
    (f <$> p).countedMode all r = f <$> p.countedMode all r := counted_bind ..
@[local shrincs_audit] private theorem counted_pure (v : α) (r : Phase) :
    (pure v : Query α).countedMode all r = pure v := rfl
@[local shrincs_audit] private theorem counted_query (r bs) : (query r bs).countedMode all r = Cost.metered 0 bs := by
  funext n; simp [query,Query.countedMode,Cost.metered,pure,StateT.pure]

private theorem walk (f : Nat → Node → Query Node) (r j v n) :
    (WotsC.walk f j v n).countedMode all r = WotsC.walk (fun j x => (f j x).countedMode all r) j v n := by
  induction n generalizing j v with
  | zero => rfl
  | succ n ih => simp only [WotsC.walk,shrincs_audit,ih]
private theorem tips (f : Nat → Nat → Node → Query Node) (r c ds vs) :
    (WotsC.endpoints f c ds vs).countedMode all r = WotsC.endpoints (fun i j x => (f i j x).countedMode all r) c ds vs := by
  induction ds generalizing c vs with
  | nil => simp only [WotsC.endpoints,counted_pure]
  | cons d ds ih => cases vs <;> simp only [WotsC.endpoints,shrincs_audit,walk,ih]
private theorem climb (f : Nat → Nat → Node → Node → Query Node) (r h i v vs) :
    (Oracle.climb f h i v vs).countedMode all r = Cost.climb (fun h i x y => (f h i x y).countedMode all r) h i v vs := by
  induction vs generalizing h i v with
  | nil => rfl
  | cons x xs ih =>
    simp only [Oracle.climb,Cost.climb]
    split <;> simp only [shrincs_audit,ih]

private theorem chain (r seed p c j x) :
    (chainHash (query r) seed p c j x).countedMode all r = chainHash (Cost.seeded .cold) seed p c j x := by
  change (truncate16 <$> query r _).countedMode all r = _
  rw [counted_map,counted_query]; rfl
private theorem pkHash (r seed p vs) :
    (wotsPkHash (query r) seed p vs).countedMode all r = wotsPkHash (Cost.seeded .cold) seed p vs := by
  change (truncate16 <$> query r _).countedMode all r = _
  rw [counted_map,counted_query]; rfl
private theorem parent (r seed p x y) :
    (parentHash (query r) seed p x y).countedMode all r = parentHash (Cost.seeded .cold) seed p x y := by
  change (truncate16 <$> query r _).countedMode all r = _
  rw [counted_map,counted_query]; rfl

private theorem sfRoot (r seed p leaf vs) :
    (rootFromPath (query r) seed p leaf vs).countedMode all r = rootFromPath (Cost.seeded .cold) seed p leaf vs := by
  induction vs generalizing p leaf with
  | nil => simp only [rootFromPath,counted_pure]
  | cons v vs ih =>
    simp only [rootFromPath]
    split <;> simp only [shrincs_audit,parent,ih]

private theorem sfRecover (r seed p msg c vs) :
    (WotsC.recover (query r) seed p msg c vs).countedMode all r = WotsC.recover (Cost.seeded .cold) seed p msg c vs := by
  have step : (fun (i j : Nat) x => (chainHash (query r) seed p i.toUInt32 j.toUInt32 x).countedMode all r) =
      (fun (i j : Nat) => chainHash (Cost.seeded .cold) seed p i.toUInt32 j.toUInt32) :=
    funext fun _ => funext fun _ => funext fun _ => chain ..
  simp only [WotsC.recover,grindHash,shrincs_audit,Cost.seeded,Cost.SeedMode.extra,Nat.sub_self]
  congr 1
  funext d; split <;> try rfl
  split <;> try rfl
  simp only [shrincs_audit,tips,step]
  congr 1; funext v; split <;> simp only [shrincs_audit,pkHash] <;> rfl

private theorem stateful (r msg sig ctx key) : (verifyStatefulWith (query r) msg sig ctx key).countedMode all r =
    Cost.statefulWire .cold msg sig ctx key := by
  by_cases h : ctx.length > 255
  · simp [verifyStatefulWith,Cost.statefulWire,h,counted_pure]
  cases hp : StatefulPublicKey.parse key with
  | none => simp [verifyStatefulWith,Cost.statefulWire,h,hp,counted_pure]
  | some pk =>
    cases hs : parseStateful sig with
    | none => simp [verifyStatefulWith,Cost.statefulWire,h,hp,hs,counted_pure]
    | some sigVal =>
      cases fr : boundMessage ctx pk.slRoot msg with
      | error e => simp [verifyStatefulWith,Cost.statefulWire,h,hp,hs,fr,counted_pure]
      | ok framed =>
        simp only [verifyStatefulWith,Cost.statefulWire,h,ite_false,hp,hs,fr,Cost.stateful,messageHash,shrincs_audit,sfRecover]
        congr 1; funext d
        congr 1; funext o
        cases o <;> simp only [shrincs_audit,sfRoot]

private theorem xmss (r seed s msg vs) : (Oracle.xmss (query r) seed s msg vs).countedMode all r =
    Cost.xmss .cold seed s msg vs := by
  simp only [Oracle.xmss,Cost.xmss,shrincs_audit,tips,climb,slStep,slParent,tweak]
  rfl

private theorem forest (r seed s is vs) : (Oracle.forest (query r) seed s is vs).countedMode all r =
    Cost.forest .cold seed s is vs := by
  induction is generalizing vs with
  | nil => rfl
  | cons i is ih =>
    cases vs <;> simp only [Oracle.forest,Cost.forest,shrincs_audit,forsParent,forsHash,tweak,climb,ih] <;> rfl

private theorem layers (r seed msg vs ss) : (Oracle.layers (query r) seed msg vs ss).countedMode all r =
    Cost.layers .cold seed msg vs ss := by
  induction ss generalizing msg vs <;> simp only [Oracle.layers,Cost.layers,shrincs_audit,xmss, *]

theorem verifier_cost_mode (all : Bool) (role msg sig ctx key) :
    ((Oracle.verify (query role) msg sig ctx key).audit evalHash).1 =
        (Cost.verify .cold msg sig ctx key).1 ∧
    (if all then chargeAll ((Oracle.verify (query role) msg sig ctx key).audit evalHash).2 else charge role ((Oracle.verify (query role) msg sig ctx key).audit evalHash).2) =
        (Cost.verify .cold msg sig ctx key).2 := by
  have eq : (Oracle.verify (query role) msg sig ctx key).countedMode all role 0 = Cost.verify .cold msg sig ctx key := by
    cases sig with
    | nil => exact congrFun (stateful role msg [] ctx key) 0
    | cons tag body =>
      by_cases tagEq : tag = 255
      · subst tag
        cases hp : StatefulPublicKey.parse key with
        | none => simp only [Oracle.verify,Cost.verify,Cost.statelessWire,hp,shrincs_audit]
        | some pk =>
          cases fr : boundMessage ctx pk.sfRoot msg <;> cases hs : parseStatelessBody body <;>
            simp only [Oracle.verify,Cost.verify,Cost.statelessWire,Cost.stateless,hp,fr,hs,
              selection,recoverForest,tweak,shrincs_audit,forest,layers,bind_assoc,map_eq_pure_bind,pure_bind]
          rfl
      · unfold Oracle.verify Cost.verify
        split
        · rename_i h; exact False.elim (tagEq (List.cons.inj h).1)
        · split
          · rename_i h; exact False.elim (tagEq (List.cons.inj h).1)
          · exact congrFun (stateful role msg _ ctx key) 0
  rw [audit_cost_mode,Nat.zero_add] at eq
  exact Prod.mk.inj eq

theorem verifier_cost (role msg sig ctx key) :
    ((Oracle.verify (query role) msg sig ctx key).audit evalHash).1 = (Cost.verify .cold msg sig ctx key).1 ∧
    charge role ((Oracle.verify (query role) msg sig ctx key).audit evalHash).2 = (Cost.verify .cold msg sig ctx key).2 :=
  verifier_cost_mode false role msg sig ctx key

end Shrincs.Security.Shared
