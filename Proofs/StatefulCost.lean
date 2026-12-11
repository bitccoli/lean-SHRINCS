import Proofs.CostPrimitives
import Proofs.SignatureCodec

namespace Shrincs.Cost

variable [HashSemantics]
attribute [local irreducible] evalHash

theorem path_run (mode seed p leaf path n) : rootFromPath (seeded mode) seed p leaf path n =
    (rootFromPath evalHash seed p leaf path, n + path.length*(1+mode.extra)) := by
  induction path generalizing p leaf n with
  | nil => simp [rootFromPath]; rfl
  | cons s path ih =>
    simp only [rootFromPath, bind]
    split <;> simp only [StateT.bind, bind, parent_run, ih, List.length_cons, Nat.succ_mul] <;> congr 1 <;> omega

def sfFull (mode : SeedMode) (framed depth : Nat) :=
  sfMsg framed + (1+mode.extra) + 240*(1+mode.extra) + (9+mode.extra) + depth*(1+mode.extra)

def sfDigits (pk : StatefulPublicKey) (s : StatefulSignature) (framed : Bytes) :=
  WotsC.digitsAt pk.seed s.position
    (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position framed) s.counter

def sfResult (pk : StatefulPublicKey) (s : StatefulSignature) (framed : Bytes) : Bool := Id.run do
  let digest ← messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position framed
  let some leaf ← WotsC.recover evalHash pk.seed s.position digest s.counter s.chains | return false
  return (← rootFromPath evalHash pk.seed s.position leaf s.path).val == pk.sfRoot.val

theorem stateful_run (mode pk s framed n) (len : s.chains.length = 32) :
    stateful mode pk s framed n =
      (sfResult pk s framed, n + if (sfDigits pk s framed).isSome then sfFull mode framed.length s.path.length
                                  else sfMsg framed.length + (1+mode.extra)) := by
  let f := fun (c j : Nat) => chainHash evalHash pk.seed s.position c.toUInt32 j.toUInt32
  let step := fun (c j : Nat) => chainHash (seeded mode) pk.seed s.position c.toUInt32 j.toUInt32
  have hc : ∀ c j v n, step c j v n = (f c j v, n+(1+mode.extra)) := fun _ _ _ _ => chain_run ..
  unfold stateful sfResult sfDigits WotsC.digitsAt
  simp only [WotsC.recover, bind, StateT.bind, message_run, grind_run, Id.run]
  cases hd : wotsDigits (grindHash evalHash pk.seed s.position
      (messageHash evalHash s.randomizer pk.seed pk.sfRoot s.position framed) s.counter) with
  | some ds =>
    have hl := (WotsC.digit_facts hd).1
    have size := len.trans hl.symm
    have endpoints := fun n => endpoints_run step f _ hc ds s.chains 0 n size
    dsimp only [step, f] at endpoints
    simp only [size, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, StateT.bind, bind, endpoints,
      WotsC.verification_chain_steps hd, Option.isSome_some, sfFull]
    have fits : ((WotsC.endpoints f 0 ds s.chains).flatMap Subtype.val).length = Params.chainBytes := by
      rw [nodes_length, endpoints_length f ds s.chains 0 size, hl]; rfl
    dsimp only [f] at fits
    simp only [StateT.bind, bind, sized, fits, ↓reduceDIte, pk_run, pure, StateT.pure, path_run, Nat.add_assoc]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Nat.add_assoc]

end Shrincs.Cost
