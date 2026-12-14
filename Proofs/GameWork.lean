import Proofs.ChallengerWork
import Proofs.ROMBound
import Proofs.AuditCost

namespace Shrincs.Security.Work
open Shared
variable [HashSemantics]
set_option maxRecDepth 4096
set_option exponentiation.threshold 512
attribute [local irreducible] Oracle.sign Oracle.verify Cost.verify Oracle.generateKey Oracle.sfSign Oracle.slSign

theorem verify_calls (msg sig ctx pk) : calls evalHash (Oracle.verify (query .verification) msg sig ctx pk) ≤
    (Cost.verify .cold msg sig ctx pk).2 := by
  have h := (verifier_cost_mode true .verification msg sig ctx pk).2
  change chargeAll _ = _ at h
  rw [← h]
  have le (tr : Trace) : tr.length ≤ chargeAll tr := by
    induction tr with
    | nil => exact Nat.le_refl 0
    | cons e tr ih =>
      change tr.length+1 ≤ Cost.blocks e.input.length + chargeAll tr
      unfold Cost.blocks; omega
  exact le _

private def signingCase (tooLong : Bool) (loc : Option Location) (sf sl : Except Error Bytes)
    (stateful : Location → Bytes → Query (Except Error Bytes)) (stateless : Bytes → Query Bytes) :
    Query (Except Error Bytes) := do
  if tooLong then return .error .contextTooLong
  match loc with
  | some pos => match sf with
    | .error e => return .error e
    | .ok f => stateful pos f
  | none => match sl with
    | .error e => return .error e
    | .ok f => return .ok (← stateless f)

omit [HashSemantics] in
private theorem signingCase_cost (H : Bytes → Digest) (bad loc sf sl stateful stateless S L)
    (hs : ∀ p f, calls H (stateful p f) ≤ S) (hl : ∀ f, calls H (stateless f) ≤ L) :
    calls H (signingCase bad loc sf sl stateful stateless) ≤ S*loc.isSome.toNat + L*loc.isNone.toNat := by
  cases bad <;> cases loc <;> cases sf <;> cases sl <;>
    simp [signingCase,hs,hl]

omit [HashSemantics] in
theorem sign_cost (H : Bytes → Digest) (k : StatefulSecretKey) (req : Request) (slot : Option Wallet.Reservation)
    (valid : ∀ u, slot = some u → k.layout.select u.counter.toNat = some u.leaf) :
    calls H (Oracle.sign (query .signing) req.message req.context k (slot.map (·.counter)) req.randomness) ≤
      sfCap k.layout*slot.isSome.toNat + slCap*slot.isNone.toNat := by
  let find := (slot.map (·.counter)).bind fun q => k.layout.select q.toNat
  have shape : find.isSome = slot.isSome ∧ find.isNone = slot.isNone := by
    cases slot with
    | none => exact ⟨rfl,rfl⟩
    | some u => simp [find,valid]
  let sf := Oracle.sfSign (query .signing) k
  let sl := fun f => Oracle.slSign (query .signing) k f req.randomness
  let sfMsg := boundMessage req.context k.publicKey.slRoot req.message
  let slMsg := boundMessage req.context k.publicKey.sfRoot req.message
  have eq : Oracle.sign (query .signing) req.message req.context k (slot.map (·.counter)) req.randomness =
      signingCase (decide (req.context.length > 255)) find sfMsg slMsg sf sl := by
    unfold Oracle.sign signingCase
    simp only [decide_eq_true_eq]
    rfl
  rw [eq,← shape.1,← shape.2]
  exact signingCase_cost H _ _ _ _ sf sl _ _ (sf_sign H .signing k)
    (fun f => sl_sign H .signing k f req.randomness)

def spent (l : Layout) (t : Transcript) := sfCap l * t.stateful + slCap * t.stateless + t.direct

theorem interaction {k b n t a u x ok}
    (out : (interact k b n t a).read evalHash = some (u,x,ok)) :
    calls evalHash (interact k b n t a) + spent k.layout t ≤ spent k.layout u +
      (Cost.verify .cold x.message x.signature x.context k.publicKey.bytes).2 := by
  induction n generalizing t a with
  | zero => cases out
  | succ n ih =>
    cases a with
    | finish y =>
      simp only [interact,shrincs_audit,Option.some.injEq,Prod.mk.injEq] at out
      obtain ⟨rfl,rfl,_⟩ := out
      simp only [interact,bind_calls,pure_calls,Nat.add_zero]
      have := verify_calls y.message y.signature y.context k.publicKey.bytes
      omega
    | hash bs next =>
      simp only [interact] at out ⊢
      split at out
      · cases out
      · rename_i admitted
        simp only [admitted,ite_false,bind_calls,hash_calls,shrincs_audit] at out ⊢
        have recBound := ih out
        simp only [spent] at recBound ⊢
        have : 1 ≤ Cost.blocks bs.length := by unfold Cost.blocks; omega
        omega
    | sign req next =>
      simp only [interact] at out ⊢
      generalize er : (if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)) = res at out ⊢
      obtain ⟨w,slot⟩ := res
      split at out
      · cases out
      · rename_i admitted
        simp only [admitted,Bool.false_eq_true,ite_false,bind_calls,shrincs_audit] at out ⊢
        have recBound := ih out
        have hs := sign_cost evalHash k req slot (by
          intro u hu; subst slot
          split at er <;> first | exact reserved_select er | cases er)
        simp only [spent,Nat.mul_add] at recBound ⊢
        omega

def drawCap (l : Layout) (b : Budget) :=
  keyCap l + (sfCap l * b.stateful + slCap * b.stateless + b.hash + (1+b.stateful+b.stateless)*134659)

theorem body_calls {k : StatefulSecretKey} {b : Budget} {a : Program} {n t x ok}
    (out : (interact k b n {} a).read evalHash = some (t,x,ok))
    (budget : within b k.publicKey t x = true) :
    calls evalHash (interact k b n {} a >>= ROM.finish k.publicKey) ≤
      sfCap k.layout * b.stateful + slCap * b.stateless + b.hash + (1+b.stateful+b.stateless)*134659 := by
  have lim := budget
  simp only [within,charged,Bool.and_eq_true,decide_eq_true_eq] at lim
  have original := out
  rw [interact_result] at original
  obtain ⟨⟨t',x'⟩,played,eq⟩ := Option.map_eq_some_iff.mp original
  have et : t' = t := congrArg Prod.fst eq
  subst t'
  have issued := run_issued played (by decide)
  have ia := interaction out
  simp only [spent,Nat.mul_zero,Nat.add_zero] at ia
  have replay := Replay.all_size k.publicKey (x::t.issued)
  have rr : calls evalHash (Replay.inspectAll k.publicKey (x::t.issued)) ≤ (1+b.stateful+b.stateless)*134659 := by
    simpa only [calls,Replay.inputs,List.length_map] using Nat.le_trans replay
      (Nat.mul_le_mul_right 134659 (by simp only [List.length_cons]; omega))
  have sf := Nat.mul_le_mul_left (sfCap k.layout) lim.1.1
  have sl := Nat.mul_le_mul_left slCap lim.1.2
  rw [bind_calls,out]
  cases ok <;> simp only [ROM.finish,bind_calls,pure_calls,Nat.add_zero] <;> omega

private theorem program_calls (gen : Query StatefulSecretKey) (l : Layout) (b : Budget)
    (fuel : Nat) (choose : Bytes → Program) (pk : StatefulPublicKey) (t : Transcript) (x : Triple) (ok : Bool)
    (genCost : calls evalHash gen ≤ keyCap l) (layout : (gen.read evalHash).layout = l) :
    let body := fun (k : StatefulSecretKey) => interact k b fuel {} (choose k.publicKey.bytes) >>= ROM.finish k.publicKey
    (gen >>= body).read evalHash = (pk,some (t,x,ok)) → within b pk t x = true →
    calls evalHash (gen >>= body) ≤ drawCap l b := by
  intro body finished budget
  let k := gen.read evalHash
  simp only [body,shrincs_audit,ROM.finish_read,Prod.mk.injEq] at finished
  obtain ⟨rfl,out⟩ := finished
  have bo := body_calls (k := k) out budget
  change k.layout = l at layout
  rw [layout] at bo
  rw [bind_calls,drawCap]
  exact Nat.add_le_add genCost bo

theorem admitted_calls {l b} {A : Adversary n} {e r pk t x ok}
    (out : (ROM.game l b A e r).read evalHash = (pk,some (t,x,ok))) (budget : within b pk t x = true) :
    calls evalHash (ROM.game l b A e r) ≤ drawCap l b := by
  let node := fun (v : Nat) => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
  let gen := Oracle.generateKey (query .keygen) (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
  have key : gen.read evalHash = keyFromTape l e := by
    simp only [gen,node,read_generateKey,Oracle.generateKey_sha256,keyFromTape]
  have lay : (gen.read evalHash).layout = l := by rw [key]; rfl
  exact program_calls gen l b (b.stateful+b.stateless+b.hash+1) (A r) pk t x ok
    (keygen evalHash .keygen _ _ _ l) lay out budget

end Shrincs.Security.Work
