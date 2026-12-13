import Proofs.InteractionPublicCost
import Proofs.InspectAllOmit
import Statements.BitcoinProfiles

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512
attribute [local irreducible] Oracle.generateKey

private theorem weighted_sublist_le {xs ys : List Bytes}
    (sub : List.Sublist xs ys) :
    (xs.map fun a => Cost.blocks a.length).sum ≤
      (ys.map fun a => Cost.blocks a.length).sum := by
  induction sub with
  | slnil => exact Nat.le_refl 0
  | cons a sub ih =>
      simp only [List.map_cons,List.sum_cons]
      omega
  | cons_cons a sub ih =>
      simp only [List.map_cons,List.sum_cons]
      omega

private theorem eraseDups_sublist (xs : List Bytes) : List.Sublist xs.eraseDups xs := by
  cases xs with
  | nil => exact List.Sublist.slnil
  | cons a rest =>
      rw [List.eraseDups_cons]
      apply List.Sublist.cons_cons
      exact (eraseDups_sublist (rest.filter fun b => !b == a)).trans
        List.filter_sublist
termination_by xs.length
decreasing_by
  simp_wf
  have h := List.length_filter_le (fun b : Bytes => !b == a) rest
  omega

theorem ordinary_dedup_cost_le (qs : List Bytes) :
    ((qs.eraseDups.map fun a => Cost.blocks a.length).sum) ≤
      (qs.map fun a => Cost.blocks a.length).sum :=
  weighted_sublist_le (eraseDups_sublist qs)

/-- Given the admitted direct and verifier charge, the actual interaction's
    deduplicated ordinary inputs fit the Bitcoin SHA-256 budget. -/
theorem interact_ordinary_dedup_budget [HashSemantics]
    (k : StatefulSecretKey) (b : Budget) (fuel : Nat)
    (t : Transcript) (prog : Program) (clock : Nat)
    (admitted :
      (((responses k b fuel t prog clock).flatMap direct).map
        fun a => Cost.blocks a.length).sum +
        candidateVerifyCost k ((interact k b fuel t prog).read evalHash) ≤ b.hash) :
    (((ordinaryInputs ((interact k b fuel t prog).audit evalHash).2).eraseDups.map
      fun a => Cost.blocks a.length).sum) ≤ b.hash := by
  have raw := interact_ordinary_blocks k b fuel t prog clock
  calc
    _ ≤ ((ordinaryInputs ((interact k b fuel t prog).audit evalHash).2).map
        fun a => Cost.blocks a.length).sum := ordinary_dedup_cost_le _
    _ = _ := raw
    _ ≤ b.hash := admitted

/-- A completed, admitted Bitcoin play has at most the advertised number of
    distinct ordinary SHA-256 compression blocks during interaction. -/
theorem bitcoin_interact_ordinary_dedup_budget [HashSemantics]
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {t : Transcript} {x : Triple}
    (played : play l b A e r = some (t,x))
    (admitted : within b (keyFromTape l e).publicKey t x = true) :
    let k := keyFromTape l e
    let act := interact k b (b.stateful+b.stateless+b.hash+1) {}
      (A r k.publicKey.bytes)
    (((ordinaryInputs (act.audit evalHash).2).eraseDups.map
      fun a => Cost.blocks a.length).sum) ≤ b.hash := by
  let k := keyFromTape l e
  let fuel := b.stateful+b.stateless+b.hash+1
  let act := interact k b fuel {} (A r k.publicKey.bytes)
  let gen := Oracle.generateKey (query .keygen) k.skSeed k.skPrf
    k.publicKey.seed l
  have accounting := (Profiles.query_accounting played admitted).2.1
  have readOut : act.read evalHash = some (t,x,
      Shrincs.verify x.message x.signature x.context k.publicKey.bytes) := by
    change (interact k b fuel {} (A r k.publicKey.bytes)).read evalHash = _
    rw [Shared.interact_result]
    change (play l b A e r).map _ = _
    rw [played]
    rfl
  apply interact_ordinary_dedup_budget k b fuel {} (A r k.publicKey.bytes)
    (gen.audit evalHash).2.length
  rw [readOut]
  change (((bitcoinSchedule l b A e r).flatMap direct).map
    fun a => Cost.blocks a.length).sum +
      (Cost.verify .cold x.message x.signature x.context k.publicKey.bytes).2 ≤
      b.hash
  exact accounting

/-- If the final candidate verifies, its public inspection contributes no
    new distinct ordinary SHA input beyond the interaction's verifier. -/
theorem candidate_inspection_dedup_after_interact [HashSemantics]
    (k : StatefulSecretKey) (b : Budget) (fuel : Nat)
    (t : Transcript) (prog : Program) (clock : Nat)
    (u : Transcript) (x : Triple)
    (result : (interact k b fuel t prog).read evalHash = some (u,x,true))
    (verified : (Oracle.verify (query .verification)
      x.message x.signature x.context k.publicKey.bytes).read evalHash = true) :
    let ordinary := ordinaryInputs ((interact k b fuel t prog).audit evalHash).2
    ((((ordinary ++ inputs evalHash (inspect k.publicKey x)).eraseDups).map
      fun a => Cost.blocks a.length).sum) =
      ((ordinary.eraseDups).map fun a => Cost.blocks a.length).sum := by
  let ordinary := ordinaryInputs ((interact k b fuel t prog).audit evalHash).2
  have hInputs := interact_ordinary_inputs k b fuel t prog clock
  rw [result] at hInputs
  have sub : inputs evalHash (inspect k.publicKey x) ⊆ ordinary := by
    intro a member
    have inside := verified_inspection_inputs_subset k.publicKey x verified member
    change a ∈ ordinaryInputs ((interact k b fuel t prog).audit evalHash).2
    rw [hInputs]
    exact List.mem_append.mpr (Or.inr inside)
  exact eraseDups_append_subset_cost ordinary _ sub

theorem ordOnly_inspect (pk : StatefulPublicKey) (x : Triple) :
    OrdOnly (inspect pk x) := by
  have h := ordOnly_finish pk (some (({} : Transcript),x,true))
  have shape : finish pk (some (({} : Transcript),x,true)) =
      (inspect pk x >>= fun _ => pure (pk,some (({} : Transcript),x,true))) := by
    simp [finish,inspectAll]
  rw [shape] at h
  exact OrdOnly.bind_head h

/-- On a successful candidate, the game prefix has exactly the interaction's
    ordinary inputs followed by the one public inspection. -/
theorem gameBeforeIssued_ordinary_inputs_of_success [HashSemantics]
    (l : Layout) (b : Budget) (A : Adversary n)
    (e : Fin (2^384)) (r : Fin n) (t : Transcript) (x : Triple)
    (result :
      (interact (keyFromTape l e) b (b.stateful+b.stateless+b.hash+1) {}
        (A r (keyFromTape l e).publicKey.bytes)).read evalHash =
        some (t,x,true)) :
    let k := keyFromTape l e
    let act := interact k b (b.stateful+b.stateless+b.hash+1) {}
      (A r k.publicKey.bytes)
    ordinaryInputs ((gameBeforeIssued l b A e r).audit evalHash).2 =
      ordinaryInputs (act.audit evalHash).2 ++
        inputs evalHash (inspect k.publicKey x) := by
  let k := keyFromTape l e
  let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
  let gen := Oracle.generateKey (query .keygen)
    (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
  have genRead : gen.read evalHash = k := by
    simp only [gen,Shared.read_generateKey,Oracle.generateKey_sha256]
    rfl
  have genPrivate : PrivOnly gen :=
    privOnly_generateKey (node (e.val/2^256))
      (node (e.val/2^128)) (node e.val) l
  simp only [gameBeforeIssued]
  change ordinaryInputs
    ((gen >>= fun key =>
      interact key b (b.stateful+b.stateless+b.hash+1) {}
        (A r key.publicKey.bytes) >>= fun out =>
      match out with
      | some (_,candidate,true) =>
          inspect key.publicKey candidate >>= fun _ => pure (key.publicKey,out)
      | _ => pure (key.publicKey,out)).audit evalHash).2 = _
  rw [Replay.audit_bind,genRead,ordinaryInputs_append]
  rw [privOnly_audit_ordinary_nil evalHash genPrivate,List.nil_append]
  rw [Replay.audit_bind,result,ordinaryInputs_append]
  change ordinaryInputs ((interact k b (b.stateful+b.stateless+b.hash+1) {}
      (A r k.publicKey.bytes)).audit evalHash).2 ++
    ordinaryInputs ((inspect k.publicKey x >>= fun _ =>
      pure (k.publicKey,some (t,x,true))).audit evalHash).2 = _
  rw [Replay.audit_bind,ordinaryInputs_append]
  change ordinaryInputs ((interact k b (b.stateful+b.stateless+b.hash+1) {}
      (A r k.publicKey.bytes)).audit evalHash).2 ++
    (ordinaryInputs ((inspect k.publicKey x).audit evalHash).2 ++ []) = _
  rw [List.append_nil]
  exact congrArg (List.append
    (ordinaryInputs ((interact k b (b.stateful+b.stateless+b.hash+1) {}
      (A r k.publicKey.bytes)).audit evalHash).2))
    (ordOnly_audit_ordinary_inputs evalHash (ordOnly_inspect k.publicKey x))

/-- Issued-signature replay is omitted; candidate inspection repeats only
    verifier inputs. The resulting game prefix fits the admitted hash budget. -/
theorem bitcoin_gameBeforeIssued_ordinary_dedup_budget [HashSemantics]
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {t : Transcript} {x : Triple}
    (played : play l b A e r = some (t,x))
    (admitted : within b (keyFromTape l e).publicKey t x = true)
    (valid : Shrincs.verify x.message x.signature x.context
      (keyFromTape l e).publicKey.bytes = true) :
    (((ordinaryInputs ((gameBeforeIssued l b A e r).audit evalHash).2).eraseDups.map
      fun a => Cost.blocks a.length).sum) ≤ b.hash := by
  let k := keyFromTape l e
  let fuel := b.stateful+b.stateless+b.hash+1
  let act := interact k b fuel {} (A r k.publicKey.bytes)
  have validK : Shrincs.verify x.message x.signature x.context
      k.publicKey.bytes = true := valid
  have result : act.read evalHash = some (t,x,true) := by
    change (interact k b fuel {} (A r k.publicKey.bytes)).read evalHash = _
    rw [Shared.interact_result]
    change (play l b A e r).map _ = _
    rw [played]
    change some (t,x,Shrincs.verify x.message x.signature x.context
      k.publicKey.bytes) = some (t,x,true)
    rw [validK]
  have verified : (Oracle.verify (query .verification)
      x.message x.signature x.context k.publicKey.bytes).read evalHash = true := by
    rw [Shared.read_verify,Oracle.verify_sha256]
    exact validK
  have inputsEq := gameBeforeIssued_ordinary_inputs_of_success l b A e r t x result
  rw [inputsEq]
  rw [candidate_inspection_dedup_after_interact k b fuel {} (A r k.publicKey.bytes)
    0 t x result verified]
  exact bitcoin_interact_ordinary_dedup_budget played admitted

end Shrincs.Security.ROM.FirstHidden
