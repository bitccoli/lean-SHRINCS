import Proofs.SeedPublicPrefix

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Work

set_option maxHeartbeats 1000000

private theorem no_public_any (past : Trace)
    (allPrivate : ∀ e ∈ past, ordinary e.phase = false) (a : Bytes) :
    past.any (fun e => ordinary e.phase && e.input == a) = false := by
  induction past with
  | nil => rfl
  | cons e es ih =>
      have hp := allPrivate e (List.mem_cons_self ..)
      have tail : ∀ z ∈ es, ordinary z.phase = false :=
        fun z hz => allPrivate z (List.mem_cons_of_mem _ hz)
      simp [hp,ih tail]

/-- A private keygen segment starting with no public rows completes in the
    joint stop exactly when it completes in the table sampler. -/
theorem privOnly_joint_done_no_public
    (release : Disclosure) {p : Query α} (privateOnly : PrivOnly p)
    {s last : Table} {tr past : Trace} {value : α}
    (allPrivate : ∀ e ∈ past, ordinary e.phase = false)
    (run : p.sample s = some (value,tr,last)) :
    jointStopped release p s past = .done value (tr.reverse ++ past) := by
  induction privateOnly generalizing s last tr past value with
  | done v => cases run; rfl
  | @ask role a next priv rest ih =>
      simp only [Query.sample,Option.bind_eq_bind,
        Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,answer,⟨v,es,finalTable⟩,sub,eq⟩ := run
      cases eq
      have noHit : hidden release past s role a = false := by
        simp [hidden,priv]
      have noReuse : prequeryReuse past role a = false := by
        simp [prequeryReuse,publicBeforePrivate,
          no_public_any past allPrivate a,priv]
      have nextPrivate : ∀ e ∈ (⟨role,a,d⟩::past),
          ordinary e.phase = false := by
        intro e mem
        rcases List.mem_cons.mp mem with rfl | prior
        · exact priv
        · exact allPrivate e prior
      have tail := ih d nextPrivate sub
      simpa [jointStopped,noHit,noReuse,answer,List.reverse_cons,
        List.append_assoc] using tail

private theorem sampled_keygen_public_seed
    (sk prf seed : Node) (layout : Layout)
    {ds : List Digest} {key : StatefulSecretKey}
    {tr : Trace} {last : Table}
    (run : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (key,tr,last)) :
    key.publicKey.seed = seed := by
  have audited := congrArg Prod.fst (ROM.sampled_audit run)
  rw [audit_read] at audited
  change (Oracle.generateKey (query .keygen) sk prf seed layout).read
    (ROM.world last).digest = key at audited
  rw [← audited]
  simp only [Oracle.generateKey,read_bind,read_pure]

/-- Same-tape depth-eight keygens start the adaptive public-prefix coupling
    with no public queries in either keygen prefix. -/
theorem depth8_seed_game_prefix
    (skL skR prfL prfR seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    (b : Budget) (fuel : Nat) (A : Adversary n) (r : Fin n)
    {ds : List Digest} (length : Work.bxKeygenDraws ≤ ds.length)
    {kL kR : StatefulSecretKey} {trL trR : Trace} {tL tR : Table}
    (runL : (Oracle.generateKey (query .keygen) skL prfL seed layout).sample
      ⟨[],ds⟩ = some (kL,trL,tL))
    (runR : (Oracle.generateKey (query .keygen) skR prfR seed layout).sample
      ⟨[],ds⟩ = some (kR,trR,tR))
    (nonzero : seed.val ≠ List.replicate 16 0)
    (releaseL releaseR : Disclosure)
    (neverL : ∀ a, IsSeedBearing a → ∀ past, releaseL past a = false)
    (neverR : ∀ a, IsSeedBearing a → ∀ past, releaseR past a = false) :
    jointPublicQueries releaseL
      (Oracle.generateKey (query .keygen) skL prfL seed layout >>= fun k =>
        interact k b fuel {} (A r k.publicKey.bytes) >>= finish k.publicKey)
      ⟨[],ds⟩ [] <+:
    jointPublicQueries releaseR
      (Oracle.generateKey (query .keygen) skR prfR seed layout >>= fun k =>
        interact k b fuel {} (A r k.publicKey.bytes) >>= finish k.publicKey)
      ⟨[],ds⟩ [] ∨
    jointPublicQueries releaseR
      (Oracle.generateKey (query .keygen) skR prfR seed layout >>= fun k =>
        interact k b fuel {} (A r k.publicKey.bytes) >>= finish k.publicKey)
      ⟨[],ds⟩ [] <+:
    jointPublicQueries releaseL
      (Oracle.generateKey (query .keygen) skL prfL seed layout >>= fun k =>
        interact k b fuel {} (A r k.publicKey.bytes) >>= finish k.publicKey)
      ⟨[],ds⟩ [] := by
  obtain ⟨samePk,inv⟩ := depth8_seed_initial_signInv_closed
    skL skR prfL prfR seed layout depth length runL runR
  obtain ⟨seedL,prfFieldL,layoutL⟩ := generated_secret_fields
    skL prfL seed layout runL
  obtain ⟨seedR,prfFieldR,layoutR⟩ := generated_secret_fields
    skR prfR seed layout runR
  have sameLayout : kL.layout = kR.layout := layoutL.trans layoutR.symm
  have depthL : kL.layout.depth ≤ 8 := by
    rw [layoutL,depth]
    exact Nat.le_refl _
  have nonzeroL : kL.publicKey.seed.val ≠ List.replicate 16 0 := by
    rw [sampled_keygen_public_seed skL prfL seed layout runL]
    exact nonzero
  have privL := privOnly_generateKey skL prfL seed layout
  have privR := privOnly_generateKey skR prfR seed layout
  have doneL := privOnly_joint_done_no_public releaseL privL
    (past := []) (by simp) runL
  have doneR := privOnly_joint_done_no_public releaseR privR
    (past := []) (by simp) runR
  rw [jointPublicQueries_priv_bind_completed releaseL privL _
      ⟨[],ds⟩ tL [] trL kL runL doneL,
    jointPublicQueries_priv_bind_completed releaseR privR _
      ⟨[],ds⟩ tR [] trR kR runR doneR]
  have alignedInv : SeedSignInv kL.skSeed kR.skSeed kL.skPrf kR.skPrf
      (cacheDivergences tL tR) (tracePairs trL trR)
      tL tR trL.reverse trR.reverse := by
    simpa only [seedL,seedR,prfFieldL,prfFieldR] using inv
  have tail := alignedInv.interact_finish_prefix kL kR samePk
    sameLayout depthL nonzeroL b fuel {} (A r kL.publicKey.bytes)
    releaseL releaseR neverL neverR
  simpa only [samePk,List.append_nil] using tail

end Shrincs.Security.ROM.FirstHidden
