import Proofs.StoppedCoupling
import Proofs.UxGameResampling
import Statements.BitcoinProfiles

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Work
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

private theorem cacheDivergences_cached {left right : Table} {a : Bytes}
    (mem : a ∈ cacheDivergences left right) :
    (left.answers.lookup a).isSome = true ∨ (right.answers.lookup a).isSome = true := by
  have hdiff : left.answers.lookup a ≠ right.answers.lookup a := by
    have hf := (List.mem_filter.mp mem).2
    simpa using hf
  cases hL : left.answers.lookup a with
  | some _ => exact Or.inl rfl
  | none =>
      cases hR : right.answers.lookup a with
      | some _ => exact Or.inr rfl
      | none => exact False.elim (hdiff (hL.trans hR.symm))

private theorem answer_preserves_ext {base s u : Table} {bs : Bytes} {d : Digest}
    (ext : ∀ a v, base.answers.lookup a = some v → s.answers.lookup a = some v)
    (ans : s.answer bs = some (d, u)) :
    ∀ a v, base.answers.lookup a = some v → u.answers.lookup a = some v := by
  intro a v hv
  have hs := ext a v hv
  unfold Table.answer at ans
  cases hl : s.answers.lookup bs with
  | some d' =>
      simp only [hl,Option.some.injEq,Prod.mk.injEq] at ans
      rcases ans with ⟨_,rfl⟩
      exact hs
  | none =>
      cases hf : s.fresh with
      | nil => simp [hl,hf] at ans
      | cons df rest =>
          simp only [hl,hf,Option.some.injEq,Prod.mk.injEq] at ans
          rcases ans with ⟨_,rfl⟩
          by_cases eq : a = bs
          · subst eq; simp [hs] at hl
          · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,hs]

private theorem ux_select_zero : Profiles.ux.select 0 = some (Fxmss.child Fxmss.root 1) := by
  decide

private theorem ux_reserve_ready_zero :
    Wallet.reserve Profiles.ux (.ready 0) =
      (Wallet.advance Profiles.ux 0, some ⟨0, Fxmss.child Fxmss.root 1⟩) := by
  simp [Wallet.reserve,ux_select_zero]

/-- **Full stopped-execution coupling for depth-eight UXMSS stateful-only (`game Profiles.ux Profiles.stateful`):**
    Resampling one nonroot keygen draw `index` preserves the public key, couples
    direct queries, couples the stateful signing response (including HMAC,
    message hash, grinding, and cached opening/chain replay), and couples final
    verification — producing prefix-comparable `stoppedPublicQueries` on `ds`
    and `ds.set index replacement`. -/
theorem ux_stateful_game_stopped_coupling
    (A : Adversary n) (e : Fin (2^384)) (r : Fin n)
    {ds : List Digest} (length : uxKeygenDraws ≤ ds.length)
    {key : StatefulSecretKey} {trace : Trace} {afterKey : Table}
    (keyRun : (Oracle.generateKey (query .keygen)
      (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node)
      (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node)
      (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) Profiles.ux).sample
        ⟨[],ds⟩ = some (key,trace,afterKey))
    (index : Nat) (notSl : index ≠ 287742) (notSf : index ≠ 292367)
    (consumed : index < uxKeygenDraws)
    (replacement : Digest) (changed : Bytes)
    (changedAt : (trace.map (inputAddress ∘ Entry.input))[index]? = some changed)
    (releaseL releaseR : Disclosure) :
    ∃ newTrace newTable,
      (Oracle.generateKey (query .keygen)
        (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node)
        (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node)
        (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) Profiles.ux).sample
          ⟨[],ds.set index replacement⟩ = some (key,newTrace,newTable) ∧
      (let forbidden := cacheDivergences afterKey newTable
       (∀ pL a, a ∈ forbidden → releaseL pL a = false) →
       (∀ pR a, a ∈ forbidden → releaseR pR a = false) →
       (∀ pL pR a, pL.length = pR.length → a ∉ forbidden → releaseL pL a = releaseR pR a) →
       (∀ uL f r' c digits preTr midL,
         (∀ a d, afterKey.answers.lookup a = some d → uL.answers.lookup a = some d) →
         (sfSignPrefix (query .signing) key (Fxmss.child Fxmss.root 1) f).sample uL =
           some (some (r',c,digits), preTr, midL) →
         changed ∉ fxOpeningAddresses key (Fxmss.child Fxmss.root 1) Fxmss.root Profiles.ux.depth ∧
         changed ∉ chainsAddresses key (Fxmss.child Fxmss.root 1).position 0 digits) →
       stoppedPublicQueries releaseL (game Profiles.ux Profiles.stateful A e r) ⟨[],ds⟩ [] <+:
         stoppedPublicQueries releaseR (game Profiles.ux Profiles.stateful A e r) ⟨[],ds.set index replacement⟩ [] ∨
       stoppedPublicQueries releaseR (game Profiles.ux Profiles.stateful A e r) ⟨[],ds.set index replacement⟩ [] <+:
         stoppedPublicQueries releaseL (game Profiles.ux Profiles.stateful A e r) ⟨[],ds⟩ []) := by
  let sk : Node := ⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩
  let prf : Node := ⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩
  let seed : Node := ⟨beBytes 16 e.val,beBytes_length ..⟩
  obtain ⟨newTrace,newTable,newRun,sfCoupled⟩ :=
    ux_sfSign_resampling sk prf seed Profiles.ux rfl rfl length keyRun
      index notSl notSf replacement changed changedAt
  have patchedLen : uxKeygenDraws ≤ (ds.set index replacement).length := by
    simpa using length
  have oldFresh := ux_keygen_unused_tape sk prf seed Profiles.ux rfl rfl length keyRun
  have newFresh := ux_keygen_unused_tape sk prf seed Profiles.ux rfl rfl patchedLen newRun
  have sameFresh : afterKey.fresh = newTable.fresh := by
    rw [oldFresh,newFresh]
    have hp := patchDraws_drop ds [(index,replacement)] uxKeygenDraws (by
      intro p hp; simp at hp; subst hp; exact consumed)
    simpa [patchDraws] using hp.symm
  have initAway : TableAway (cacheDivergences afterKey newTable) afterKey newTable :=
    TableAway.ofDivergences sameFresh
  have oldLen : trace.length = uxKeygenDraws := by
    obtain ⟨_,tr',_,_,run',hlen,_,_⟩ := ux_keygen_tape sk prf seed Profiles.ux rfl rfl ds length
    rw [keyRun] at run'
    cases run'
    exact hlen
  have newLen : newTrace.length = uxKeygenDraws := by
    obtain ⟨_,tr',_,_,run',hlen,_,_⟩ :=
      ux_keygen_tape sk prf seed Profiles.ux rfl rfl (ds.set index replacement) patchedLen
    rw [newRun] at run'
    cases run'
    exact hlen
  obtain ⟨_,_,hlay⟩ := generated_secret_fields sk prf seed Profiles.ux keyRun
  refine ⟨newTrace,newTable,newRun,?_⟩
  dsimp only
  intro forbUnrelL forbUnrelR relAgree unrelSign
  let forbidden := cacheDivergences afterKey newTable
  have hPrivKg := privOnly_generateKey sk prf seed Profiles.ux
  have hGame (t : Table) (rel : Disclosure) :
      stoppedPublicQueries rel (game Profiles.ux Profiles.stateful A e r) t [] =
      stoppedPublicQueries rel
        ((Oracle.generateKey (query .keygen) sk prf seed Profiles.ux) >>= fun k =>
          interact k Profiles.stateful (Profiles.stateful.stateful+Profiles.stateful.stateless+Profiles.stateful.hash+1) {}
            (A r k.publicKey.bytes) >>= finish k.publicKey) t [] := by
    rfl
  rw [hGame,hGame,
      stoppedPublicQueries_priv_bind hPrivKg releaseL [] keyRun,
      stoppedPublicQueries_priv_bind hPrivKg releaseR [] newRun]
  let Inv : Transcript → Table → Table → Prop := fun t uL uR =>
    (∀ a d, afterKey.answers.lookup a = some d → uL.answers.lookup a = some d) ∧
    (∀ a d, newTable.answers.lookup a = some d → uR.answers.lookup a = some d) ∧
    (t.stateful = 0 → t.wallet = .ready 0)
  have hOrdL : ((trace.reverse ++ []).filter (fun e : Entry => ordinary e.phase)).map Entry.input = [] := by
    rw [filter_ord_priv_append (privOnly_trace_not_ord hPrivKg keyRun)]; rfl
  have hOrdR : ((newTrace.reverse ++ []).filter (fun e : Entry => ordinary e.phase)).map Entry.input = [] := by
    rw [filter_ord_priv_append (privOnly_trace_not_ord hPrivKg newRun)]; rfl
  apply interact_finish_prefix_comparable forbidden releaseL releaseR Inv key Profiles.stateful
    (Profiles.stateful.stateful+Profiles.stateful.stateless+Profiles.stateful.hash+1) {}
    (A r key.publicKey.bytes) initAway ⟨fun _ _ h => h, fun _ _ h => h, fun _ => rfl⟩
    (by simp [oldLen,newLen]) (by rw [hOrdL,hOrdR])
    (fun a ha => cacheDivergences_cached ha)
    (by rw [hOrdL]; intro _ _ h; cases h)
    forbUnrelL forbUnrelR relAgree
    (fun t' bs d uL uR uL' uR' ⟨eL,eR,hw⟩ hL hR =>
      ⟨answer_preserves_ext eL hL, answer_preserves_ext eR hR, hw⟩)
  -- Sign coupling for Profiles.ux, Profiles.stateful = ⟨1, 0, 65536⟩
  intro req t' uL uR
  dsimp only
  intro ⟨eL,eR,hw⟩ hsf hsl uAway uCached ansL trL nextL hRunL
  have hResSome : req.reserve = true ∧ t'.stateful = 0 := by
    cases hreq : req.reserve with
    | false =>
        simp [hreq,Profiles.stateful] at hsl
    | true =>
        simp only [hreq,ite_true] at hsf hsl
        cases hopt : (Wallet.reserve key.layout t'.wallet).2 with
        | none => simp [hopt,Profiles.stateful] at hsl
        | some _ =>
            simp only [hopt,Option.isSome_some,Bool.toNat_true,Profiles.stateful] at hsf
            exact ⟨rfl,by omega⟩
  obtain ⟨hReqTrue,hSfZero⟩ := hResSome
  have hWallet : t'.wallet = .ready 0 := hw hSfZero
  have hReserve : (if req.reserve then Wallet.reserve key.layout t'.wallet else (t'.wallet, none)) =
      (Wallet.advance Profiles.ux 0, some ⟨0, Fxmss.child Fxmss.root 1⟩) := by
    rw [hReqTrue,hlay,hWallet]
    simpa only [ite_true] using ux_reserve_ready_zero
  simp only [hReserve,Option.map_some] at hRunL ⊢
  unfold Oracle.sign at hRunL ⊢
  by_cases hCtx : req.context.length > 255
  · simp only [hCtx,ite_true] at hRunL ⊢
    cases hRunL
    exact Or.inr ⟨[],uR,rfl,rfl,uAway,⟨eL,eR,fun h => by simp at h⟩,uCached⟩
  · simp only [hCtx,ite_false,Option.bind_some,hlay] at hRunL ⊢
    cases hBound : boundMessage req.context key.publicKey.slRoot req.message with
    | error err =>
        simp only [hBound] at hRunL ⊢
        cases hRunL
        exact Or.inr ⟨[],uR,rfl,rfl,uAway,⟨eL,eR,fun h => by simp at h⟩,uCached⟩
    | ok f =>
        simp only [hBound] at hRunL ⊢
        obtain ⟨trR,nextR,hRunR,hLenEq,nextAway,nextEL,nextER⟩ :=
          sfCoupled uAway eL eR hRunL (fun r' c digits preTr midL hPre =>
            unrelSign uL f r' c digits preTr midL eL hPre)
        refine Or.inr ⟨trR,nextR,hRunR,hLenEq,nextAway,⟨nextEL,nextER,fun h => by simp at h⟩,?_⟩
        intro a ha
        rcases cacheDivergences_cached ha with hL | hR
        · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hL
          exact Or.inl (by simp [nextEL a v hv])
        · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hR
          exact Or.inr (by simp [nextER a v hv])

end Shrincs.Security.ROM.FirstHidden
