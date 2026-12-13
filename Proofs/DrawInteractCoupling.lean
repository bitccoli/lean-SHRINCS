import Proofs.DrawInterpreter
import Proofs.WinningJointPublicCost

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

private theorem DrawSignInv.ordOnly_public_prefix_step
    {a₀ : Bytes} {dL dR : Digest}
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {p : Query α} {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (ordOnly : OrdOnly p)
    (releaseL releaseR : Disclosure)
    (unreleased : ∀ (uL uR : Table) (pL pR : Trace),
      DrawSignInv a₀ dL dR forbidden pairs uL uR pL pR →
      (∀ a ∈ forbidden, releaseL pL a = false) ∧ (∀ a ∈ forbidden, releaseR pR a = false)) :
    jointPublicQueries releaseL p sL pastL <+:
      jointPublicQueries releaseR p sR pastR ∨
    jointPublicQueries releaseR p sR pastR <+:
      jointPublicQueries releaseL p sL pastL := by
  induction ordOnly generalizing sL sR pastL pastR with
  | done _ => exact Or.inl (List.prefix_refl [])
  | @ask role a next ord _ ih =>
      by_cases hitL : hidden releaseL pastL sL role a = true
      · exact ordinary_prefix_of_left_hit releaseL releaseR role a ord
          sL sR pastL pastR next next hitL
      · by_cases hitR : hidden releaseR pastR sR role a = true
        · rcases ordinary_prefix_of_left_hit releaseR releaseL role a ord
            sR sL pastR pastL next next hitR with rl | lr
          · exact Or.inr rl
          · exact Or.inl lr
        · have noHitL : hidden releaseL pastL sL role a = false := Bool.eq_false_iff.mpr hitL
          have noHitR : hidden releaseR pastR sR role a = false := Bool.eq_false_iff.mpr hitR
          have ⟨uL', uR'⟩ := unreleased sL sR pastL pastR inv
          have away : a ∉ forbidden :=
            inv.outside_of_no_hidden releaseL releaseR uL' uR' role ord a noHitL noHitR
          have noReuseL : prequeryReuse pastL role a = false := by simp [prequeryReuse, ord]
          have noReuseR : prequeryReuse pastR role a = false := by simp [prequeryReuse, ord]
          rcases inv.ordinary_step role ord a away with
              ⟨noneL, noneR⟩ | ⟨d, nextL, nextR, ansL, ansR, nextInv⟩
          · simp [jointPublicQueries, noHitL, noHitR, noReuseL, noReuseR, noneL, noneR]
          · simp only [jointPublicQueries, noHitL, noHitR, noReuseL, noReuseR,
              Bool.false_eq_true, ite_false, ansL, ansR, ord, ite_true]
            rcases ih d nextInv with lr | rl
            · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, lr⟩)
            · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, rl⟩)

/-- Whole-interaction public-query prefix comparability from any `DrawSignInv`
    state, given that every admitted signing call before a stop is `DrawCoupled`
    with equal responses and `forbidden` remains unreleased at ordinary steps. -/
theorem DrawSignInv.interact_public_prefix
    {a₀ : Bytes} {dL dR : Digest}
    (kL kR : StatefulSecretKey)
    (samePk : kL.publicKey = kR.publicKey)
    (sameLayout : kL.layout = kR.layout)
    (b : Budget) (fuel : Nat) (t : Transcript) (prog : Program)
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : DrawSignInv a₀ dL dR forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure)
    (unreleased : ∀ (f' : List Bytes) (p' : List (Bytes × Bytes))
      (uL uR : Table) (pL pR : Trace),
      DrawSignInv a₀ dL dR f' p' uL uR pL pR →
      (∀ a ∈ f', releaseL pL a = false) ∧ (∀ a ∈ f', releaseR pR a = false))
    (signCoupled : ∀ (req : Request) (counter : Option UInt64)
      (f' : List Bytes) (p' : List (Bytes × Bytes))
      (uL uR : Table) (pL pR : Trace),
      DrawSignInv a₀ dL dR f' p' uL uR pL pR →
      DrawCoupled a₀ dL dR releaseL releaseR Eq f' p'
        (Oracle.sign (query .signing) req.message req.context kL counter req.randomness)
        (Oracle.sign (query .signing) req.message req.context kR counter req.randomness)
        uL uR pL pR) :
    jointPublicQueries releaseL (interact kL b fuel t prog) sL pastL <+:
      jointPublicQueries releaseR (interact kR b fuel t prog) sR pastR ∨
    jointPublicQueries releaseR (interact kR b fuel t prog) sR pastR <+:
      jointPublicQueries releaseL (interact kL b fuel t prog) sL pastL := by
  induction fuel generalizing t prog forbidden pairs sL sR pastL pastR with
  | zero =>
      exact Or.inl (List.prefix_refl [])
  | succ n ih =>
      cases prog with
      | finish x =>
          have hord : OrdOnly (interact kL b (n + 1) t (.finish x)) := by
            simp only [interact]
            exact (ordOnly_verify x.message x.signature x.context kL.publicKey.bytes).bind
              (fun _ => .done _)
          have heq : interact kR b (n + 1) t (.finish x) =
              interact kL b (n + 1) t (.finish x) := by
            simp only [interact, samePk]
          rw [heq]
          exact inv.ordOnly_public_prefix_step hord releaseL releaseR
            (fun uL uR pL pR inv' => unreleased forbidden pairs uL uR pL pR inv')
      | hash bs next =>
          let used := t.direct + Cost.blocks bs.length
          by_cases over : used > b.hash
          · simp only [interact, used, over, ↓reduceIte]
            exact Or.inl (List.prefix_refl _)
          · simp only [interact, used, over, ↓reduceIte]
            by_cases hitL : hidden releaseL pastL sL .direct bs = true
            · exact ordinary_prefix_of_left_hit releaseL releaseR .direct bs rfl
                sL sR pastL pastR _ _ hitL
            · by_cases hitR : hidden releaseR pastR sR .direct bs = true
              · rcases ordinary_prefix_of_left_hit releaseR releaseL .direct bs rfl
                  sR sL pastR pastL _ _ hitR with rl | lr
                · exact Or.inr rl
                · exact Or.inl lr
              · have noHitL : hidden releaseL pastL sL .direct bs = false := Bool.eq_false_iff.mpr hitL
                have noHitR : hidden releaseR pastR sR .direct bs = false := Bool.eq_false_iff.mpr hitR
                have ⟨uL', uR'⟩ := unreleased forbidden pairs sL sR pastL pastR inv
                have away : bs ∉ forbidden :=
                  inv.outside_of_no_hidden releaseL releaseR uL' uR' .direct rfl bs noHitL noHitR
                have noReuseL : prequeryReuse pastL .direct bs = false := by simp [prequeryReuse, ordinary]
                have noReuseR : prequeryReuse pastR .direct bs = false := by simp [prequeryReuse, ordinary]
                rcases inv.ordinary_step .direct rfl bs away with
                    ⟨noneL, noneR⟩ | ⟨d, nextL, nextR, ansL, ansR, nextInv⟩
                · simp [query, Bind.bind, Query.bind, jointPublicQueries, noHitL, noHitR,
                    noReuseL, noReuseR, noneL, noneR]
                · simp only [query, Bind.bind, Query.bind, jointPublicQueries, noHitL, noHitR,
                    noReuseL, noReuseR, Bool.false_eq_true, ite_false, ansL, ansR, ordinary, ite_true]
                  rcases ih {t with direct := used} (next d) nextInv with lr | rl
                  · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, lr⟩)
                  · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, rl⟩)
      | sign req next =>
          let res := if req.reserve then Wallet.reserve kL.layout t.wallet else (t.wallet, none)
          let sf := t.stateful + res.2.isSome.toNat
          let sl := t.stateless + res.2.isNone.toNat
          by_cases over : sf > b.stateful || sl > b.stateless
          · simp only [interact, ← sameLayout, res, sf, sl, over, ↓reduceIte]
            exact Or.inl (List.prefix_refl _)
          · simp only [interact, ← sameLayout, res, sf, sl, over, Bool.false_eq_true, ite_false]
            let pL := Oracle.sign (query .signing) req.message req.context kL (res.2.map (·.counter)) req.randomness
            let pR := Oracle.sign (query .signing) req.message req.context kR (res.2.map (·.counter)) req.randomness
            let updated : Except Error Bytes → Transcript := fun answer =>
              let issued := match answer with
                | .error _ => t.issued
                | .ok sig => ⟨req.context, req.message, sig⟩ :: t.issued
              ⟨issued, res.1, sf, sl, t.direct⟩
            have hfirst := signCoupled req (res.2.map (·.counter)) forbidden pairs sL sR pastL pastR inv
            exact DrawCoupled.priv_bind_public_prefix
              (privOnly_sign req.message req.context kL _ req.randomness)
              (privOnly_sign req.message req.context kR _ req.randomness)
              hfirst
              (fun ans => interact kL b n (updated ans) (next ans))
              (fun ans => interact kR b n (updated ans) (next ans))
              (fun ans f' p' uL uR npL npR nextInv => ih (updated ans) (next ans) nextInv)

end Shrincs.Security.ROM.FirstHidden
