import Proofs.SeedStatelessSwap

namespace Shrincs.Security.ROM.FirstHidden
open Shared

set_option maxHeartbeats 1000000

/-- The combined signing API preserves its result under private seed swaps,
    for a depth-eight layout and a nonzero public seed. -/
theorem Query.SwapRel.sign
    (kL kR : StatefulSecretKey) (msg ctx : Bytes)
    (counter : Option UInt64) (rand : Option Node)
    (samePk : kL.publicKey = kR.publicKey)
    (sameLayout : kL.layout = kR.layout)
    (depth : kL.layout.depth ≤ 8)
    (nonzero : kL.publicKey.seed.val ≠ List.replicate 16 0) :
    SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
      (Oracle.sign (query .signing) msg ctx kL counter rand)
      (Oracle.sign (query .signing) msg ctx kR counter rand) := by
  have sameSelect :
      counter.bind (fun q => kL.layout.select q.toNat) =
      counter.bind (fun q => kR.layout.select q.toNat) := by
    rw [sameLayout]
  by_cases longCtx : ctx.length > 255
  · simp [Oracle.sign,longCtx]
    exact .done _ _ rfl
  simp only [Oracle.sign,longCtx,ite_false]
  cases selected : counter.bind (fun q => kL.layout.select q.toNat) with
  | some loc =>
      have chosen : ∃ q : UInt64, kL.layout.select q.toNat = some loc := by
        cases counter with
        | none => simp at selected
        | some q => exact ⟨q,by simpa using selected⟩
      obtain ⟨q,chosen⟩ := chosen
      rw [← sameSelect,selected]
      cases frame : boundMessage ctx kL.publicKey.slRoot msg with
      | error e =>
          simp [← samePk,frame]
          exact .done _ _ rfl
      | ok framed =>
          simp [← samePk,frame]
          exact Query.SwapRel.sfSign kL kR loc framed samePk sameLayout
            nonzero
            (selected_height_ne_secret_pads kL.layout depth q.toNat loc chosen).1
            (selected_height_ne_secret_pads kL.layout depth q.toNat loc chosen).2.1
            (selected_height_ne_secret_pads kL.layout depth q.toNat loc chosen).2.2.1
            (selected_height_ne_secret_pads kL.layout depth q.toNat loc chosen).2.2.2
  | none =>
      rw [← sameSelect,selected]
      cases frame : boundMessage ctx kL.publicKey.sfRoot msg with
      | error e =>
          simp [← samePk,frame]
          exact .done _ _ rfl
      | ok framed =>
          obtain ⟨framing,length⟩ := boundMessage_ok_shape ctx msg
            kL.publicKey.sfRoot framed frame
          simp [← samePk,frame]
          exact (Query.SwapRel.slSign kL kR framed rand samePk length
            framing nonzero).map Except.ok

theorem Query.SwapRel.sign_pair
    (kL kR : StatefulSecretKey) (msg ctx : Bytes)
    (counter : Option UInt64) (rand : Option Node)
    (samePk : kL.publicKey = kR.publicKey)
    (sameLayout : kL.layout = kR.layout)
    (depth : kL.layout.depth ≤ 8)
    (nonzero : kL.publicKey.seed.val ≠ List.replicate 16 0) :
    SwapRel (swapSecret kR.skSeed kR.skPrf) Eq
      (Oracle.sign (query .signing) msg ctx kL counter rand)
      (Oracle.sign (query .signing) msg ctx kR counter rand) ∧
    SwapRel (swapSecret kL.skSeed kL.skPrf) Eq
      (Oracle.sign (query .signing) msg ctx kR counter rand)
      (Oracle.sign (query .signing) msg ctx kL counter rand) := by
  constructor
  · exact Query.SwapRel.sign kL kR msg ctx counter rand
      samePk sameLayout depth nonzero
  · exact Query.SwapRel.sign kR kL msg ctx counter rand
      samePk.symm sameLayout.symm (sameLayout ▸ depth) (samePk ▸ nonzero)

/-- Actual top-level signing under the paired memoized oracle tables.
    This handles both stateful and stateless dispatch, including errors. -/
theorem SeedSignInv.sign_coupled
    (kL kR : StatefulSecretKey) (msg ctx : Bytes)
    (counter : Option UInt64) (rand : Option Node)
    (samePk : kL.publicKey = kR.publicKey)
    (sameLayout : kL.layout = kR.layout)
    (depth : kL.layout.depth ≤ 8)
    (nonzero : kL.publicKey.seed.val ≠ List.replicate 16 0)
    {forbidden : List Bytes} {pairs : List (Bytes × Bytes)}
    {sL sR : Table} {pastL pastR : Trace}
    (inv : SeedSignInv kL.skSeed kR.skSeed kL.skPrf kR.skPrf
      forbidden pairs sL sR pastL pastR)
    (releaseL releaseR : Disclosure) :
    SeedPrivateCoupled kL.skSeed kR.skSeed kL.skPrf kR.skPrf
      releaseL releaseR forbidden pairs
      (Oracle.sign (query .signing) msg ctx kL counter rand)
      (Oracle.sign (query .signing) msg ctx kR counter rand)
      sL sR pastL pastR := by
  obtain ⟨forward,backward⟩ := Query.SwapRel.sign_pair
    kL kR msg ctx counter rand samePk sameLayout depth nonzero
  exact inv.private_program forward backward
    (privOnly_sign msg ctx kL counter rand) releaseL releaseR

end Shrincs.Security.ROM.FirstHidden
