import Proofs.GraphSource

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096

/-- Signing slices of the adaptive interaction at a completed hash table.
    Each stored prefix includes key generation and all earlier public calls. -/
def signSegments (k : StatefulSecretKey) (b : Budget) (H : Bytes → Digest) :
    Nat → Transcript → Program → Trace → List (Trace × Trace)
  | 0, _, _, _ => []
  | _+1, _, .finish _, _ => []
  | n+1, t, .hash bs next, past =>
    let used := t.direct + Cost.blocks bs.length
    if used > b.hash then [] else
      signSegments k b H n {t with direct := used}
        (next (H bs)) (past ++ [⟨.direct,bs,H bs⟩])
  | n+1, t, .sign req next, past =>
    let res := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)
    let sf := t.stateful + res.2.isSome.toNat
    let sl := t.stateless + res.2.isNone.toNat
    if sf > b.stateful ∨ sl > b.stateless then [] else
      let signer := Oracle.sign (query .signing) req.message req.context k
        (res.2.map (·.counter)) req.randomness
      let answer := signer.read H
      let issued := match answer with
        | .error _ => t.issued
        | .ok sig => ⟨req.context,req.message,sig⟩ :: t.issued
      (past,(signer.audit H).2) ::
        signSegments k b H n
          {t with wallet := res.1, issued, stateful := sf, stateless := sl}
          (next answer) (past ++ (signer.audit H).2)

theorem all_game_sign_segments_sourced (k : StatefulSecretKey)
    (b : Budget) (H : Bytes → Digest) :
    ∀ fuel t program past, ∀ segment ∈ signSegments k b H fuel t program past,
      TraceSourced k segment.1 segment.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro t program past segment mem
    simp [signSegments] at mem
  | succ fuel ih =>
    intro t program past segment mem
    cases program with
    | finish candidate => simp [signSegments] at mem
    | hash bs next =>
      by_cases over : t.direct + Cost.blocks bs.length > b.hash
      · simp [signSegments,over] at mem
      · simp only [signSegments,over,ite_false] at mem
        exact ih _ _ _ segment mem
    | sign req next =>
      let res := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)
      let sf := t.stateful + res.2.isSome.toNat
      let sl := t.stateless + res.2.isNone.toNat
      let signer := Oracle.sign (query .signing) req.message req.context k
        (res.2.map (·.counter)) req.randomness
      let answer := signer.read H
      let issued := match answer with
        | .error _ => t.issued
        | .ok sig => ⟨req.context,req.message,sig⟩ :: t.issued
      let nextT : Transcript :=
        {t with wallet := res.1, issued, stateful := sf, stateless := sl}
      change segment ∈ (if sf > b.stateful ∨ sl > b.stateless then [] else
        (past,(signer.audit H).2) ::
          signSegments k b H fuel nextT (next answer)
            (past ++ (signer.audit H).2)) at mem
      by_cases over : sf > b.stateful ∨ sl > b.stateless
      · simp [over] at mem
      · simp only [over,ite_false,List.mem_cons] at mem
        rcases mem with first | rest
        · subst segment
          exact sign_dispatch_sourced k past H .signing req.message
            req.context (res.2.map (·.counter)) req.randomness
        · exact ih _ _ _ segment rest

theorem all_game_sign_segments_embedded (k : StatefulSecretKey)
    (b : Budget) (H : Bytes → Digest) :
    ∀ fuel t program past, ∀ segment ∈ signSegments k b H fuel t program past,
      ∃ suffix,
        past ++ ((interact k b fuel t program).audit H).2 =
          segment.1 ++ segment.2 ++ suffix := by
  intro fuel
  induction fuel with
  | zero =>
    intro t program past segment mem
    simp [signSegments] at mem
  | succ fuel ih =>
    intro t program past segment mem
    cases program with
    | finish candidate => simp [signSegments] at mem
    | hash bs next =>
      let used := t.direct + Cost.blocks bs.length
      by_cases over : used > b.hash
      · simp [signSegments,used,over] at mem
      · let entry : Entry := ⟨.direct,bs,H bs⟩
        let tail := interact k b fuel {t with direct := used} (next (H bs))
        have shape : interact k b (fuel+1) t (.hash bs next) =
            (query .direct bs >>= fun d =>
              interact k b fuel {t with direct := used} (next d)) := by
          simp [interact,used,over]
        have traceEq : ((interact k b (fuel+1) t (.hash bs next)).audit H).2 =
            [entry] ++ (tail.audit H).2 := by
          rw [shape,Replay.audit_bind]
          rfl
        have tailMem : segment ∈ signSegments k b H fuel
            {t with direct := used} (next (H bs)) (past ++ [entry]) := by
          simpa [signSegments,used,over,entry] using mem
        obtain ⟨suffix,embedded⟩ := ih _ _ _ segment tailMem
        refine ⟨suffix,?_⟩
        rw [traceEq]
        simpa [List.append_assoc] using embedded
    | sign req next =>
      let res := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)
      let sf := t.stateful + res.2.isSome.toNat
      let sl := t.stateless + res.2.isNone.toNat
      let signer := Oracle.sign (query .signing) req.message req.context k
        (res.2.map (·.counter)) req.randomness
      let answer := signer.read H
      let issued := match answer with
        | .error _ => t.issued
        | .ok sig => ⟨req.context,req.message,sig⟩ :: t.issued
      let nextT : Transcript :=
        {t with wallet := res.1, issued, stateful := sf, stateless := sl}
      let tail := interact k b fuel nextT (next answer)
      change segment ∈ (if sf > b.stateful ∨ sl > b.stateless then [] else
        (past,(signer.audit H).2) ::
          signSegments k b H fuel nextT (next answer)
            (past ++ (signer.audit H).2)) at mem
      by_cases over : sf > b.stateful ∨ sl > b.stateless
      · simp [over] at mem
      · have shape := interact_sign_branch_shape k b fuel t req next over
        have traceEq : ((interact k b (fuel+1) t (.sign req next)).audit H).2 =
            (signer.audit H).2 ++ (tail.audit H).2 := by
          rw [shape]
          exact Replay.audit_bind H signer _
        simp only [over,ite_false,List.mem_cons] at mem
        rcases mem with first | rest
        · subst segment
          refine ⟨(tail.audit H).2,?_⟩
          rw [traceEq]
          simp [List.append_assoc]
        · obtain ⟨suffix,embedded⟩ := ih _ _ _ segment rest
          refine ⟨suffix,?_⟩
          rw [traceEq]
          simpa [List.append_assoc] using embedded

/-- Every admitted signing slice in a sampled adaptive interaction is sourced
    and occurs in its actual sampled trace, with its earlier calls as prefix. -/
theorem sampled_all_game_sign_segments {k : StatefulSecretKey}
    {b : Budget} {fuel : Nat} {t : Transcript} {program : Program}
    {start last : Table}
    {out : Option (Transcript × Triple × Bool)} {tr : Trace}
    (run : (interact k b fuel t program).sample start = some (out,tr,last))
    (past : Trace) :
    ∀ segment ∈ signSegments k b (world last).digest fuel t program past,
      TraceSourced k segment.1 segment.2 ∧
        ∃ suffix, past ++ tr = segment.1 ++ segment.2 ++ suffix := by
  intro segment mem
  constructor
  · exact all_game_sign_segments_sourced k b (world last).digest
      fuel t program past segment mem
  · obtain ⟨suffix,embedded⟩ :=
      all_game_sign_segments_embedded k b (world last).digest
        fuel t program past segment mem
    rw [sampled_audit run] at embedded
    exact ⟨suffix,embedded⟩

end Shrincs.Security.ROM.FirstHidden
