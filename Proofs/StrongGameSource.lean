import Proofs.StrongSignDispatch
import Proofs.AllGameSignSegments

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

theorem all_game_sign_segments_active (k : StatefulSecretKey)
    (b : Budget) (H : Bytes → Digest) :
    ∀ fuel t program past, ∀ segment ∈ signSegments k b H fuel t program past,
      ActiveTraceSourced k segment.1 segment.2 := by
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
          exact active_sign_dispatch k past H .signing req.message
            req.context (res.2.map (·.counter)) req.randomness
        · exact ih _ _ _ segment rest

theorem sampled_all_game_sign_segments_active
    {k : StatefulSecretKey} {b : Budget} {fuel : Nat}
    {t : Transcript} {program : Program} {start last : Table}
    {out : Option (Transcript × Triple × Bool)} {tr : Trace}
    (run : (interact k b fuel t program).sample start = some (out,tr,last))
    (past : Trace) :
    ∀ segment ∈ signSegments k b (world last).digest fuel t program past,
      ActiveTraceSourced k segment.1 segment.2 ∧
        ∃ suffix, past ++ tr = segment.1 ++ segment.2 ++ suffix := by
  intro segment mem
  constructor
  · exact all_game_sign_segments_active k b (world last).digest
      fuel t program past segment mem
  · obtain ⟨suffix,embedded⟩ :=
      all_game_sign_segments_embedded k b (world last).digest
        fuel t program past segment mem
    rw [sampled_audit run] at embedded
    exact ⟨suffix,embedded⟩

theorem sampled_game_active_sign_segments
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last)) :
    let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
    let gen := Oracle.generateKey (query .keygen)
      (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
    ∃ key keyTrace afterKey interTrace afterInter result finalTrace,
      gen.sample ⟨[],ds⟩ = some (key,keyTrace,afterKey) ∧
      (interact key b (b.stateful+b.stateless+b.hash+1) {}
        (A r key.publicKey.bytes)).sample afterKey =
        some (result,interTrace,afterInter) ∧
      (finish key.publicKey result).sample afterInter =
        some (out,finalTrace,last) ∧
      tr = keyTrace ++ interTrace ++ finalTrace ∧
      ActiveTraceSourced key [] keyTrace ∧
      ∀ segment ∈ signSegments key b (world afterInter).digest
          (b.stateful+b.stateless+b.hash+1) {}
          (A r key.publicKey.bytes) keyTrace,
        ActiveTraceSourced key segment.1 segment.2 ∧
          ∃ suffix, tr = segment.1 ++ segment.2 ++ suffix := by
  obtain ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    genRun,interRun,finishRun,traceEq,_,_⟩ := sampled_game_sign_segments run
  refine ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    genRun,interRun,finishRun,traceEq,
    sampled_active_pinned_keygen genRun,?_⟩
  intro segment mem
  obtain ⟨source,suffix,embedded⟩ :=
    sampled_all_game_sign_segments_active interRun keyTrace segment mem
  refine ⟨source,⟨suffix ++ finalTrace,?_⟩⟩
  rw [traceEq]
  simpa [List.append_assoc] using
    congrArg (fun xs => xs ++ finalTrace) embedded

end Shrincs.Security.ROM.FirstHidden
