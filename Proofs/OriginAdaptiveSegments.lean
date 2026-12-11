import Proofs.OriginSignSelected
import Proofs.AllGameSignSegments
import Proofs.GameAllSource
import Proofs.OriginKeygenReturned

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512
attribute [local irreducible] keygenAtHeightOriginQuery

/-- Each admitted adaptive signing slice paired with its pre-call prefix and
    the source expressions chosen by the actual sign constructor. -/
def selectedSignSegments (k : StatefulSecretKey) (b : Budget)
    (H : Bytes → Digest) : Nat → Transcript → Program → Trace →
    List (Trace × List (OriginExpr × Entry))
  | 0, _, _, _ => []
  | _+1, _, .finish _, _ => []
  | n+1, t, .hash bs next, past =>
    let used := t.direct + Cost.blocks bs.length
    if used > b.hash then [] else
      selectedSignSegments k b H n {t with direct := used}
        (next (H bs)) (past ++ [⟨.direct,bs,H bs⟩])
  | n+1, t, .sign req next, past =>
    let res := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)
    let sf := t.stateful + res.2.isSome.toNat
    let sl := t.stateless + res.2.isNone.toNat
    if sf > b.stateful ∨ sl > b.stateless then [] else
      let signer := Oracle.sign (query .signing) req.message req.context k
        (res.2.map (·.counter)) req.randomness
      let selected := (signOriginQuery .signing k past req.message req.context
        (res.2.map (·.counter)) req.randomness).selectedAudit k past H
      let answer := signer.read H
      let issued := match answer with
        | .error _ => t.issued
        | .ok sig => ⟨req.context,req.message,sig⟩ :: t.issued
      (past,selected.2) ::
        selectedSignSegments k b H n
          {t with wallet := res.1, issued, stateful := sf, stateless := sl}
          (next answer) (past ++ (signer.audit H).2)

/-- Every annotation in an admitted adaptive signing call was selected before
    the corresponding hash reply and is valid against its actual prefix. -/
theorem all_selected_sign_segments_sound (k : StatefulSecretKey)
    (b : Budget) (H : Bytes → Digest) :
    ∀ fuel t program past,
      ∀ segment ∈ selectedSignSegments k b H fuel t program past,
        SelectedRows k segment.1 segment.2 := by
  intro fuel
  induction fuel with
  | zero =>
      intro t program past segment mem
      simp [selectedSignSegments] at mem
  | succ fuel ih =>
      intro t program past segment mem
      cases program with
      | finish candidate => simp [selectedSignSegments] at mem
      | hash bs next =>
          by_cases over : t.direct + Cost.blocks bs.length > b.hash
          · simp [selectedSignSegments,over] at mem
          · simp only [selectedSignSegments,over,ite_false] at mem
            exact ih _ _ _ segment mem
      | sign req next =>
          let res := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)
          let sf := t.stateful + res.2.isSome.toNat
          let sl := t.stateless + res.2.isNone.toNat
          let signer := Oracle.sign (query .signing) req.message req.context k
            (res.2.map (·.counter)) req.randomness
          let selected := (signOriginQuery .signing k past req.message req.context
            (res.2.map (·.counter)) req.randomness).selectedAudit k past H
          let answer := signer.read H
          let issued := match answer with
            | .error _ => t.issued
            | .ok sig => ⟨req.context,req.message,sig⟩ :: t.issued
          let nextT : Transcript :=
            {t with wallet := res.1, issued, stateful := sf, stateless := sl}
          change segment ∈ (if sf > b.stateful ∨ sl > b.stateless then [] else
            (past,selected.2) :: selectedSignSegments k b H fuel nextT
              (next answer) (past ++ (signer.audit H).2)) at mem
          by_cases over : sf > b.stateful ∨ sl > b.stateless
          · simp [over] at mem
          · simp only [over,ite_false,List.mem_cons] at mem
            rcases mem with first | rest
            · subst segment
              exact (sign_dispatch_selected_at .signing k past
                req.message req.context (res.2.map (·.counter))
                req.randomness H).1
            · exact ih _ _ _ segment rest

/-- Forgetting annotations gives exactly the existing adaptive signing slices. -/
theorem selected_sign_segments_project (k : StatefulSecretKey)
    (b : Budget) (H : Bytes → Digest) :
    ∀ fuel t program past,
      (selectedSignSegments k b H fuel t program past).map
        (fun segment => (segment.1,segment.2.map Prod.snd)) =
      signSegments k b H fuel t program past := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
      intro t program past
      cases program with
      | finish candidate => rfl
      | hash bs next =>
          by_cases over : t.direct + Cost.blocks bs.length > b.hash
          · simp [selectedSignSegments,signSegments,over]
          · simp [selectedSignSegments,signSegments,over,ih]
      | sign req next =>
          let res := if req.reserve then Wallet.reserve k.layout t.wallet else (t.wallet,none)
          let sf := t.stateful + res.2.isSome.toNat
          let sl := t.stateless + res.2.isNone.toNat
          let signer := Oracle.sign (query .signing) req.message req.context k
            (res.2.map (·.counter)) req.randomness
          let selected := (signOriginQuery .signing k past req.message req.context
            (res.2.map (·.counter)) req.randomness).selectedAudit k past H
          have traceEq : selected.2.map Prod.snd = (signer.audit H).2 :=
            congrArg Prod.snd ((sign_dispatch_selected_at .signing k past
              req.message req.context (res.2.map (·.counter))
              req.randomness H).2)
          let answer := signer.read H
          let issued := match answer with
            | .error _ => t.issued
            | .ok sig => ⟨req.context,req.message,sig⟩ :: t.issued
          let nextT : Transcript :=
            {t with wallet := res.1, issued, stateful := sf, stateless := sl}
          change ((if sf > b.stateful ∨ sl > b.stateless then [] else
            (past,selected.2) :: selectedSignSegments k b H fuel nextT
              (next answer) (past ++ (signer.audit H).2)).map
                (fun segment => (segment.1,segment.2.map Prod.snd))) =
            (if sf > b.stateful ∨ sl > b.stateless then [] else
              (past,(signer.audit H).2) :: signSegments k b H fuel nextT
                (next answer) (past ++ (signer.audit H).2))
          by_cases over : sf > b.stateful ∨ sl > b.stateless
          · simp [over]
          · simp only [over,ite_false,List.map_cons]
            rw [traceEq]
            congr 1
            exact ih _ _ _

theorem selected_adaptive_segments_embedded (k : StatefulSecretKey)
    (b : Budget) (H : Bytes → Digest) (fuel : Nat)
    (t : Transcript) (program : Program) (past : Trace) :
    ∀ segment ∈ selectedSignSegments k b H fuel t program past,
      SelectedRows k segment.1 segment.2 ∧
        ∃ suffix,
          past ++ ((interact k b fuel t program).audit H).2 =
            segment.1 ++ segment.2.map Prod.snd ++ suffix := by
  intro segment mem
  constructor
  · exact all_selected_sign_segments_sound k b H fuel t program past
      segment mem
  · have projected : (segment.1,segment.2.map Prod.snd) ∈
        signSegments k b H fuel t program past := by
      rw [← selected_sign_segments_project k b H fuel t program past]
      exact List.mem_map_of_mem mem
    exact all_game_sign_segments_embedded k b H fuel t program past
      (segment.1,segment.2.map Prod.snd) projected

theorem sampled_selected_adaptive_segments
    {k : StatefulSecretKey} {b : Budget} {fuel : Nat}
    {t : Transcript} {program : Program} {start last : Table}
    {out : Option (Transcript × Triple × Bool)} {tr : Trace}
    (run : (interact k b fuel t program).sample start = some (out,tr,last))
    (past : Trace) :
    ∀ segment ∈ selectedSignSegments k b (world last).digest
        fuel t program past,
      SelectedRows k segment.1 segment.2 ∧
        ∃ suffix,
          past ++ tr = segment.1 ++ segment.2.map Prod.snd ++ suffix := by
  intro segment mem
  obtain ⟨source,suffix,embedded⟩ :=
    selected_adaptive_segments_embedded k b (world last).digest
      fuel t program past segment mem
  refine ⟨source,⟨suffix,?_⟩⟩
  rw [sampled_audit run] at embedded
  exact embedded

/-- Every admitted signing slice of a sampled Bitcoin game carries actual
    constructor-selected origins and occurs in the final sampled trace. -/
theorem sampled_game_selected_sign_segments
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
      ∀ segment ∈ selectedSignSegments key b (world afterInter).digest
          (b.stateful+b.stateless+b.hash+1) {}
          (A r key.publicKey.bytes) keyTrace,
        SelectedRows key segment.1 segment.2 ∧
          ∃ suffix,
            tr = segment.1 ++ segment.2.map Prod.snd ++ suffix := by
  obtain ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    genRun,interRun,finishRun,traceEq,_,_⟩ :=
    sampled_game_sign_segments run
  refine ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    genRun,interRun,finishRun,traceEq,?_⟩
  intro segment mem
  obtain ⟨source,suffix,embedded⟩ :=
    sampled_selected_adaptive_segments interRun keyTrace segment mem
  refine ⟨source,⟨suffix ++ finalTrace,?_⟩⟩
  rw [traceEq]
  simpa [List.append_assoc] using
    congrArg (fun xs => xs ++ finalTrace) embedded

attribute [local irreducible] Oracle.generateKey

/-- The actual sampled game has selected-origin certificates for key
    generation and every admitted adaptive signing segment. -/
theorem sampled_game_all_selected
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last)) :
    let node := fun v => (⟨beBytes 16 v,beBytes_length ..⟩ : Node)
    let gen := Oracle.generateKey (query .keygen)
      (node (e.val/2^256)) (node (e.val/2^128)) (node e.val) l
    ∃ key keyTrace afterKey interTrace afterInter result finalTrace,
      ∃ keyRows : List (OriginExpr × Entry),
        gen.sample ⟨[],ds⟩ = some (key,keyTrace,afterKey) ∧
        (interact key b (b.stateful+b.stateless+b.hash+1) {}
          (A r key.publicKey.bytes)).sample afterKey =
          some (result,interTrace,afterInter) ∧
        (finish key.publicKey result).sample afterInter =
          some (out,finalTrace,last) ∧
        tr = keyTrace ++ interTrace ++ finalTrace ∧
        SelectedRows key [] keyRows ∧ keyRows.map Prod.snd = keyTrace ∧
        ∀ segment ∈ selectedSignSegments key b (world afterInter).digest
            (b.stateful+b.stateless+b.hash+1) {}
            (A r key.publicKey.bytes) keyTrace,
          SelectedRows key segment.1 segment.2 ∧
            ∃ suffix,
              tr = segment.1 ++ segment.2.map Prod.snd ++ suffix := by
  obtain ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    genRun,interRun,finishRun,traceEq,segments⟩ :=
    sampled_game_selected_sign_segments run
  obtain ⟨keyRows,keySource,keyTraceEq⟩ :=
    sampled_pinned_keygen_selected genRun
  exact ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    keyRows,genRun,interRun,finishRun,traceEq,keySource,keyTraceEq,segments⟩

end Shrincs.Security.ROM.FirstHidden
