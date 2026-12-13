import Proofs.OriginAdaptiveSegments
import Proofs.DisclosureSchedule
import Proofs.TargetOrigins

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

/-- The precise signer call behind a scheduled successful response, retained
    together with its actual audited hash-input segment. -/
def SignedSegment [HashSemantics] (k : StatefulSecretKey)
    (z : Triple) (segment : Trace × Trace) : Prop :=
  ∃ counter rand,
    Shrincs.sign z.message z.context k.bytes counter rand =
      .ok z.signature ∧
    segment.2 = (Oracle.sign (query .signing) z.message z.context k
      counter rand |>.audit evalHash).2

/-- Each successful schedule response has a corresponding admitted signer
    segment, including after earlier failed requests and ordinary queries. -/
theorem responses_signed_segment [HashSemantics]
    (k : StatefulSecretKey) (b : Budget) :
    ∀ fuel (t : Transcript) (program : Program) (past : Trace)
      (event : Nat × Reply) (z : Triple),
      event ∈ responses k b fuel t program past.length →
      signed event = some z →
      ∃ segment ∈ signSegments k b evalHash fuel t program past,
        SignedSegment k z segment := by
  intro fuel
  induction fuel with
  | zero =>
      intro t program past event z member _
      simp [responses] at member
  | succ fuel ih =>
      intro t program past event z member signedZ
      cases program with
      | finish candidate =>
          simp [responses] at member
      | hash a next =>
          let used := t.direct + Cost.blocks a.length
          by_cases over : used > b.hash
          · have denied : ¬ used ≤ b.hash := by omega
            simp [responses,used,denied] at member
          · have admitted : used ≤ b.hash := by omega
            simp [responses,used,admitted] at member
            rcases member with head | rest
            · subst event
              simp [signed] at signedZ
            · let row : Entry := ⟨.direct,a,evalHash a⟩
              have tail := ih {t with direct := used} (next (evalHash a))
                (past ++ [row]) event z
              have clock : (past ++ [row]).length = past.length+1 := by simp
              obtain ⟨segment,segmentMem,source⟩ := tail (by simpa [clock] using rest) signedZ
              refine ⟨segment,?_,source⟩
              simpa [signSegments,used,over,row] using segmentMem
      | sign req next =>
          let res := if req.reserve then Wallet.reserve k.layout t.wallet else
            (t.wallet,none)
          let sf := t.stateful + res.2.isSome.toNat
          let sl := t.stateless + res.2.isNone.toNat
          let counter := res.2.map (·.counter)
          let signer := Oracle.sign (query .signing) req.message req.context k
            counter req.randomness
          let result := Shrincs.sign req.message req.context k.bytes
            counter req.randomness
          let now := past.length + (signer.audit evalHash).2.length
          let issued := match result with
            | .error _ => t.issued
            | .ok sig => ⟨req.context,req.message,sig⟩ :: t.issued
          let nextT : Transcript :=
            {t with wallet := res.1, issued, stateful := sf, stateless := sl}
          by_cases over : sf > b.stateful ∨ sl > b.stateless
          · simp [responses,res,sf,sl,over] at member
          · have readEq : signer.read evalHash = result := by
              simp only [signer,result,Shared.read_sign,Oracle.sign_sha256]
            have noSf : ¬ sf > b.stateful := by omega
            have noSl : ¬ sl > b.stateless := by omega
            simp only [responses] at member
            simp [res, sf, sl, noSf, noSl] at member
            rcases member with head | rest
            · subst event
              change signed (now, .sign req.context req.message result) = some z at signedZ
              cases hresult : result with
              | error err => simp [signed, hresult] at signedZ
              | ok sig =>
                  have triple : z = ⟨req.context,req.message,sig⟩ := by
                    simpa [signed, hresult] using signedZ.symm
                  subst z
                  refine ⟨(past,(signer.audit evalHash).2),?_,counter,
                    req.randomness,?_,rfl⟩
                  · simp [signSegments,res,sf,sl,over,signer,readEq,result,counter]
                  · simpa only [result] using hresult
            · have clock : (past ++ (signer.audit evalHash).2).length = now := by
                simp [now]
              have rest' : event ∈ responses k b fuel nextT (next result) now := by
                change event ∈ responses k b fuel nextT (next result) now at rest
                exact rest
              obtain ⟨segment,segmentMem,source⟩ := ih nextT
                (next result) (past ++ (signer.audit evalHash).2)
                event z (by simpa [clock] using rest') signedZ
              refine ⟨segment,?_,source⟩
              simp only [signSegments]
              simp [res,sf,sl,noSf,noSl,readEq,signer,result,counter]
              exact Or.inr segmentMem

end Shrincs.Security.ROM.FirstHidden

namespace Shrincs.Security.ROM.FirstHidden

open Shared Replay
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- A successful scheduled response comes from a signer segment embedded in
    the actual sampled game trace, using the final table's oracle semantics. -/
theorem sampled_scheduled_signed_segment
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ = some (out,tr,last))
    {event : Nat × Reply} {z : Triple}
    (member : event ∈ @bitcoinSchedule (world last) n l b A e r)
    (signedZ : signed event = some z) :
    letI : HashSemantics := world last
    ∃ segment : Trace × Trace,
      SignedSegment (keyFromTape l e) z segment ∧
      (∃ rows : List (OriginExpr × Entry),
        rows.map Prod.snd = segment.2 ∧
        SelectedRows (keyFromTape l e) segment.1 rows) ∧
      ∃ suffix, tr = segment.1 ++ segment.2 ++ suffix := by
  letI : HashSemantics := world last
  obtain ⟨key,keyTrace,afterKey,interTrace,afterInter,result,finalTrace,
    genRun,interRun,finishRun,traceEq,_,_⟩ := sampled_game_sign_segments run
  have agreed (row : Entry) (rowMem : row ∈ interTrace) :
      evalHash row.input = row.output := by
    have inFull : row ∈ tr := by
      rw [traceEq]
      exact List.mem_append_left _
        (List.mem_append_right _ rowMem)
    change (last.answers.lookup row.input).getD _ = row.output
    rw [(sample_lookup run).1 row inFull]
    rfl
  have interAudit :
      (interact key b (b.stateful+b.stateless+b.hash+1) {}
        (A r key.publicKey.bytes)).audit evalHash = (result,interTrace) :=
    audit_of_sample interRun evalHash agreed
  have genAgreed (row : Entry) (rowMem : row ∈ keyTrace) :
      evalHash row.input = row.output := by
    have inFull : row ∈ tr := by
      rw [traceEq]
      exact List.mem_append_left _ (List.mem_append_left _ rowMem)
    change (last.answers.lookup row.input).getD _ = row.output
    rw [(sample_lookup run).1 row inFull]
    rfl
  have genAudit : (keyProgram l e).audit evalHash = (key,keyTrace) := by
    exact audit_of_sample genRun evalHash genAgreed
  have keyEq : key = keyFromTape l e := by
    have h := congrArg Prod.fst genAudit
    rw [audit_read,keyProgram_read] at h
    simpa only [] using h.symm
  subst key
  have scheduleClock :
      ((Oracle.generateKey (query .keygen)
        (keyFromTape l e).skSeed (keyFromTape l e).skPrf
        (keyFromTape l e).publicKey.seed l).audit evalHash).2.length =
        keyTrace.length := by
    change ((keyProgram l e).audit evalHash).2.length = keyTrace.length
    rw [genAudit]
  have scheduleMem : event ∈ responses (keyFromTape l e) b
      (b.stateful+b.stateless+b.hash+1) {}
      (A r (keyFromTape l e).publicKey.bytes) keyTrace.length := by
    change event ∈ responses (keyFromTape l e) b
      (b.stateful+b.stateless+b.hash+1) {}
      (A r (keyFromTape l e).publicKey.bytes)
      ((Oracle.generateKey (query .keygen)
        (keyFromTape l e).skSeed (keyFromTape l e).skPrf
        (keyFromTape l e).publicKey.seed l).audit evalHash).2.length at member
    rw [scheduleClock] at member
    exact member
  obtain ⟨segment,segmentMem,source⟩ :=
    responses_signed_segment (keyFromTape l e) b
      (b.stateful+b.stateless+b.hash+1) {}
      (A r (keyFromTape l e).publicKey.bytes) keyTrace event z
      scheduleMem signedZ
  have projected := selected_sign_segments_project
    (keyFromTape l e) b evalHash
    (b.stateful+b.stateless+b.hash+1) {}
    (A r (keyFromTape l e).publicKey.bytes) keyTrace
  have inSelectedMap : segment ∈
      (selectedSignSegments (keyFromTape l e) b evalHash
        (b.stateful+b.stateless+b.hash+1) {}
        (A r (keyFromTape l e).publicKey.bytes) keyTrace).map
          (fun s => (s.1,s.2.map Prod.snd)) := by
    rw [projected]
    exact segmentMem
  obtain ⟨selected,selectedMem,selectedEq⟩ := List.mem_map.mp inSelectedMap
  have beforeEq : selected.1 = segment.1 := congrArg Prod.fst selectedEq
  have rowsEq : selected.2.map Prod.snd = segment.2 := congrArg Prod.snd selectedEq
  have selectedSource := all_selected_sign_segments_sound
    (keyFromTape l e) b evalHash
    (b.stateful+b.stateless+b.hash+1) {}
    (A r (keyFromTape l e).publicKey.bytes) keyTrace
    selected selectedMem
  refine ⟨segment,source,⟨selected.2,rowsEq,?_⟩,?_⟩
  · simpa only [beforeEq] using selectedSource
  obtain ⟨suffix,embedded⟩ := all_game_sign_segments_embedded
    (keyFromTape l e) b evalHash
    (b.stateful+b.stateless+b.hash+1) {}
    (A r (keyFromTape l e).publicKey.bytes) keyTrace segment segmentMem
  rw [interAudit] at embedded
  refine ⟨suffix ++ finalTrace,?_⟩
  rw [traceEq]
  simpa [List.append_assoc] using
    congrArg (fun xs => xs ++ finalTrace) embedded

end Shrincs.Security.ROM.FirstHidden
