import Proofs.FreshInspectSeparation
import Proofs.StatefulPhaseASeparation
import Proofs.BxSignCache
import Proofs.UxSelectedSignCache

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Work

private theorem hmac_pad_prefix16 (prf : Node) (pad mask : UInt8)
    (tail : Bytes) :
    (((prf.val ++ List.replicate 48 pad).map (· ^^^ mask) ++ tail).drop 16).take 16 =
      List.replicate 16 (pad ^^^ mask) := by
  simp [List.map_append,prf.property]

/-- An eligible raw operand cannot be an HMAC call made by the stateful
    signer, regardless of the message or randomizer. -/
theorem eligible_ne_stateful_hmac_inner [HashSemantics]
    {pk : StatefulPublicKey} {t : Transcript} {o : Opening}
    {a : Bytes} {y : Node} (eligible : Eligible pk t o a y)
    (prf : Node) (tail : Bytes) :
    a ≠ ((prf.val ++ List.replicate 48 255).map (· ^^^ 0x36)) ++ tail := by
  intro equal
  have zero := eligible_padded_prefix16 eligible
  rw [equal,hmac_pad_prefix16] at zero
  simp at zero

theorem eligible_ne_stateful_hmac_outer [HashSemantics]
    {pk : StatefulPublicKey} {t : Transcript} {o : Opening}
    {a : Bytes} {y : Node} (eligible : Eligible pk t o a y)
    (prf : Node) (tail : Bytes) :
    a ≠ ((prf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)) ++ tail := by
  intro equal
  have zero := eligible_padded_prefix16 eligible
  rw [equal,hmac_pad_prefix16] at zero
  simp at zero

/-- Neither of the stateful signer's two HMAC calls can produce a fresh
    eligible operand query. -/
theorem eligible_not_stateful_hmac [HashSemantics]
    {pk : StatefulPublicKey} {t : Transcript} {o : Opening}
    {a : Bytes} {y : Node} (eligible : Eligible pk t o a y)
    (prf : Node) (tail : Bytes) :
    a ∉ inputs evalHash
      (Oracle.hmac (query .signing)
        (prf.val ++ List.replicate 48 255) tail) := by
  simp only [Oracle.hmac,inputs_bind,inputs_map] 
  intro mem
  rcases List.mem_append.mp mem with inner | outer
  · exact (eligible_ne_stateful_hmac_inner eligible prf tail)
      (by simpa [inputs,query,Query.audit] using inner)
  · exact (eligible_ne_stateful_hmac_outer eligible prf _)
      (by simpa [inputs,query,Query.audit] using outer)

/-- A nonzero public seed separates the stateful message descriptor from
    the addressed raw inputs eligible for the no-hit operand event. -/
theorem eligible_not_stateful_messageHash [HashSemantics]
    {pk : StatefulPublicKey} {t : Transcript} {o : Opening}
    {a : Bytes} {y : Node} (eligible : Eligible pk t o a y)
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    (r : Node) (p : Position) (f : Bytes) :
    a ∉ inputs evalHash
      (messageHash (query .signing) r pk.seed pk.sfRoot p f) := by
  simp only [messageHash,inputs_bind]
  intro mem
  rcases List.mem_append.mp mem with inner | outer
  · exact (eligible_ne_seed_inner eligible nonzero r
      (pk.sfRoot.val ++ p.bytes ++ f))
      (by simpa [inputs,query,Query.audit,List.append_assoc] using inner)
  · let d := (query .signing
        (r.val ++ pk.seed.val ++ pk.sfRoot.val ++ p.bytes ++ f)).read evalHash
    have small : (r.val ++ pk.seed.val ++ d.val ++ p.bytes).length < 86 := by
      have len : d.val.length = 32 := d.property
      simp [r.property,pk.seed.property,len,Position.bytes,
        LeanSVM.Sha256.u64ToBeBytes]
    exact (eligible_ne_short eligible small)
      (by simpa [d,inputs,query,Query.audit,List.append_assoc] using outer)

/-- Every counter checked during grinding has the 116-byte grinding frame,
    which is incompatible with either eligible operand form. -/
theorem eligible_not_stateful_grind [HashSemantics]
    {pk : StatefulPublicKey} {t : Transcript} {o : Opening}
    {a : Bytes} {y : Node} (eligible : Eligible pk t o a y)
    (p : Position) (msg : Digest) (start fuel : Nat) :
    a ∉ inputs evalHash
      (Oracle.grind (fun j => wotsDigits <$>
        grindHash (query .signing) pk.seed p msg j) start fuel) := by
  induction fuel generalizing start with
  | zero =>
      change a ∉ ([] : List Bytes)
      simp
  | succ n ih =>
      simp only [Oracle.grind,inputs_bind]
      intro mem
      rcases List.mem_append.mp mem with head | tail
      · have raw : a = grindInput pk.seed p msg start.toUInt16 := by
          have source : inputs evalHash
              (wotsDigits <$> grindHash (query .signing)
                pk.seed p msg start.toUInt16) =
              [grindInput pk.seed p msg start.toUInt16] := by
            rfl
          rw [source] at head
          simpa using head
        have len : a.length = 116 := by
          rw [raw]
          exact grind_input_length ..
        exact eligible_not_grind_length eligible len
      · cases h : (wotsDigits <$> grindHash (query .signing)
          pk.seed p msg start.toUInt16).read evalHash with
        | none =>
            exact ih (start+1) (by simpa [h] using tail)
        | some ds =>
            simp only [h] at tail
            change a ∈ ([] : List Bytes) at tail
            cases tail

/-- The complete HMAC/message/grinding prefix of an honest stateful signer
    cannot itself be the first fresh eligible operand query. -/
theorem eligible_not_stateful_prefix [HashSemantics]
    {k : StatefulSecretKey} {t : Transcript} {o : Opening}
    {a : Bytes} {y : Node}
    (eligible : Eligible k.publicKey t o a y)
    (nonzero : k.publicKey.seed.val ≠ List.replicate 16 0)
    (loc : Location) (f : Bytes) :
    a ∉ inputs evalHash (sfSignPrefix (query .signing) k loc f) := by
  unfold sfSignPrefix
  simp only [inputs_bind]
  intro mem
  rcases List.mem_append.mp mem with hmac | rest
  · exact eligible_not_stateful_hmac eligible k.skPrf
      (k.publicKey.seed.val ++ loc.position.bytes ++ f) hmac
  rcases List.mem_append.mp rest with message | grind
  · exact eligible_not_stateful_messageHash eligible nonzero
      ((Oracle.hmac (query .signing)
        (k.skPrf.val ++ List.replicate 48 255)
        (k.publicKey.seed.val ++ loc.position.bytes ++ f)).read evalHash)
      loc.position f message
  · rcases List.mem_append.mp grind with call | pureCall
    · exact eligible_not_stateful_grind eligible loc.position
        ((messageHash (query .signing)
          ((Oracle.hmac (query .signing)
            (k.skPrf.val ++ List.replicate 48 255)
            (k.publicKey.seed.val ++ loc.position.bytes ++ f)).read evalHash)
          k.publicKey.seed k.publicKey.sfRoot loc.position f).read evalHash)
        0 65536 call
    · split at pureCall <;> cases pureCall

/-- Once shortened chains replay the generated tree, every Phase B input
    does too; opening failure only shortens the trace. -/
theorem stateful_body_inputs_subset_tree [HashSemantics]
    (k : StatefulSecretKey) (loc : Location)
    (r : Node) (c : UInt16) (ds : List Nat)
    (chainReplay : inputs evalHash
      (Oracle.chains (Oracle.sfSecret (query .signing) k loc.position)
        (Oracle.sfStep (query .signing) k.publicKey.seed loc.position)
        0 ds) ⊆
      inputs evalHash (Oracle.fxValue (query .keygen) k Fxmss.root k.layout.depth)) :
    inputs evalHash
      (sfSignBody (query .signing) k loc r c ds) ⊆
    inputs evalHash (Oracle.fxValue (query .keygen) k Fxmss.root k.layout.depth) := by
  intro a member
  unfold sfSignBody at member
  simp only [inputs_bind] at member
  rcases List.mem_append.mp member with opening | rest
  · exact (opening_reuses_tree evalHash .signing .keygen k
      loc Fxmss.root k.layout.depth) opening
  split at rest
  · simp only [inputs_bind] at rest
    rcases List.mem_append.mp rest with chain | pureCall
    · exact chainReplay chain
    · cases pureCall
  · cases rest

/-- A stateful signing trace consists of Phase A and keygen-tree replays,
    provided its successful digit vector has the usual chain-cache property. -/
theorem stateful_sign_inputs_prefix_or_tree [HashSemantics]
    (k : StatefulSecretKey) (loc : Location) (f : Bytes)
    (chainReplay : ∀ r c ds,
      (sfSignPrefix (query .signing) k loc f).read evalHash = some (r,c,ds) →
      inputs evalHash
        (Oracle.chains (Oracle.sfSecret (query .signing) k loc.position)
          (Oracle.sfStep (query .signing) k.publicKey.seed loc.position)
          0 ds) ⊆
        inputs evalHash (Oracle.fxValue (query .keygen) k Fxmss.root k.layout.depth)) :
    inputs evalHash (Oracle.sfSign (query .signing) k loc f) ⊆
      inputs evalHash (sfSignPrefix (query .signing) k loc f) ++
        inputs evalHash (Oracle.fxValue (query .keygen) k Fxmss.root k.layout.depth) := by
  intro a member
  rw [sfSign_split] at member
  simp only [inputs_bind] at member
  rcases List.mem_append.mp member with first | body
  · exact List.mem_append_left _ first
  cases h : (sfSignPrefix (query .signing) k loc f).read evalHash with
  | none =>
      simp only [h] at body
      cases body
  | some triple =>
      obtain ⟨r,c,ds⟩ := triple
      simp only [h] at body
      exact List.mem_append_right _
        (stateful_body_inputs_subset_tree k loc r c ds
          (chainReplay r c ds h) body)

/-- Every successful stateful prefix returns a valid 32-digit WOTS+C word. -/
theorem stateful_prefix_digit_facts [HashSemantics]
    (k : StatefulSecretKey) (loc : Location) (f : Bytes)
    (r : Node) (c : UInt16) (ds : List Nat)
    (result : (sfSignPrefix (query .signing) k loc f).read evalHash =
      some (r,c,ds)) :
    ds.length = 32 ∧ ∀ d ∈ ds, d ≤ 15 := by
  let rand := (Oracle.hmac (query .signing)
      (k.skPrf.val ++ List.replicate 48 255)
      (k.publicKey.seed.val ++ loc.position.bytes ++ f)).read evalHash
  let msg := (messageHash (query .signing) rand k.publicKey.seed
      k.publicKey.sfRoot loc.position f).read evalHash
  have grindResult :
      (Oracle.grind (fun j => wotsDigits <$>
        grindHash (query .signing) k.publicKey.seed loc.position msg j)
        0 65536).read evalHash = some (c,ds) := by
    simp only [sfSignPrefix,read_bind] at result
    split at result
    · cases result
    · cases result
      assumption
  apply grind_answer evalHash
    (fun j => wotsDigits <$>
      grindHash (query .signing) k.publicKey.seed loc.position msg j)
    (fun ds => ds.length = 32 ∧ ∀ d ∈ ds, d ≤ 15) _ grindResult
  intro j digits h
  have source : wotsDigits
      (truncate16 (evalHash (grindInput k.publicKey.seed loc.position msg j))) =
      some digits := by
    change wotsDigits
      (truncate16 (evalHash (grindInput k.publicKey.seed loc.position msg j))) =
      some digits at h
    exact h
  obtain ⟨length,_,bounds⟩ := WotsC.digit_facts source
  exact ⟨length,bounds⟩

/-- A first UXMSS signature can query only Phase A or rows already present
    in the key-generation FXMSS tree. -/
theorem ux_first_sign_inputs_prefix_or_tree [HashSemantics]
    (k : StatefulSecretKey) (shape : k.layout.shape = .ux)
    (depth : k.layout.depth = 8) (f : Bytes) :
    let loc := Fxmss.child Fxmss.root 1
    inputs evalHash (Oracle.sfSign (query .signing) k loc f) ⊆
      inputs evalHash (sfSignPrefix (query .signing) k loc f) ++
        inputs evalHash
          (Oracle.fxValue (query .keygen) k Fxmss.root k.layout.depth) := by
  intro loc
  apply stateful_sign_inputs_prefix_or_tree k loc f
  intro r c ds success
  obtain ⟨width,bounds⟩ := stateful_prefix_digit_facts k loc f r c ds success
  simpa only [depth] using
    ux_first_chains_reuse_tree evalHash .signing .keygen
      k shape ds width bounds

/-- All selected depth-eight UXMSS leaves, including later reservations,
    replay their shortened chains from the generated tree. -/
theorem ux_selected_sign_inputs_prefix_or_tree [HashSemantics]
    (k : StatefulSecretKey) (shape : k.layout.shape = .ux)
    (depth : k.layout.depth = 8)
    (q : Nat) (loc : Location)
    (selected : k.layout.select q = some loc) (f : Bytes) :
    inputs evalHash (Oracle.sfSign (query .signing) k loc f) ⊆
      inputs evalHash (sfSignPrefix (query .signing) k loc f) ++
        inputs evalHash
          (Oracle.fxValue (query .keygen) k Fxmss.root k.layout.depth) := by
  apply stateful_sign_inputs_prefix_or_tree k loc f
  intro r c ds success
  obtain ⟨width,bounds⟩ := stateful_prefix_digit_facts k loc f r c ds success
  exact ux_selected_chains_reuse_tree evalHash .signing .keygen
    k shape depth q loc selected ds width bounds

/-- Every reserved BXMSS signature uses the same Phase A / keygen-replay
    partition, including later reservations. -/
theorem bx_selected_sign_inputs_prefix_or_tree [HashSemantics]
    (k : StatefulSecretKey) (shape : k.layout.shape = .bx)
    (q : Nat) (loc : Location)
    (selected : k.layout.select q = some loc) (f : Bytes) :
    inputs evalHash (Oracle.sfSign (query .signing) k loc f) ⊆
      inputs evalHash (sfSignPrefix (query .signing) k loc f) ++
        inputs evalHash
          (Oracle.fxValue (query .keygen) k Fxmss.root k.layout.depth) := by
  apply stateful_sign_inputs_prefix_or_tree k loc f
  intro r c ds success
  obtain ⟨width,bounds⟩ := stateful_prefix_digit_facts k loc f r c ds success
  exact bx_selected_chains_reuse_tree evalHash .signing .keygen
    k shape q loc selected ds width bounds

/-- A fresh eligible operand cannot be an honest stateful signer input once
    its tree replays are linked to the key generator. -/
theorem eligible_not_stateful_sign_of_tree_replay [HashSemantics]
    (sk prf seed : Node) (layout : Layout) (k : StatefulSecretKey)
    (hsk : k.skSeed = sk) (hlay : k.layout = layout)
    (hseed : k.publicKey.seed = seed)
    (loc : Location) (f : Bytes)
    {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible k.publicKey t o a y)
    (nonzero : k.publicKey.seed.val ≠ List.replicate 16 0)
    (notKeygen : a ∉ inputs evalHash
      (Oracle.generateKey (query .keygen) sk prf seed layout))
    (replay : inputs evalHash (Oracle.sfSign (query .signing) k loc f) ⊆
      inputs evalHash (sfSignPrefix (query .signing) k loc f) ++
        inputs evalHash
          (Oracle.fxValue (query .keygen) k Fxmss.root k.layout.depth)) :
    a ∉ inputs evalHash (Oracle.sfSign (query .signing) k loc f) := by
  intro member
  rcases List.mem_append.mp (replay member) with first | tree
  · exact eligible_not_stateful_prefix eligible nonzero loc f first
  · have treeAt : a ∈ inputs evalHash
        (Oracle.fxValue (query .keygen) k Fxmss.root layout.depth) := by
      simpa only [hlay] using tree
    exact notKeygen
      (fxValue_inputs_subset_generateKey evalHash sk prf seed layout k
        hsk hlay hseed treeAt)

theorem eligible_not_ux_first_sign [HashSemantics]
    (sk prf seed : Node) (layout : Layout) (k : StatefulSecretKey)
    (hsk : k.skSeed = sk) (hlay : k.layout = layout)
    (hseed : k.publicKey.seed = seed)
    (shape : k.layout.shape = .ux) (depth : k.layout.depth = 8)
    (f : Bytes) {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible k.publicKey t o a y)
    (nonzero : k.publicKey.seed.val ≠ List.replicate 16 0)
    (notKeygen : a ∉ inputs evalHash
      (Oracle.generateKey (query .keygen) sk prf seed layout)) :
    a ∉ inputs evalHash
      (Oracle.sfSign (query .signing) k
        (Fxmss.child Fxmss.root 1) f) := by
  exact eligible_not_stateful_sign_of_tree_replay sk prf seed layout k
    hsk hlay hseed (Fxmss.child Fxmss.root 1) f eligible nonzero
    notKeygen (ux_first_sign_inputs_prefix_or_tree k shape depth f)

theorem eligible_not_ux_selected_sign [HashSemantics]
    (sk prf seed : Node) (layout : Layout) (k : StatefulSecretKey)
    (hsk : k.skSeed = sk) (hlay : k.layout = layout)
    (hseed : k.publicKey.seed = seed)
    (shape : k.layout.shape = .ux) (depth : k.layout.depth = 8)
    (q : Nat) (loc : Location) (selected : k.layout.select q = some loc)
    (f : Bytes) {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible k.publicKey t o a y)
    (nonzero : k.publicKey.seed.val ≠ List.replicate 16 0)
    (notKeygen : a ∉ inputs evalHash
      (Oracle.generateKey (query .keygen) sk prf seed layout)) :
    a ∉ inputs evalHash (Oracle.sfSign (query .signing) k loc f) := by
  exact eligible_not_stateful_sign_of_tree_replay sk prf seed layout k
    hsk hlay hseed loc f eligible nonzero notKeygen
    (ux_selected_sign_inputs_prefix_or_tree k shape depth q loc selected f)

theorem eligible_not_bx_selected_sign [HashSemantics]
    (sk prf seed : Node) (layout : Layout) (k : StatefulSecretKey)
    (hsk : k.skSeed = sk) (hlay : k.layout = layout)
    (hseed : k.publicKey.seed = seed)
    (shape : k.layout.shape = .bx)
    (q : Nat) (loc : Location) (selected : k.layout.select q = some loc)
    (f : Bytes) {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible k.publicKey t o a y)
    (nonzero : k.publicKey.seed.val ≠ List.replicate 16 0)
    (notKeygen : a ∉ inputs evalHash
      (Oracle.generateKey (query .keygen) sk prf seed layout)) :
    a ∉ inputs evalHash (Oracle.sfSign (query .signing) k loc f) := by
  exact eligible_not_stateful_sign_of_tree_replay sk prf seed layout k
    hsk hlay hseed loc f eligible nonzero notKeygen
    (bx_selected_sign_inputs_prefix_or_tree k shape q loc selected f)

end Shrincs.Security.ROM.FirstHidden
