import Proofs.OriginStopChunks
import Proofs.WinningSeedQueries
import Proofs.JointStopChunkSplit

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

/-- A 16-byte node was produced as `truncate16` of an earlier private oracle reply. -/
def FromPast (past : Trace) (node : Node) : Prop :=
  ∃ j, ∃ hj : j < past.length, ordinary (past[j]'hj).phase = false ∧
    truncate16 (past[j]'hj).output = node

/-- A 32-byte digest was produced as an earlier private oracle reply. -/
def FromPastDigest (past : Trace) (d : Digest) : Prop :=
  ∃ j, ∃ hj : j < past.length, ordinary (past[j]'hj).phase = false ∧
    (past[j]'hj).output = d

theorem FromPast.mono {past extra : Trace} {node : Node}
    (h : FromPast past node) : FromPast (past ++ extra) node := by
  obtain ⟨j, hj, hpriv, hval⟩ := h
  refine ⟨j, by simp; omega, ?_, ?_⟩
  · rwa [List.getElem_append_left hj]
  · rwa [List.getElem_append_left hj]

theorem FromPastDigest.mono {past extra : Trace} {d : Digest}
    (h : FromPastDigest past d) : FromPastDigest (past ++ extra) d := by
  obtain ⟨j, hj, hpriv, hval⟩ := h
  refine ⟨j, by simp; omega, ?_, ?_⟩
  · rwa [List.getElem_append_left hj]
  · rwa [List.getElem_append_left hj]

theorem FromPast.last (past : Trace) (role : Phase) (a : Bytes) (d : Digest)
    (priv : ordinary role = false) :
    FromPast (past ++ [⟨role, a, d⟩]) (truncate16 d) := by
  refine ⟨past.length, by simp, ?_, ?_⟩
  · simp [priv]
  · simp

theorem FromPastDigest.last (past : Trace) (role : Phase) (a : Bytes) (d : Digest)
    (priv : ordinary role = false) :
    FromPastDigest (past ++ [⟨role, a, d⟩]) d := by
  refine ⟨past.length, by simp, ?_, ?_⟩
  · simp [priv]
  · simp

/-- Every private hash input in SHRINCS is backed either by `skSeed` (PRF),
    `skPrf` (HMAC inner/outer), or an aligned `stopChunks` slice matching an
    earlier private oracle reply. -/
def StopChunkBacked (skWord prfWord : Fin SeedRange) (past : Trace) (a : Bytes) : Prop :=
  seedSkQueryMatch skWord a = true ∨
  seedPrfQueryMatch prfWord a = true ∨
  ∃ j, ∃ hj : j < past.length, ordinary (past[j]'hj).phase = false ∧
    truncate16 (past[j]'hj).output ∈ stopChunks a

theorem StopChunkBacked.of_fromPast {skWord prfWord : Fin SeedRange}
    {past : Trace} {a : Bytes} {node : Node}
    (fp : FromPast past node) (mem : node ∈ stopChunks a) :
    StopChunkBacked skWord prfWord past a := by
  obtain ⟨j, hj, hpriv, hval⟩ := fp
  exact Or.inr (Or.inr ⟨j, hj, hpriv, hval ▸ mem⟩)

theorem StopChunkBacked.of_fromPastDigest {skWord prfWord : Fin SeedRange}
    {past : Trace} {a : Bytes} {d : Digest}
    (fp : FromPastDigest past d) (mem : truncate16 d ∈ stopChunks a) :
    StopChunkBacked skWord prfWord past a := by
  obtain ⟨j, hj, hpriv, hval⟩ := fp
  exact Or.inr (Or.inr ⟨j, hj, hpriv, hval ▸ mem⟩)

/-- A query program whose every private call is `StopChunkBacked` at its
    chronological prefix and whose every terminal `(value, trace)` satisfies `P`. -/
def _root_.Shrincs.Security.Shared.Query.ChunkBackedPost (skWord prfWord : Fin SeedRange)
    (past : Trace) (P : α → Trace → Prop) : Query α → Prop
  | .done v => P v past
  | .ask role a next =>
      (ordinary role = false → StopChunkBacked skWord prfWord past a) ∧
      ∀ d, (next d).ChunkBackedPost skWord prfWord (past ++ [⟨role, a, d⟩]) P

theorem _root_.Shrincs.Security.Shared.Query.ChunkBackedPost.mono {skWord prfWord : Fin SeedRange}
    {past : Trace} {P Q : α → Trace → Prop} {p : Query α}
    (hp : p.ChunkBackedPost skWord prfWord past P)
    (impl : ∀ v tr, P v tr → Q v tr) :
    p.ChunkBackedPost skWord prfWord past Q := by
  induction p generalizing past with
  | done v => exact impl v past hp
  | ask role a next ih =>
      exact ⟨hp.1, fun d => ih d (hp.2 d)⟩

theorem _root_.Shrincs.Security.Shared.Query.ChunkBackedPost.bind {skWord prfWord : Fin SeedRange}
    {past : Trace} {P : α → Trace → Prop} {Q : β → Trace → Prop}
    {p : Query α} {f : α → Query β}
    (hp : p.ChunkBackedPost skWord prfWord past P)
    (hf : ∀ v tr, P v tr → (f v).ChunkBackedPost skWord prfWord tr Q) :
    (p >>= f).ChunkBackedPost skWord prfWord past Q := by
  induction p generalizing past with
  | done v => exact hf v past hp
  | ask role a next ih =>
      exact ⟨hp.1, fun d => ih d (hp.2 d)⟩

theorem _root_.Shrincs.Security.Shared.Query.ChunkBackedPost.of_ordOnly {skWord prfWord : Fin SeedRange}
    {past : Trace} {p : Query α} (ord : OrdOnly p) :
    p.ChunkBackedPost skWord prfWord past (fun _ _ => True) := by
  induction ord generalizing past with
  | done _ => trivial
  | ask hord _ ih =>
      refine ⟨fun hpriv => by simp [hord] at hpriv, fun d => ih d⟩

theorem _root_.Shrincs.Security.Shared.Query.ChunkBackedPost.ask_priv {skWord prfWord : Fin SeedRange}
    {past : Trace} {role : Phase} {a : Bytes}
    (priv : ordinary role = false)
    (backed : StopChunkBacked skWord prfWord past a) :
    (query role a).ChunkBackedPost skWord prfWord past
      (fun d tr => FromPastDigest tr d ∧ FromPast tr (truncate16 d) ∧
        ∃ extra, tr = past ++ extra) := by
  refine ⟨fun _ => backed, fun d => ?_⟩
  exact ⟨FromPastDigest.last past role a d priv,
    FromPast.last past role a d priv, ⟨[⟨role, a, d⟩], rfl⟩⟩

theorem _root_.Shrincs.Security.Shared.Query.ChunkBackedPost.ask_priv_prefix {skWord prfWord : Fin SeedRange}
    {past : Trace} {role : Phase} {a : Bytes} {P : Digest → Trace → Prop}
    (backed : StopChunkBacked skWord prfWord past a)
    (post : ∀ d, P d (past ++ [⟨role, a, d⟩])) :
    (query role a).ChunkBackedPost skWord prfWord past P :=
  ⟨fun _ => backed, post⟩

/-! ### Helper chunk-membership lemmas for concrete byte layouts -/

private theorem mem_stopChunks_head (node : Node) (tail : Bytes) :
    node ∈ stopChunks (node.val ++ tail) := by
  apply mem_stopChunks_of_offset _ _ 0 (Or.inl (by decide))
  simp [node.property]

private theorem mem_stopChunks_at86 (pre : Bytes) (node : Node) (tail : Bytes)
    (hpre : pre.length = 86) :
    node ∈ stopChunks (pre ++ node.val ++ tail) := by
  apply mem_stopChunks_of_offset _ _ (86 + 16 * 0) (Or.inr ⟨0, by omega, rfl⟩)
  simpa using addressed_node_first pre node tail hpre

private theorem mem_stopChunks_at86_list (pre : Bytes) (nodes : List Node)
    (hpre : pre.length = 86) (hnonempty : 0 < nodes.length) :
    nodes[0] ∈ stopChunks (pre ++ nodes.flatMap Subtype.val) := by
  cases nodes with
  | nil => simp at hnonempty
  | cons hd tl =>
      simp only [List.flatMap_cons, List.getElem_cons_zero, ← List.append_assoc]
      exact mem_stopChunks_at86 pre hd (tl.flatMap Subtype.val) hpre

private theorem mem_stopChunks_grind (seed : Node) (p : Position) (d : Digest) (c : UInt16) :
    truncate16 d ∈ stopChunks (grindInput seed p d c) := by
  apply mem_stopChunks_of_offset _ _ 74 (Or.inl (by decide))
  have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
  have ha : ((addressBytes p .grind).take 10).length = 10 := by
    have : (addressBytes p .grind).length = 22 := rfl
    simp [List.length_take, this]
  have hpre : (paddedSeed seed ++ (addressBytes p .grind).take 10).length = 74 := by
    simp [hp, ha]
  unfold grindInput
  have hrew : paddedSeed seed ++ (addressBytes p .grind).take 10 ++ d.val ++
      List.replicate 8 (0 : UInt8) ++ [(c >>> 8).toUInt8, c.toUInt8] =
      (paddedSeed seed ++ (addressBytes p .grind).take 10) ++
        (d.val ++ List.replicate 8 (0 : UInt8) ++ [(c >>> 8).toUInt8, c.toUInt8]) := by
    simp [List.append_assoc]
  rw [hrew, show 74 = (paddedSeed seed ++ (addressBytes p .grind).take 10).length by exact hpre.symm]
  rw [List.drop_left]
  rw [List.append_assoc d.val, List.take_append_of_le_length (by simp [d.property])]
  rfl

private theorem seedSkQueryMatch_addressed (skWord : Fin SeedRange) (pre : Bytes)
    (hpre : pre.length = 86) :
    seedSkQueryMatch skWord (pre ++ (seedNode skWord).val) = true := by
  unfold seedSkQueryMatch
  rw [show 86 = pre.length by exact hpre.symm, List.drop_left]
  simp [List.take_of_length_le, (seedNode skWord).property]

private theorem seedPrfQueryMatch_inner (prfWord : Fin SeedRange)
    (padByte : UInt8) (hpad : padByte = 0 ∨ padByte = 255)
    (payload : Bytes) (hmin : 25 ≤ payload.length) :
    seedPrfQueryMatch prfWord
      (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x36) ++ payload) = true := by
  have hlen : 89 ≤ (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x36) ++ payload).length := by
    simp [(seedNode prfWord).property]; omega
  have his : isHmacInnerPad
      (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x36) ++ payload) = true := by
    rcases hpad with rfl | rfl
    · unfold isHmacInnerPad; rw [sl_hmac_inner_pad]; decide
    · unfold isHmacInnerPad; rw [sf_hmac_inner_pad]; decide
  simp only [seedPrfQueryMatch, hlen, his, and_self, ite_true]
  rw [List.map_append, List.append_assoc, List.take_left' (by simp [(seedNode prfWord).property])]
  exact decide_eq_true rfl

private theorem seedPrfQueryMatch_outer (prfWord : Fin SeedRange)
    (padByte : UInt8) (hpad : padByte = 0 ∨ padByte = 255)
    (inner : Digest) :
    seedPrfQueryMatch prfWord
      (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x5c) ++ inner.val) = true := by
  have hlen : (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x5c) ++ inner.val).length = 96 := by
    simp [(seedNode prfWord).property, inner.property]
  have hnotInner : isHmacInnerPad
      (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x5c) ++ inner.val) = false := by
    rcases hpad with rfl | rfl
    · unfold isHmacInnerPad; rw [sl_hmac_outer_pad]; decide
    · unfold isHmacInnerPad; rw [sf_hmac_outer_pad]; decide
  have his : isHmacOuterPad
      (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x5c) ++ inner.val) = true := by
    rcases hpad with rfl | rfl
    · unfold isHmacOuterPad; rw [sl_hmac_outer_pad]; decide
    · unfold isHmacOuterPad; rw [sf_hmac_outer_pad]; decide
  have htake : (((seedNode prfWord).val ++ List.replicate 48 padByte).map (· ^^^ 0x5c) ++ inner.val).take 16 =
      (seedNode prfWord).val.map (· ^^^ 0x5c) := by
    rw [List.map_append, List.append_assoc, List.take_left' (by simp [(seedNode prfWord).property])]
  simp only [seedPrfQueryMatch, hnotInner, Bool.false_eq_true, and_false, ite_false,
    hlen, his, and_self, ite_true, htake, decide_true]

/-! ### Oracle component proofs -/

private theorem hmac_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (padByte : UInt8) (hpad : padByte = 0 ∨ padByte = 255)
    (payload : Bytes) (hmin : 25 ≤ payload.length) :
    (Oracle.hmac (query role) ((seedNode prfWord).val ++ List.replicate 48 padByte) payload).ChunkBackedPost
      skWord prfWord past (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.hmac
  simp only [query, Bind.bind, Functor.map, Query.bind]
  refine ⟨fun _ => Or.inr (Or.inl (seedPrfQueryMatch_inner prfWord padByte hpad payload hmin)),
    fun inner => ?_⟩
  dsimp only
  refine ⟨fun _ => Or.inr (Or.inl (seedPrfQueryMatch_outer prfWord padByte hpad inner)),
    fun outer => ?_⟩
  exact ⟨FromPast.last _ role _ outer priv,
    ⟨[_, _], by rw [List.append_assoc]; rfl⟩⟩

private theorem sfSecret_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (k : StatefulSecretKey) (hsk : k.skSeed = seedNode skWord) (p : Position) (c : Nat) :
    (Oracle.sfSecret (query role) k p c).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.sfSecret
  have hpre : (paddedSeed k.publicKey.seed ++
      addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32)).length = 86 := by
    have hp : (paddedSeed k.publicKey.seed).length = 64 := by
      simp [paddedSeed, k.publicKey.seed.property]
    have ha : (addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  refine ⟨fun _ => Or.inl (by rw [hsk]; exact seedSkQueryMatch_addressed skWord _ hpre),
    fun d => ⟨FromPast.last _ role _ d priv, ⟨[_], rfl⟩⟩⟩

private theorem slSecret_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (s : Stateless.Site) (c : Nat) :
    (Oracle.slSecret (query role) seed (seedNode skWord) s c).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.slSecret Oracle.tweak
  have hpre : (paddedSeed seed ++
      statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 c.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes s.position (.wotsPrf s.keypair.toUInt32 c.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  refine ⟨fun _ => Or.inl (seedSkQueryMatch_addressed skWord _ hpre),
    fun d => ⟨FromPast.last _ role _ d priv, ⟨[_], rfl⟩⟩⟩

private theorem sfStep_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (p : Position) (c j : Nat) (v : Node) (fv : FromPast past v) :
    (Oracle.sfStep (query role) seed p c j v).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.sfStep chainHash
  have hpre : (paddedSeed seed ++ addressBytes p (.chain c.toUInt32 j.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (addressBytes p (.chain c.toUInt32 j.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  refine ⟨fun _ => StopChunkBacked.of_fromPast fv (by
      simpa using mem_stopChunks_at86 _ v [] hpre),
    fun d => ⟨FromPast.last _ role _ d priv, ⟨[_], rfl⟩⟩⟩

private theorem slStep_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (s : Stateless.Site) (c j : Nat) (v : Node) (fv : FromPast past v) :
    (Oracle.slStep (query role) seed s c j v).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.slStep Oracle.tweak
  have hpre : (paddedSeed seed ++
      statelessAddressBytes s.position (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes s.position (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  refine ⟨fun _ => StopChunkBacked.of_fromPast fv (by
      simpa using mem_stopChunks_at86 _ v [] hpre),
    fun d => ⟨FromPast.last _ role _ d priv, ⟨[_], rfl⟩⟩⟩

private theorem walk_chunkBacked (skWord prfWord : Fin SeedRange)
    {step : Nat → Node → Query Node}
    (hstep : ∀ past j v, FromPast past v →
      (step j v).ChunkBackedPost skWord prfWord past
        (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra)) :
    ∀ (steps start : Nat) (past : Trace) (v : Node), FromPast past v →
      (WotsC.walk step start v steps).ChunkBackedPost skWord prfWord past
        (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra)
  | 0, _, past, v, fv => ⟨fv, ⟨[], by simp⟩⟩
  | n + 1, start, past, v, fv => by
      simp only [WotsC.walk]
      apply (hstep past start v fv).bind
      intro v' tr' ⟨fv', extra1, htr1⟩
      apply (walk_chunkBacked skWord prfWord hstep n (start + 1) tr' v' fv').mono
      intro node tr'' ⟨fnode, extra2, htr2⟩
      exact ⟨fnode, ⟨extra1 ++ extra2, by rw [htr2, htr1, List.append_assoc]⟩⟩

private theorem mapM_fromPast (skWord prfWord : Fin SeedRange)
    {f : α → Query Node}
    (hf : ∀ x past, (f x).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra)) :
    ∀ (xs : List α) (past : Trace),
      (xs.mapM f).ChunkBackedPost skWord prfWord past
        (fun nodes tr => nodes.length = xs.length ∧ (∀ n ∈ nodes, FromPast tr n) ∧
          ∃ extra, tr = past ++ extra)
  | [], past => ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), ⟨[], by simp⟩⟩
  | x :: xs, past => by
      simp only [List.mapM_cons]
      apply (hf x past).bind
      intro v tr1 ⟨fv, extra1, htr1⟩
      apply (mapM_fromPast skWord prfWord hf xs tr1).bind
      intro vs tr2 ⟨hlen, fvs, extra2, htr2⟩
      refine ⟨by simp [hlen], ?_, ⟨extra1 ++ extra2, by rw [htr2, htr1, List.append_assoc]⟩⟩
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hmem
      · rw [htr2]; exact fv.mono
      · exact fvs n hmem

private theorem chains_chunkBacked (skWord prfWord : Fin SeedRange)
    {secret : Nat → Query Node} {step : Nat → Nat → Node → Query Node}
    (hsec : ∀ c past, (secret c).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra))
    (hstep : ∀ c j past v, FromPast past v →
      (step c j v).ChunkBackedPost skWord prfWord past
        (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra)) :
    ∀ (ds : List Nat) (c : Nat) (past : Trace),
      (Oracle.chains secret step c ds).ChunkBackedPost skWord prfWord past
        (fun nodes tr => nodes.length = ds.length ∧ (∀ n ∈ nodes, FromPast tr n) ∧
          ∃ extra, tr = past ++ extra)
  | [], _, past => ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), ⟨[], by simp⟩⟩
  | d :: ds, c, past => by
      simp only [Oracle.chains]
      apply (hsec c past).bind
      intro v0 tr0 ⟨fv0, e0, ht0⟩
      apply (walk_chunkBacked skWord prfWord (fun p j v fv => hstep c j p v fv) d 0 tr0 v0 fv0).bind
      intro v tr1 ⟨fv, e1, ht1⟩
      apply (chains_chunkBacked skWord prfWord hsec hstep ds (c + 1) tr1).bind
      intro vs tr2 ⟨hlen, fvs, e2, ht2⟩
      refine ⟨by simp [hlen], ?_, ⟨e0 ++ e1 ++ e2, by rw [ht2, ht1, ht0]; simp [List.append_assoc]⟩⟩
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hmem
      · rw [ht2]; exact fv.mono
      · exact fvs n hmem

private theorem endpoints_chunkBacked (skWord prfWord : Fin SeedRange)
    {step : Nat → Nat → Node → Query Node}
    (hstep : ∀ c j past v, FromPast past v →
      (step c j v).ChunkBackedPost skWord prfWord past
        (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra)) :
    ∀ (ds : List Nat) (vs : List Node) (c : Nat) (past : Trace),
      (∀ v ∈ vs, FromPast past v) →
      (WotsC.endpoints step c ds vs).ChunkBackedPost skWord prfWord past
        (fun nodes tr => nodes.length = min ds.length vs.length ∧
          (∀ n ∈ nodes, FromPast tr n) ∧ ∃ extra, tr = past ++ extra)
  | [], _, _, past, _ => ⟨by simp, fun _ h => False.elim (List.not_mem_nil h), ⟨[], by simp⟩⟩
  | _ :: _, [], _, past, _ => ⟨by simp, fun _ h => False.elim (List.not_mem_nil h), ⟨[], by simp⟩⟩
  | d :: ds, v :: vs, c, past, fvs => by
      simp only [WotsC.endpoints]
      have fv : FromPast past v := fvs v List.mem_cons_self
      apply (walk_chunkBacked skWord prfWord (fun p j u fu => hstep c j p u fu) (WotsC.remaining d) d past v fv).bind
      intro tip tr1 ⟨ftip, e1, ht1⟩
      have fvs' : ∀ u ∈ vs, FromPast tr1 u := by
        intro u hu
        rw [ht1]
        exact (fvs u (List.mem_cons_of_mem _ hu)).mono
      apply (endpoints_chunkBacked skWord prfWord hstep ds vs (c + 1) tr1 fvs').bind
      intro rest tr2 ⟨hlen, frest, e2, ht2⟩
      refine ⟨by simp [hlen], ?_, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hmem
      · rw [ht2]; exact ftip.mono
      · exact frest n hmem

private theorem sfLeaf_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (k : StatefulSecretKey) (hsk : k.skSeed = seedNode skWord) (loc : Location) :
    (Oracle.sfLeaf (query role) k loc).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.sfLeaf
  have hmap : ∀ c p,
      ((Oracle.sfSecret (query role) k loc.position c >>= fun s =>
        WotsC.walk (Oracle.sfStep (query role) k.publicKey.seed loc.position c) 0 s 15)).ChunkBackedPost
        skWord prfWord p (fun node tr => FromPast tr node ∧ ∃ extra, tr = p ++ extra) := by
    intro c p
    apply (sfSecret_chunkBacked skWord prfWord role priv p k hsk loc.position c).bind
    intro s tr1 ⟨fs, e1, ht1⟩
    apply (walk_chunkBacked skWord prfWord
      (fun p' j v fv => sfStep_chunkBacked skWord prfWord role priv p' k.publicKey.seed loc.position c j v fv)
      15 0 tr1 s fs).mono
    intro node tr2 ⟨fn, e2, ht2⟩
    exact ⟨fn, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
  apply (mapM_fromPast skWord prfWord hmap (List.range 32) past).bind
  intro tips tr1 ⟨hlen, ftips, e1, ht1⟩
  have hpre : (paddedSeed k.publicKey.seed ++ addressBytes loc.position .wotsPk).length = 86 := by
    have hp : (paddedSeed k.publicKey.seed).length = 64 := by
      simp [paddedSeed, k.publicKey.seed.property]
    have ha : (addressBytes loc.position .wotsPk).length = 22 := rfl
    simp [hp, ha]
  have hpos : 0 < tips.length := by simp [hlen]
  have htip0 : FromPast tr1 tips[0] := ftips tips[0] (List.getElem_mem hpos)
  refine ⟨fun _ => StopChunkBacked.of_fromPast htip0 (mem_stopChunks_at86_list _ tips hpre hpos),
    fun d => ⟨FromPast.last _ role _ d priv, ⟨e1 ++ [_], by rw [ht1, List.append_assoc]⟩⟩⟩

private theorem slLeaf_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (p : Position) (i : Nat) :
    (Oracle.slLeaf (query role) seed (seedNode skWord) p i).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.slLeaf Oracle.tweak
  have hmap : ∀ c tr0,
      ((Oracle.slSecret (query role) seed (seedNode skWord) ⟨p, i⟩ c >>= fun s =>
        WotsC.walk (Oracle.slStep (query role) seed ⟨p, i⟩ c) 0 s 15)).ChunkBackedPost
        skWord prfWord tr0 (fun node tr => FromPast tr node ∧ ∃ extra, tr = tr0 ++ extra) := by
    intro c tr0
    apply (slSecret_chunkBacked skWord prfWord role priv tr0 seed ⟨p, i⟩ c).bind
    intro s tr1 ⟨fs, e1, ht1⟩
    apply (walk_chunkBacked skWord prfWord
      (fun p' j v fv => slStep_chunkBacked skWord prfWord role priv p' seed ⟨p, i⟩ c j v fv)
      15 0 tr1 s fs).mono
    intro node tr2 ⟨fn, e2, ht2⟩
    exact ⟨fn, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
  apply (mapM_fromPast skWord prfWord hmap (List.range 35) past).bind
  intro tips tr1 ⟨hlen, ftips, e1, ht1⟩
  have hpre : (paddedSeed seed ++ statelessAddressBytes p (.wotsPk i.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes p (.wotsPk i.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  have hpos : 0 < tips.length := by simp [hlen]
  have htip0 : FromPast tr1 tips[0] := ftips tips[0] (List.getElem_mem hpos)
  refine ⟨fun _ => StopChunkBacked.of_fromPast htip0 (mem_stopChunks_at86_list _ tips hpre hpos),
    fun d => ⟨FromPast.last _ role _ d priv, ⟨e1 ++ [_], by rw [ht1, List.append_assoc]⟩⟩⟩

private theorem parentHash_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (p : Position) (l r : Node) (fl : FromPast past l) :
    (parentHash (query role) seed p l r).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra) := by
  unfold parentHash
  have hpre : (paddedSeed seed ++ addressBytes p .tree).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (addressBytes p .tree).length = 22 := rfl
    simp [hp, ha]
  refine ⟨fun _ => StopChunkBacked.of_fromPast fl (by
      simpa [List.append_assoc] using mem_stopChunks_at86 _ l r.val hpre),
    fun d => ⟨FromPast.last _ role _ d priv, ⟨[_], rfl⟩⟩⟩

private theorem slParent_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (p : Position) (h j : Nat) (l r : Node) (fl : FromPast past l) :
    (Oracle.slParent (query role) seed p h j l r).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.slParent Oracle.tweak
  have hpre : (paddedSeed seed ++ statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes p (.xmss h.toUInt32 j.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  refine ⟨fun _ => StopChunkBacked.of_fromPast fl (by
      simpa [List.append_assoc] using mem_stopChunks_at86 _ l r.val hpre),
    fun d => ⟨FromPast.last _ role _ d priv, ⟨[_], rfl⟩⟩⟩

private theorem tree_chunkBacked (skWord prfWord : Fin SeedRange)
    {leaf : Nat → Query Node} {parent : Nat → Nat → Node → Node → Query Node}
    (hleaf : ∀ i past, (leaf i).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra))
    (hparent : ∀ h i past l r, FromPast past l → FromPast past r →
      (parent h i l r).ChunkBackedPost skWord prfWord past
        (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra)) :
    ∀ (h i : Nat) (past : Trace),
      (Oracle.tree leaf parent h i).ChunkBackedPost skWord prfWord past
        (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra)
  | 0, i, past => hleaf i past
  | h + 1, i, past => by
      simp only [Oracle.tree]
      apply (tree_chunkBacked skWord prfWord hleaf hparent h (2 * i) past).bind
      intro l tr1 ⟨fl, e1, ht1⟩
      apply (tree_chunkBacked skWord prfWord hleaf hparent h (2 * i + 1) tr1).bind
      intro r tr2 ⟨fr, e2, ht2⟩
      have fl' : FromPast tr2 l := by rw [ht2]; exact fl.mono
      apply (hparent (h + 1) i tr2 l r fl' fr).mono
      intro node tr3 ⟨fn, e3, ht3⟩
      exact ⟨fn, ⟨e1 ++ e2 ++ e3, by rw [ht3, ht2, ht1]; simp [List.append_assoc]⟩⟩

private theorem path_chunkBacked (skWord prfWord : Fin SeedRange)
    {leaf : Nat → Query Node} {parent : Nat → Nat → Node → Node → Query Node}
    (hleaf : ∀ i past, (leaf i).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra))
    (hparent : ∀ h i past l r, FromPast past l → FromPast past r →
      (parent h i l r).ChunkBackedPost skWord prfWord past
        (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra)) :
    ∀ (n level i : Nat) (past : Trace),
      (Oracle.path leaf parent level i n).ChunkBackedPost skWord prfWord past
        (fun nodes tr => nodes.length = n ∧ (∀ v ∈ nodes, FromPast tr v) ∧
          ∃ extra, tr = past ++ extra)
  | 0, _, _, past => ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), ⟨[], by simp⟩⟩
  | n + 1, level, i, past => by
      simp only [Oracle.path]
      apply (tree_chunkBacked skWord prfWord hleaf hparent level (if i % 2 = 0 then i + 1 else i - 1) past).bind
      intro v tr1 ⟨fv, e1, ht1⟩
      apply (path_chunkBacked skWord prfWord hleaf hparent n (level + 1) (i / 2) tr1).bind
      intro vs tr2 ⟨hlen, fvs, e2, ht2⟩
      refine ⟨by simp [hlen], ?_, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hmem
      · rw [ht2]; exact fv.mono
      · exact fvs u hmem

private theorem climb_chunkBacked (skWord prfWord : Fin SeedRange)
    {parent : Nat → Nat → Node → Node → Query Node}
    (hparent : ∀ h i past l r, FromPast past l → FromPast past r →
      (parent h i l r).ChunkBackedPost skWord prfWord past
        (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra)) :
    ∀ (xs : List Node) (h i : Nat) (past : Trace) (v : Node),
      FromPast past v → (∀ x ∈ xs, FromPast past x) →
      (Oracle.climb parent h i v xs).ChunkBackedPost skWord prfWord past
        (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra)
  | [], _, _, past, v, fv, _ => ⟨fv, ⟨[], by simp⟩⟩
  | x :: xs, h, i, past, v, fv, fxs => by
      simp only [Oracle.climb]
      have fx : FromPast past x := fxs x List.mem_cons_self
      split
      · apply (hparent (h + 1) (i / 2) past v x fv fx).bind
        intro next tr1 ⟨fnext, e1, ht1⟩
        have fxs' : ∀ u ∈ xs, FromPast tr1 u := by
          intro u hu; rw [ht1]; exact (fxs u (List.mem_cons_of_mem _ hu)).mono
        apply (climb_chunkBacked skWord prfWord hparent xs (h + 1) (i / 2) tr1 next fnext fxs').mono
        intro node tr2 ⟨fn, e2, ht2⟩
        exact ⟨fn, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
      · apply (hparent (h + 1) (i / 2) past x v fx fv).bind
        intro next tr1 ⟨fnext, e1, ht1⟩
        have fxs' : ∀ u ∈ xs, FromPast tr1 u := by
          intro u hu; rw [ht1]; exact (fxs u (List.mem_cons_of_mem _ hu)).mono
        apply (climb_chunkBacked skWord prfWord hparent xs (h + 1) (i / 2) tr1 next fnext fxs').mono
        intro node tr2 ⟨fn, e2, ht2⟩
        exact ⟨fn, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩

attribute [local irreducible] Oracle.sfLeaf

private theorem fxValue_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false)
    (k : StatefulSecretKey) (hsk : k.skSeed = seedNode skWord) :
    ∀ (n : Nat) (p : Location) (past : Trace),
      (Oracle.fxValue (query role) k p n).ChunkBackedPost skWord prfWord past
        (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra)
  | 0, p, past => sfLeaf_chunkBacked skWord prfWord role priv past k hsk p
  | n + 1, p, past => by
      simp only [Oracle.fxValue]
      split
      · exact sfLeaf_chunkBacked skWord prfWord role priv past k hsk p
      · apply (fxValue_chunkBacked skWord prfWord role priv k hsk n (Fxmss.child p 0) past).bind
        intro l tr1 ⟨fl, e1, ht1⟩
        apply (fxValue_chunkBacked skWord prfWord role priv k hsk n (Fxmss.child p 1) tr1).bind
        intro r tr2 ⟨_, e2, ht2⟩
        have fl' : FromPast tr2 l := by rw [ht2]; exact fl.mono
        apply (parentHash_chunkBacked skWord prfWord role priv tr2 k.publicKey.seed p.position l r fl').mono
        intro node tr3 ⟨fn, e3, ht3⟩
        exact ⟨fn, ⟨e1 ++ e2 ++ e3, by rw [ht3, ht2, ht1]; simp [List.append_assoc]⟩⟩

private theorem fxOpening_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false)
    (k : StatefulSecretKey) (hsk : k.skSeed = seedNode skWord) (target : Location) :
    ∀ (n : Nat) (p : Location) (past : Trace),
      (Oracle.fxOpening (query role) k target p n).ChunkBackedPost skWord prfWord past
        (fun _ tr => ∃ extra, tr = past ++ extra)
  | 0, _, past => ⟨[], by simp⟩
  | n + 1, p, past => by
      simp only [Oracle.fxOpening]
      split
      · exact ⟨[], by simp⟩
      · apply (fxOpening_chunkBacked skWord prfWord role priv k hsk target n
          (Fxmss.child p (target.index.testBit (target.depth - (p.depth + 1))).toNat) past).bind
        intro res tr1 ⟨e1, ht1⟩
        cases res with
        | none => exact ⟨e1, ht1⟩
        | some tail =>
            apply (fxValue_chunkBacked skWord prfWord role priv k hsk n
              (Fxmss.child p (!(target.index.testBit (target.depth - (p.depth + 1)))).toNat) tr1).bind
            intro _ tr2 ⟨_, e2, ht2⟩
            exact ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩

private theorem messageHash_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (r seed sfRoot : Node) (p : Position) (bound : Bytes) (fr : FromPast past r) :
    (messageHash (query role) r seed sfRoot p bound).ChunkBackedPost skWord prfWord past
      (fun d tr => FromPastDigest tr d ∧ ∃ extra, tr = past ++ extra) := by
  unfold messageHash
  simp only [query, Bind.bind, Query.bind]
  refine ⟨fun _ => StopChunkBacked.of_fromPast fr (by
      simpa [List.append_assoc] using mem_stopChunks_head r _),
    fun inner => ?_⟩
  dsimp only
  have fr' : FromPast (past ++ [⟨role, r.val ++ seed.val ++ sfRoot.val ++ p.bytes ++ bound, inner⟩]) r := fr.mono
  refine ⟨fun _ => StopChunkBacked.of_fromPast fr' (by
      simpa [List.append_assoc] using mem_stopChunks_head r _),
    fun msg => ⟨FromPastDigest.last _ role _ msg priv,
      ⟨[_, _], by rw [List.append_assoc]; rfl⟩⟩⟩

private theorem grind_chunkBacked (skWord prfWord : Fin SeedRange)
    {test : UInt16 → Query (Option (List Nat))}
    (htest : ∀ j past, (test j).ChunkBackedPost skWord prfWord past
      (fun _ tr => ∃ extra, tr = past ++ extra)) :
    ∀ (n start : Nat) (past : Trace),
      (Oracle.grind test start n).ChunkBackedPost skWord prfWord past
        (fun _ tr => ∃ extra, tr = past ++ extra)
  | 0, _, past => ⟨[], by simp⟩
  | n + 1, start, past => by
      simp only [Oracle.grind]
      apply (htest start.toUInt16 past).bind
      intro res tr1 ⟨e1, ht1⟩
      cases res with
      | some ds => exact ⟨e1, ht1⟩
      | none =>
          apply (grind_chunkBacked skWord prfWord htest n (start + 1) tr1).mono
          intro _ tr2 ⟨e2, ht2⟩
          exact ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩

private theorem sfSign_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (k : StatefulSecretKey) (hsk : k.skSeed = seedNode skWord) (hprf : k.skPrf = seedNode prfWord)
    (loc : Location) (f : Bytes) (hf : 18 ≤ f.length) :
    (Oracle.sfSign (query role) k loc f).ChunkBackedPost skWord prfWord past
      (fun _ _ => True) := by
  unfold Oracle.sfSign
  have hmin : 25 ≤ (k.publicKey.seed.val ++ loc.position.bytes ++ f).length := by
    simp [k.publicKey.seed.property]; omega
  rw [hprf]
  apply (hmac_chunkBacked skWord prfWord role priv past 255 (Or.inr rfl) _ hmin).bind
  intro r tr1 ⟨fr, _, _⟩
  apply (messageHash_chunkBacked skWord prfWord role priv tr1 r k.publicKey.seed k.publicKey.sfRoot
    loc.position f fr).bind
  intro msg tr2 ⟨fmsg, _, _⟩
  have htest : ∀ (j : UInt16) (p : Trace), FromPastDigest p msg →
      (wotsDigits <$> grindHash (query role) k.publicKey.seed loc.position msg j).ChunkBackedPost
        skWord prfWord p (fun _ tr => ∃ extra, tr = p ++ extra) := by
    intro j p fm
    unfold grindHash
    refine ⟨fun _ => StopChunkBacked.of_fromPastDigest fm (mem_stopChunks_grind _ _ _ _),
      fun d => ⟨[_], rfl⟩⟩
  have hgrind : ∀ (n start : Nat) (p : Trace), FromPastDigest p msg →
      (Oracle.grind (fun j => wotsDigits <$> grindHash (query role) k.publicKey.seed loc.position msg j)
        start n).ChunkBackedPost skWord prfWord p (fun _ _ => True) := by
    intro n
    induction n with
    | zero => intro _ _ _; trivial
    | succ m ih =>
        intro start p fm
        simp only [Oracle.grind]
        apply (htest start.toUInt16 p fm).bind
        intro res tr' ⟨e', ht'⟩
        cases res with
        | some _ => trivial
        | none => exact ih (start + 1) tr' (by rw [ht']; exact fm.mono)
  apply (hgrind 65536 0 tr2 fmsg).bind
  intro choice tr3 _
  cases choice with
  | none => trivial
  | some pair =>
      rcases pair with ⟨c, ds⟩
      apply (fxOpening_chunkBacked skWord prfWord role priv k hsk loc k.layout.depth Fxmss.root tr3).bind
      intro authOpt tr4 _
      cases authOpt with
      | none => trivial
      | some auth =>
          apply (chains_chunkBacked skWord prfWord
            (fun ch p => sfSecret_chunkBacked skWord prfWord role priv p k hsk loc.position ch)
            (fun ch j p v fv => sfStep_chunkBacked skWord prfWord role priv p k.publicKey.seed loc.position ch j v fv)
            ds 0 tr4).bind
          intro _ _ _; trivial

private theorem forsHash_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (s : Stateless.Site) (h i : Nat) (v : Node) (fv : FromPast past v) :
    (Oracle.forsHash (query role) seed s h i v.val).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.forsHash Oracle.tweak
  have hpre : (paddedSeed seed ++
      statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  refine ⟨fun _ => StopChunkBacked.of_fromPast fv (by
      simpa using mem_stopChunks_at86 _ v [] hpre),
    fun d => ⟨FromPast.last _ role _ d priv, ⟨[_], rfl⟩⟩⟩

private theorem forsParent_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (s : Stateless.Site) (h i : Nat) (l r : Node) (fl : FromPast past l) :
    (Oracle.forsParent (query role) seed s h i l r).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.forsParent Oracle.forsHash Oracle.tweak
  have hpre : (paddedSeed seed ++
      statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  refine ⟨fun _ => StopChunkBacked.of_fromPast fl (by
      simpa [List.append_assoc] using mem_stopChunks_at86 _ l r.val hpre),
    fun d => ⟨FromPast.last _ role _ d priv, ⟨[_], rfl⟩⟩⟩

private theorem forsOpen_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (s : Stateless.Site) (i : Nat) :
    (Oracle.forsOpen (query role) seed (seedNode skWord) s i).ChunkBackedPost skWord prfWord past
      (fun nodes tr => nodes.length = Params.forsHeight + 1 ∧
        (∀ v ∈ nodes, FromPast tr v) ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.forsOpen
  dsimp only
  have hsec : ∀ (j : Nat) (p : Trace),
      (Oracle.tweak (query role) seed s.position (.forsPrf s.keypair.toUInt32 j.toUInt32)
        (seedNode skWord).val).ChunkBackedPost skWord prfWord p
        (fun node tr => FromPast tr node ∧ ∃ extra, tr = p ++ extra) := by
    intro j p
    unfold Oracle.tweak
    have hpre : (paddedSeed seed ++
        statelessAddressBytes s.position (.forsPrf s.keypair.toUInt32 j.toUInt32)).length = 86 := by
      have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
      have ha : (statelessAddressBytes s.position (.forsPrf s.keypair.toUInt32 j.toUInt32)).length = 22 := rfl
      simp [hp, ha]
    refine ⟨fun _ => Or.inl (seedSkQueryMatch_addressed skWord _ hpre),
      fun d => ⟨FromPast.last _ role _ d priv, ⟨[_], rfl⟩⟩⟩
  have hleaf : ∀ (j : Nat) (p : Trace),
      ((Oracle.tweak (query role) seed s.position (.forsPrf s.keypair.toUInt32 j.toUInt32)
          (seedNode skWord).val) >>= fun v =>
        Oracle.forsHash (query role) seed s 0 j v.val).ChunkBackedPost skWord prfWord p
        (fun node tr => FromPast tr node ∧ ∃ extra, tr = p ++ extra) := by
    intro j p
    apply (hsec j p).bind
    intro v tr1 ⟨fv, e1, ht1⟩
    apply (forsHash_chunkBacked skWord prfWord role priv tr1 seed s 0 j v fv).mono
    intro node tr2 ⟨fn, e2, ht2⟩
    exact ⟨fn, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
  apply (hsec i past).bind
  intro v tr1 ⟨fv, e1, ht1⟩
  apply (path_chunkBacked skWord prfWord hleaf
    (fun h j p l r fl _ => forsParent_chunkBacked skWord prfWord role priv p seed s h j l r fl)
    Params.forsHeight 0 i tr1).bind
  intro auth tr2 ⟨hlen, fauth, e2, ht2⟩
  refine ⟨by simp [hlen], ?_, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hmem
  · rw [ht2]; exact fv.mono
  · exact fauth u hmem

private theorem forest_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (seed : Node) (s : Stateless.Site) :
    ∀ (is : List Nat) (vs : List Node) (past : Trace),
      vs.length = is.length * (Params.forsHeight + 1) →
      (∀ v ∈ vs, FromPast past v) →
      (Oracle.forest (query role) seed s is vs).ChunkBackedPost skWord prfWord past
        (fun roots tr => roots.length = is.length ∧ (∀ r ∈ roots, FromPast tr r) ∧
          ∃ extra, tr = past ++ extra)
  | [], _, past, _, _ => ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), ⟨[], by simp⟩⟩
  | i :: is, [], past, hlen, _ => by simp at hlen
  | i :: is, v :: vs, past, hlen, fvs => by
      simp only [Oracle.forest]
      have fv : FromPast past v := fvs v List.mem_cons_self
      apply (forsHash_chunkBacked skWord prfWord role priv past seed s 0 i v fv).bind
      intro leaf tr1 ⟨fleaf, e1, ht1⟩
      have fauth : ∀ u ∈ vs.take Params.forsHeight, FromPast tr1 u := by
        intro u hu
        rw [ht1]
        exact (fvs u (List.mem_cons_of_mem _ (List.mem_of_mem_take hu))).mono
      apply (climb_chunkBacked skWord prfWord
        (fun h j p l r fl _ => forsParent_chunkBacked skWord prfWord role priv p seed s h j l r fl)
        (vs.take Params.forsHeight) 0 i tr1 leaf fleaf fauth).bind
      intro root tr2 ⟨froot, e2, ht2⟩
      have hdropLen : (vs.drop Params.forsHeight).length = is.length * (Params.forsHeight + 1) := by
        simp only [List.length_drop, List.length_cons, Nat.succ_mul] at hlen ⊢
        omega
      have fdrop : ∀ u ∈ vs.drop Params.forsHeight, FromPast tr2 u := by
        intro u hu
        rw [ht2, ht1]
        exact ((fvs u (List.mem_cons_of_mem _ (List.mem_of_mem_drop hu))).mono).mono
      apply (forest_chunkBacked skWord prfWord role priv seed s is (vs.drop Params.forsHeight) tr2 hdropLen fdrop).bind
      intro roots tr3 ⟨hrlen, froots, e3, ht3⟩
      refine ⟨by simp [hrlen], ?_,
        ⟨e1 ++ e2 ++ e3, by rw [ht3, ht2, ht1]; simp [List.append_assoc]⟩⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hmem
      · rw [ht3]; exact froot.mono
      · exact froots u hmem

private theorem recoverForest_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (sel : Stateless.Selection) (sig : List Node)
    (hnonempty : 0 < sel.indices.length)
    (hlen : sig.length = sel.indices.length * (Params.forsHeight + 1))
    (fsig : ∀ v ∈ sig, FromPast past v) :
    (Oracle.recoverForest (query role) seed sel sig).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.recoverForest Oracle.tweak
  apply (forest_chunkBacked skWord prfWord role priv seed sel.bottom sel.indices sig past hlen fsig).bind
  intro roots tr1 ⟨hrlen, froots, e1, ht1⟩
  have hpre : (paddedSeed seed ++
      statelessAddressBytes sel.bottom.position (.forsRoots sel.bottom.keypair.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes sel.bottom.position (.forsRoots sel.bottom.keypair.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  have hpos : 0 < roots.length := by omega
  have hr0 : FromPast tr1 roots[0] := froots roots[0] (List.getElem_mem hpos)
  refine ⟨fun _ => StopChunkBacked.of_fromPast hr0 (mem_stopChunks_at86_list _ roots hpre hpos),
    fun d => ⟨FromPast.last _ role _ d priv, ⟨e1 ++ [_], by rw [ht1, List.append_assoc]⟩⟩⟩

private theorem selection_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (past : Trace)
    (pk : StatefulPublicKey) (r : Node) (framed : Bytes) (fr : FromPast past r) :
    (Oracle.selection (query role) pk r framed).ChunkBackedPost skWord prfWord past
      (fun sel tr => sel.indices.length = Params.forsTrees ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.selection
  simp only [query, Bind.bind, Functor.map, Query.bind]
  refine ⟨fun _ => StopChunkBacked.of_fromPast fr (by
      simpa [List.append_assoc] using mem_stopChunks_head r _),
    fun inner => ?_⟩
  dsimp only
  have fr' : FromPast (past ++ [⟨role, r.val ++ pk.seed.val ++ pk.slRoot.val ++ framed, inner⟩]) r := fr.mono
  refine ⟨fun _ => StopChunkBacked.of_fromPast fr' (by
      simpa [List.append_assoc] using mem_stopChunks_head r _),
    fun d => ⟨by simp [Stateless.selectDigest, Stateless.digits, Params.forsTrees],
      ⟨[_, _], by rw [List.append_assoc]; rfl⟩⟩⟩

private theorem xmss_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (s : Stateless.Site) (msg : Node) (sig : List Node)
    (hlen : 35 ≤ sig.length) (fsig : ∀ v ∈ sig, FromPast past v) :
    (Oracle.xmss (query role) seed s msg sig).ChunkBackedPost skWord prfWord past
      (fun node tr => FromPast tr node ∧ ∃ extra, tr = past ++ extra) := by
  unfold Oracle.xmss Oracle.tweak
  have ftake : ∀ v ∈ sig.take 35, FromPast past v :=
    fun v hv => fsig v (List.mem_of_mem_take hv)
  apply (endpoints_chunkBacked skWord prfWord
    (fun c j p v fv => slStep_chunkBacked skWord prfWord role priv p seed s c j v fv)
    (Stateless.twDigits msg) (sig.take 35) 0 past ftake).bind
  intro tips tr1 ⟨htlen, ftips, e1, ht1⟩
  have htw : (Stateless.twDigits msg).length = 35 := Stateless.twDigits_length msg
  have hpos : 0 < tips.length := by
    have : (sig.take 35).length = 35 := List.length_take_of_le hlen
    omega
  have hpre : (paddedSeed seed ++
      statelessAddressBytes s.position (.wotsPk s.keypair.toUInt32)).length = 86 := by
    have hp : (paddedSeed seed).length = 64 := by simp [paddedSeed, seed.property]
    have ha : (statelessAddressBytes s.position (.wotsPk s.keypair.toUInt32)).length = 22 := rfl
    simp [hp, ha]
  have ht0 : FromPast tr1 tips[0] := ftips tips[0] (List.getElem_mem hpos)
  simp only [query, Bind.bind, Functor.map, Query.bind]
  refine ⟨fun _ => StopChunkBacked.of_fromPast ht0 (mem_stopChunks_at86_list _ tips hpre hpos),
    fun d => ?_⟩
  let row := Entry.mk role (paddedSeed seed ++ statelessAddressBytes s.position (.wotsPk s.keypair.toUInt32) ++ tips.flatMap Subtype.val) d
  have fleaf : FromPast (tr1 ++ [row]) (truncate16 d) := FromPast.last _ role _ d priv
  have fdrop : ∀ v ∈ sig.drop 35, FromPast (tr1 ++ [row]) v := by
    intro v hv
    rw [ht1]
    exact ((fsig v (List.mem_of_mem_drop hv)).mono).mono
  apply (climb_chunkBacked skWord prfWord
    (fun h j p l r fl _ => slParent_chunkBacked skWord prfWord role priv p seed s.position h j l r fl)
    (sig.drop 35) 0 s.keypair (tr1 ++ [row]) (truncate16 d) fleaf fdrop).mono
  intro node tr2 ⟨fn, e2, ht2⟩
  exact ⟨fn, ⟨e1 ++ [row] ++ e2, by rw [ht2, ht1]; simp [List.append_assoc]⟩⟩

private theorem signLayers_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (seed : Node) :
    ∀ (sites : List Stateless.Site) (msg : Node) (past : Trace),
      (Oracle.signLayers (query role) seed (seedNode skWord) msg sites).ChunkBackedPost
        skWord prfWord past (fun _ _ => True)
  | [], _, _ => trivial
  | s :: ss, msg, past => by
      simp only [Oracle.signLayers]
      apply (chains_chunkBacked skWord prfWord
        (fun c p => slSecret_chunkBacked skWord prfWord role priv p seed s c)
        (fun c j p v fv => slStep_chunkBacked skWord prfWord role priv p seed s c j v fv)
        (Stateless.twDigits msg) 0 past).bind
      intro vs tr1 ⟨hvlen, fvs, _, _⟩
      apply (path_chunkBacked skWord prfWord
        (fun i p => slLeaf_chunkBacked skWord prfWord role priv p seed s.position i)
        (fun h j p l r fl _ => slParent_chunkBacked skWord prfWord role priv p seed s.position h j l r fl)
        Params.xmssHeight 0 s.keypair tr1).bind
      intro auth tr2 ⟨_, fauth, e2, ht2⟩
      have hsigLen : 35 ≤ (vs ++ auth).length := by
        have htw : (Stateless.twDigits msg).length = 35 := Stateless.twDigits_length msg
        simp [hvlen, htw]
      have fsig : ∀ v ∈ vs ++ auth, FromPast tr2 v := by
        intro v hv
        rcases List.mem_append.mp hv with h1 | h2
        · rw [ht2]; exact (fvs v h1).mono
        · exact fauth v h2
      apply (xmss_chunkBacked skWord prfWord role priv tr2 seed s msg (vs ++ auth) hsigLen fsig).bind
      intro root tr3 _
      exact (signLayers_chunkBacked skWord prfWord role priv seed ss root tr3).bind
        (fun _ _ _ => trivial)

private theorem slSign_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (k : StatefulSecretKey) (hsk : k.skSeed = seedNode skWord) (hprf : k.skPrf = seedNode prfWord)
    (f : Bytes) (hf : 18 ≤ f.length) (rand : Option Node) :
    (Oracle.slSign (query role) k f rand).ChunkBackedPost skWord prfWord past
      (fun _ _ => True) := by
  unfold Oracle.slSign
  have hmin : 25 ≤ ((rand.getD k.publicKey.seed).val ++ f).length := by
    simp [(rand.getD k.publicKey.seed).property]; omega
  rw [hprf, hsk]
  apply (hmac_chunkBacked skWord prfWord role priv past 0 (Or.inl rfl) _ hmin).bind
  intro r tr1 ⟨fr, _, _⟩
  apply (selection_chunkBacked skWord prfWord role tr1 k.publicKey r f fr).bind
  intro sel tr2 ⟨hsel, _, _⟩
  have hmap : ∀ (is : List Nat) (p : Trace),
      (is.mapM (Oracle.forsOpen (query role) k.publicKey.seed (seedNode skWord) sel.bottom)).ChunkBackedPost
        skWord prfWord p
        (fun fs tr => fs.flatten.length = is.length * (Params.forsHeight + 1) ∧
          (∀ v ∈ fs.flatten, FromPast tr v) ∧ ∃ extra, tr = p ++ extra) := by
    intro is
    induction is with
    | nil => intro p; exact ⟨by simp, fun _ h => False.elim (List.not_mem_nil h), ⟨[], by simp⟩⟩
    | cons idx rest ih =>
        intro p
        simp only [List.mapM_cons]
        apply (forsOpen_chunkBacked skWord prfWord role priv p k.publicKey.seed sel.bottom idx).bind
        intro one trA ⟨h1, f1, e1, ht1⟩
        apply (ih trA).bind
        intro more trB ⟨h2, f2, e2, ht2⟩
        refine ⟨?_, ?_, ⟨e1 ++ e2, by rw [ht2, ht1, List.append_assoc]⟩⟩
        · simp only [List.flatten_cons, List.length_append, h1, h2, List.length_cons, Nat.succ_mul]
          omega
        · intro v hv
          simp only [List.flatten_cons, List.mem_append] at hv
          rcases hv with hmem | hmem
          · rw [ht2]; exact (f1 v hmem).mono
          · exact f2 v hmem
  apply (hmap sel.indices tr2).bind
  intro fs tr3 ⟨hflen, ffs, _, _⟩
  have hpos : 0 < sel.indices.length := by rw [hsel]; decide
  apply (recoverForest_chunkBacked skWord prfWord role priv tr3 k.publicKey.seed sel fs.flatten hpos hflen ffs).bind
  intro root tr4 _
  exact (signLayers_chunkBacked skWord prfWord role priv k.publicKey.seed sel.sites root tr4).bind
    (fun _ _ _ => trivial)

private theorem boundMessage_length {ctx : Bytes} {root : Node} {msg f : Bytes}
    (hok : boundMessage ctx root msg = .ok f) : 18 ≤ f.length := by
  unfold boundMessage at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · cases hok
      simp [root.property]; omega

private theorem sign_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (msg ctx : Bytes) (k : StatefulSecretKey)
    (hsk : k.skSeed = seedNode skWord) (hprf : k.skPrf = seedNode prfWord)
    (counter : Option UInt64) (rand : Option Node) :
    (Oracle.sign (query role) msg ctx k counter rand).ChunkBackedPost skWord prfWord past
      (fun _ _ => True) := by
  unfold Oracle.sign
  split
  · trivial
  · cases counter.bind (fun q => k.layout.select q.toNat) with
    | some loc =>
      cases hbm : boundMessage ctx k.publicKey.slRoot msg with
      | error _ => trivial
      | ok f =>
          exact sfSign_chunkBacked skWord prfWord role priv past k hsk hprf loc f
            (boundMessage_length hbm)
    | none =>
      cases hbm : boundMessage ctx k.publicKey.sfRoot msg with
      | error _ => trivial
      | ok f =>
          exact (slSign_chunkBacked skWord prfWord role priv past k hsk hprf f
            (boundMessage_length hbm) rand).bind (fun _ _ _ => trivial)

private theorem generateKey_chunkBacked (skWord prfWord : Fin SeedRange)
    (role : Phase) (priv : ordinary role = false) (past : Trace)
    (seed : Node) (l : Layout) :
    (Oracle.generateKey (query role) (seedNode skWord) (seedNode prfWord) seed l).ChunkBackedPost
      skWord prfWord past (fun k _ => k.skSeed = seedNode skWord ∧ k.skPrf = seedNode prfWord) := by
  unfold Oracle.generateKey
  apply (tree_chunkBacked skWord prfWord
    (fun i p => slLeaf_chunkBacked skWord prfWord role priv p seed ⟨4, 0⟩ i)
    (fun h j p l' r' fl _ => slParent_chunkBacked skWord prfWord role priv p seed ⟨4, 0⟩ h j l' r' fl)
    Params.xmssHeight 0 past).bind
  intro sl tr1 _
  let base : StatefulSecretKey := ⟨seedNode skWord, seedNode prfWord, l, ⟨seed, sl, seed⟩⟩
  apply (fxValue_chunkBacked skWord prfWord role priv base rfl l.depth Fxmss.root tr1).bind
  intro _ _ _
  exact ⟨rfl, rfl⟩

private theorem interact_chunkBacked (skWord prfWord : Fin SeedRange)
    (k : StatefulSecretKey) (hsk : k.skSeed = seedNode skWord) (hprf : k.skPrf = seedNode prfWord)
    (b : Budget) :
    ∀ (fuel : Nat) (t : Transcript) (prog : Program) (past : Trace),
      (interact k b fuel t prog).ChunkBackedPost skWord prfWord past (fun _ _ => True)
  | 0, _, _, _ => trivial
  | n + 1, t, .finish x, past => by
      simp only [interact]
      exact (Query.ChunkBackedPost.of_ordOnly (ordOnly_verify x.message x.signature x.context k.publicKey.bytes)).bind
        (fun _ _ _ => trivial)
  | n + 1, t, .hash bs next, past => by
      simp only [interact]
      split
      · trivial
      · exact (Query.ChunkBackedPost.of_ordOnly (OrdOnly.ask rfl (fun _ => .done _))).bind
          (fun d tr _ => interact_chunkBacked skWord prfWord k hsk hprf b n _ (next d) tr)
  | n + 1, t, .sign req next, past => by
      simp only [interact]
      split
      all_goals
        split
        · trivial
        · exact (sign_chunkBacked skWord prfWord .signing rfl _ req.message req.context k hsk hprf _ req.randomness).bind
            (fun ans tr _ => interact_chunkBacked skWord prfWord k hsk hprf b n _ (next ans) tr)

attribute [local irreducible] Oracle.generateKey

/-- Every private hash call in the full Bitcoin security game is backed by
    `skSeed`, `skPrf`, or an aligned `stopChunks` slice of an earlier private reply. -/
theorem game_chunkBacked
    (l : Layout) (b : Budget) (A : Adversary n) (e : Fin (2^384)) (r : Fin n) :
    (game l b A e r).ChunkBackedPost (splitSeed e).1 (splitSeed e).2.1 [] (fun _ _ => True) := by
  rw [← join_split_seed e, game_joinSeed_eq_seedGameProgram, split_join_seed]
  unfold seedGameProgram
  apply (generateKey_chunkBacked (splitSeed e).1 (splitSeed e).2.1 .keygen rfl [] _ l).bind
  intro k tr1 ⟨hkSk, hkPrf⟩
  apply (interact_chunkBacked (splitSeed e).1 (splitSeed e).2.1 k hkSk hkPrf b _ _ _ tr1).bind
  intro res tr2 _
  exact Query.ChunkBackedPost.of_ordOnly (ordOnly_finish k.publicKey res)

/-- Extract `StopChunkBacked` for every private row of any sampled run of a
    `ChunkBackedPost` program. -/
theorem sampled_chunkBacked_row {skWord prfWord : Fin SeedRange}
    {P : α → Trace → Prop} {p : Query α} {start last : Table}
    {out : α} {tr past : Trace}
    (backed : p.ChunkBackedPost skWord prfWord past P)
    (run : p.sample start = some (out, tr, last)) :
    ∀ {i : Nat} (hi : i < tr.length),
      ordinary tr[i].phase = false →
      StopChunkBacked skWord prfWord (past ++ tr.take i) tr[i].input := by
  induction p generalizing start past tr with
  | done v =>
      simp only [Query.sample, Option.some.injEq, Prod.mk.injEq] at run
      rcases run with ⟨_, rfl, _⟩
      intro i hi; simp at hi
  | ask role a next ih =>
      simp only [Query.sample] at run
      cases hans : start.answer a with
      | none => simp [hans] at run
      | some pair =>
          rcases pair with ⟨d, mid⟩
          simp only [hans, Bind.bind, Option.bind] at run
          cases htail : (next d).sample mid with
          | none => simp [htail] at run
          | some res =>
              rcases res with ⟨out', rest, last'⟩
              simp only [htail, Pure.pure, Option.some.injEq, Prod.mk.injEq] at run
              rcases run with ⟨rfl, rfl, rfl⟩
              intro i hi hpriv
              cases i with
              | zero =>
                  simpa using backed.1 hpriv
              | succ j =>
                  have hj : j < rest.length := by simpa using hi
                  have hrec := ih d (backed.2 d) htail hj hpriv
                  simpa [List.take_succ_cons, List.append_assoc] using hrec

/-- Every private row of a sampled Bitcoin game is `StopChunkBacked` at its
    exact chronological prefix. -/
theorem sampled_game_private_row_stopChunkBacked
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {out : Output} {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[], ds⟩ = some (out, tr, last))
    {i : Nat} (hi : i < tr.length)
    (priv : ordinary tr[i].phase = false) :
    StopChunkBacked (splitSeed e).1 (splitSeed e).2.1 (tr.take i) tr[i].input := by
  simpa using sampled_chunkBacked_row (game_chunkBacked l b A e r) run hi priv

end Shrincs.Security.ROM.FirstHidden
