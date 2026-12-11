import Scheme.PythonVerifier
import Scheme.PythonBase2b
import Proofs.EndpointSecurity
import Proofs.SignatureCodec
import Proofs.Signing
import Proofs.AuditedGame

namespace Shrincs.PythonVerifier
set_option maxRecDepth 4096

private theorem width_range (d : Nat) (_ : 0 < d) :
    1 ≤ (min d 64+7)/8 ∧ (min d 64+7)/8 ≤ 8 := by omega

private theorem index_limit (body : Bytes) (d : Nat) (large : 64 ≤ d) :
    fromBytes (slice body 16 (16+(min d 64+7)/8)) < 2^d := by
  have len : (slice body 16 (16+(min d 64+7)/8)).length ≤ 8 := by
    simp [slice,Nat.min_eq_right large,Nat.min_le_left]
  have raw := (beBytes_read (slice body 16 (16+(min d 64+7)/8))).1
  have h := Nat.pow_le_pow_right (n := 256) (by decide : 0 < 256) len
  exact Nat.lt_of_lt_of_le raw (Nat.le_trans h
    (show 256^8 ≤ 2^d from Nat.le_trans (by decide : 256^8 ≤ 2^64)
      (Nat.pow_le_pow_right (by decide : (0:Nat)<2) large)))

/-- The extra range check and the split-at-offset length check in SHRINCS
    Python give exactly the same acceptance condition as parseStateful. -/
private theorem header_lengths (body : Bytes) (d : Nat) (lo : 0 < d) (hi : d ≤ 255) :
    let w := (min d 64+7)/8
    (548 ≤ body.length+1 ∧ body.length+1 ≤ 4619 ∧
      (body.drop (16+w)).length = 2+512+d*16) ↔
      body.length = 16+w+2+512+16*d := by
  intro w
  have wr : 1 ≤ w ∧ w ≤ 8 := width_range d lo
  simp only [List.length_drop]
  omega

theorem stateful_header (indicator : UInt8) (body : Bytes) :
    stateful indicator body = parseStateful (indicator::body) := by
  let d := 255-indicator.toNat
  let w := (min d 64+7)/8
  have pos : indicator ≠ 255 ↔ 0 < d := by
    have h := UInt8.toNat_lt indicator
    have eq : indicator = 255 ↔ indicator.toNat = 255 := by
      constructor
      · intro h; simp [h]
      · intro h; apply UInt8.toNat_inj.mp; exact h
    rw [ne_eq,eq]
    dsimp [d]
    omega
  have dh : d ≤ 255 := by omega
  have slices : slice body 16 (16+w) = (body.drop 16).take w := by simp [slice]
  have check : (!(d < 64 && fromBytes (slice body 16 (16+w)) ≥ 2^d)) =
      decide (fromBytes ((body.drop 16).take w) < 2^d) := by
    by_cases small : d < 64
    · rw [← slices]
      simp only [small,decide_true,Bool.true_and]
      by_cases ok : fromBytes (slice body 16 (16+w)) < 2^d
      · simp [ok,Nat.not_le_of_gt ok]
      · simp [ok,Nat.le_of_not_gt ok]
    · have bound := index_limit body d (by omega)
      rw [← slices]
      simp [small,bound,w]
  by_cases zero : 0 < d
  · have ind := pos.mpr zero
    have sameLengths := header_lengths body d zero dh
    by_cases len : body.length = 16+w+2+512+16*d
    · obtain ⟨low,high,tail⟩ := sameLengths.mpr len
      change (body.drop (16+w)).length = 2+512+d*16 at tail
      unfold stateful parseStateful
      simp only [Params.fxmssHeight,Params.indexBits,Params.chainBytes,Params.chainCount]
      simp only [show 255 - indicator.toNat = d from rfl,show (min d 64+7)/8 = w from rfl]
      rw [check]
      simp only [zero,tail,len,slices,List.splitAt_eq,guard,beq_iff_eq,bne_iff_ne,
        ite_true,bind,Option.bind,pure]
      have bounds : 548 ≤ 16 + (w + (514 + (16*d+1))) ∧ 16 + (w + (514 + (16*d+1))) ≤ 4619 := by omega
      by_cases acceptedIndex : fromBytes (List.take w (List.drop 16 body)) < 2^d <;>
        cases (sized 16 (body.take 16)).toOption <;>
        simp [acceptedIndex,slice,List.drop_drop,Nat.add_assoc,ind,bounds] <;> rfl
    · by_cases bounds : 548 ≤ body.length + 1 ∧ body.length + 1 ≤ 4619
      · have bad : (body.drop (16+w)).length ≠ 2+512+d*16 := fun h =>
          len (sameLengths.mp ⟨bounds.1,bounds.2,h⟩)
        unfold stateful parseStateful
        simp only [Params.fxmssHeight,Params.indexBits,Params.chainBytes,Params.chainCount]
        simp only [show 255 - indicator.toNat = d from rfl,show (min d 64+7)/8 = w from rfl]
        simp only [zero,bounds.1,bounds.2,bad,len,guard,bne_iff_ne,beq_iff_eq,
          decide_true,Bool.true_and,ite_true,ite_false]
        by_cases index : 64 ≤ d ∨ fromBytes (slice body 16 (16+w)) < 2^d <;>
          simp [index,ind] <;> rfl
      · unfold stateful parseStateful
        simp only [Params.fxmssHeight,Params.indexBits,Params.chainBytes,Params.chainCount]
        simp only [show 255 - indicator.toNat = d from rfl,show (min d 64+7)/8 = w from rfl]
        have no : (decide (548 ≤ body.length+1) && decide (body.length+1 ≤ 4619)) ≠ true := by
          simpa using bounds
        simp only [zero,no,len,guard,bne_iff_ne,beq_iff_eq,ite_true,ite_false,Bool.false_eq_true]
        simp [ind]
        rfl
  · have top : indicator = 255 := Classical.byContradiction (fun h => zero (pos.mp h))
    subst indicator
    have zeroDepth : 255 - (255:UInt8).toNat = 0 := by decide
    simp only [stateful,parseStateful,Params.fxmssHeight,zeroDepth]
    rfl

private theorem key_len {bytes k} (h : StatefulPublicKey.parse bytes = some k) : bytes.length = 48 := by
  simp only [StatefulPublicKey.parse,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨seed,hs,sl,hsl,sf,hsf,_⟩ := h
  unfold sized at hsf
  split at hsf
  · rename_i len
    rw [List.length_drop] at len
    omega
  · cases hsf

theorem climb_eq [HashSemantics] (seed : Node) (p : Position) (node : Node) (path : List Node)
    (bound : path.length ≤ p.location.depth) :
    climb seed p 0 node path = rootFromPath evalHash seed p node path := by
  have loop (level : Nat) (v : Node) (xs : List Node) (valid : level + xs.length ≤ p.location.depth) :
      climb seed p level v xs =
        Fxmss.foldPath evalHash seed ⟨p.location.depth-level,p.index.toNat >>> level⟩ v xs := by
    induction xs generalizing level v with
    | nil => rfl
    | cons sibling xs ih =>
      have next : level+1+xs.length ≤ p.location.depth := by simp at valid; omega
      have depth : p.location.depth-level-1 = p.location.depth-(level+1) := by omega
      have height : 255-(p.location.depth-level-1) = p.height.toNat+level+1 := by
        have small := p.height.toNat_lt
        dsimp only [Position.location] at valid ⊢
        simp only [List.length_cons] at valid
        omega
      have index : (p.index.toNat >>> level) / 2 = p.index.toNat >>> (level+1) := by
        simp [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.pow_succ]
      have idBind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
      simp only [climb,Fxmss.foldPath,Location.position,height,idBind]
      have shift : ((p.index.toNat >>> level) >>> 1) = (p.index.toNat >>> level) / 2 := by
        simp [Nat.shiftRight_eq_div_pow]
      simp only [shift,depth,index]
      split <;> exact ih _ _ next
  rw [Fxmss.wire_fold seed p node path bound]
  simpa [Position.location] using loop 0 node path (by simpa using bound)

private theorem python_position (p : Position) :
    beBytes 1 p.height.toNat ++ beBytes 8 p.index.toNat = p.bytes := by
  simp [beBytes,Position.bytes,LeanSVM.Sha256.u64ToBeBytes,← UInt8.toNat_inj,
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]

theorem stateful_message_eq [HashSemantics] (r seed root : Node) (p : Position) (msg : Bytes) :
    statefulMessage r seed root p msg = messageHash evalHash r seed root p msg := by
  unfold statefulMessage
  rw [python_position]
  rfl

theorem stateful_grind_eq [HashSemantics] (seed : Node) (p : Position) (m : Digest) (c : UInt16) :
    statefulGrind seed p m c = grindHash evalHash seed p m c := by
  have counter : beBytes 2 c.toNat = [(c >>> 8).toUInt8,c.toUInt8] := by
    simp [beBytes,← UInt8.toNat_inj,Nat.shiftRight_eq_div_pow]
  unfold statefulGrind grindHash grindInput paddedSeed
  rw [counter]
  rfl

private theorem range_chain (f : Nat → Node → Node) (start count : Nat) (v : Node) :
    (List.range' start count).foldl (fun x j => f j x) v =
      WotsC.walk (m := Id) f start v count := by
  induction count generalizing start v with
  | zero => rfl
  | succ n ih => simp only [List.range'_succ,List.foldl_cons,WotsC.walk,bind]; apply ih

private theorem chain_eq [HashSemantics] (seed : Node) (p : Position) (i j : Nat) (x : Node) :
    chainToEnd seed p i j x =
      WotsC.walk (chainHash evalHash seed p i.toUInt32 ∘ Nat.toUInt32) j x (WotsC.remaining j) := by
  unfold chainToEnd WotsC.remaining
  exact range_chain _ _ _ _

private theorem tips_eq [HashSemantics] (seed : Node) (p : Position) (i : Nat)
    (ds : List Nat) (xs : List Node) :
    tips seed p i ds xs =
      WotsC.endpoints (fun c s => chainHash evalHash seed p c.toUInt32 s.toUInt32) i ds xs := by
  induction ds generalizing i xs with
  | nil => rfl
  | cons d ds ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [tips,List.zip_cons_cons,List.zipIdx_cons,List.map_cons,WotsC.endpoints,Security.Shared.id_bind,Security.Shared.id_pure,chain_eq]
      simpa only [tips,chain_eq,Function.comp_def] using congrArg (fun tail => _ :: tail) (ih (i+1) xs)

theorem recoverWots_eq [HashSemantics] (seed : Node) (p : Position) (m : Digest)
    (c : UInt16) (xs : List Node) (size : xs.length = 32) :
    recoverWots seed p m c xs = WotsC.recover evalHash seed p m c xs := by
  let word := statefulGrind seed p m c
  let digits := word.val.flatMap fun b => [b.toNat / 16,b.toNat % 16]
  have hw : wotsDigits word = if digits.sum = 240 then some digits else none := rfl
  have dl : digits.length = 32 := by
    have helper (bs : Bytes) : (bs.flatMap fun b => [b.toNat / 16,b.toNat % 16]).length = 2*bs.length := by
      induction bs with
      | nil => rfl
      | cons b bs ih => simp [List.flatMap_cons,ih]; omega
    exact (helper word.val).trans (by rw [word.property])
  have tipsLen (step : Nat → Nat → Node → Id Node) {ds vs} (same : ds.length = vs.length) (i : Nat) :
      (WotsC.endpoints step i ds vs : List Node).length = ds.length := by
    induction ds generalizing vs i with
    | nil => rfl
    | cons d ds ih =>
      cases vs with
      | nil => simp at same
      | cons x vs =>
        have h := ih (by simpa using same) (i+1)
        change (WotsC.walk (step i) d x (WotsC.remaining d) :: WotsC.endpoints step (i+1) ds vs).length = _
        simp [h]
  let τ := WotsC.endpoints (fun a b => chainHash evalHash seed p a.toUInt32 b.toUInt32) 0 digits xs
  have ss : (τ.flatMap Subtype.val).length = Params.chainBytes := by
    have len : τ.length = 32 := (tipsLen _ (dl.trans size.symm) 0).trans dl
    rw [nodes_length,len]
    decide
  unfold recoverWots WotsC.recover
  rw [← stateful_grind_eq]
  have idBind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
  simp only [idBind]
  rw [hw]
  by_cases valid : digits.sum = 240
  · simp only [show ((statefulGrind seed p m c).val.flatMap fun b => [b.toNat/16,b.toNat%16]) =
      digits from rfl,valid,ne_eq,not_true_eq_false,ite_false,ite_true,tips_eq,dl,size,bne_self_eq_false,Bool.false_eq_true,Security.Shared.id_pure]
    simp only [show (List.flatMap Subtype.val
        (WotsC.endpoints (fun a b => chainHash evalHash seed p a.toUInt32 b.toUInt32) 0 digits xs : List Node)).length =
          Params.chainBytes from ss,sized,↓reduceDIte]
    rfl
  · simp [show ((statefulGrind seed p m c).val.flatMap fun b => [b.toNat/16,b.toNat%16]) =
      digits from rfl,valid,pure]


/-- Reading consecutive windows from the left is equivalent to the existing
    right-aligned digit extraction, even when a byte ends inside a digit. -/
theorem base_windows_eq (bytes : Bytes) (bits count : Nat) (enough : count*bits ≤ 8*bytes.length) :
    baseWindows bytes bits count =
      Stateless.digits (fromBytes bytes >>> (8*bytes.length-count*bits)) bits count := by
  unfold baseWindows Stateless.digits
  apply List.ext_getElem
  · simp
  · intro i il _ 
    have small : i < count := by simpa using il
    have split : i+1+(count-1-i) = count := by omega
    have weight : (i+1)*bits+bits*(count-1-i) = count*bits := by
      rw [Nat.mul_comm bits,← Nat.add_mul,split]
    have sh : 8*bytes.length-(i+1)*bits =
        (8*bytes.length-count*bits)+bits*(count-1-i) := by omega
    simp [List.getElem_reverse,Nat.shiftRight_add,sh]

/-- The pinned source loop gives the exact nibble sequence used by this
    verifier's stateful WOTS+C recovery on every 16-byte grind output. -/
theorem stateful_source_digits (word : Node) :
    PythonBase2b.run word.val 4 32 =
      word.val.flatMap (fun b => [b.toNat/16,b.toNat%16]) :=
  PythonBase2b.run_four_node word

private theorem digits_fold_start (width : Nat) (xs : List Nat) (start : Nat) :
    xs.foldl (fun value digit => value * 2^width + digit) start =
      start * (2^width)^xs.length + PythonBase2b.digitsNumber width xs := by
  induction xs generalizing start with
  | nil => simp [PythonBase2b.digitsNumber]
  | cons x xs ih =>
    have head : PythonBase2b.digitsNumber width (x::xs) =
        x * (2^width)^xs.length + PythonBase2b.digitsNumber width xs := by
      simpa only [PythonBase2b.digitsNumber,List.foldl_cons,Nat.zero_mul,Nat.zero_add]
        using ih x
    rw [List.foldl_cons,ih]
    rw [head]
    simp [Nat.pow_succ,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc,Nat.mul_comm]

private theorem digits_number_radix (width : Nat) (xs : List Nat) :
    PythonBase2b.digitsNumber width xs = Security.radixValue (2^width) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [PythonBase2b.digitsNumber,List.foldl_cons,Security.radixValue]
    rw [digits_fold_start,ih]
    simp [Nat.mul_comm]

/-- The pinned Python refill loop and the Lean bit-window model agree for
    every 17-byte input to the ten 13-bit FORS index parser. -/
theorem source_fors_windows (bytes : Bytes) (length : bytes.length = 17) :
    PythonBase2b.run bytes 13 10 = baseWindows bytes 13 10 := by
  let value := fromBytes bytes >>> 6
  have valueBound : value < 2^130 := by
    have raw := (beBytes_read bytes).1
    rw [length] at raw
    change fromBytes bytes < 2^136 at raw
    simp only [value,Nat.shiftRight_eq_div_pow,show 2^6 = 64 by decide]
    omega
  have windows := base_windows_eq bytes 13 10 (by rw [length]; decide)
  simp only [length,show 8*17-10*13 = 6 by decide] at windows
  rw [windows]
  apply PythonBase2b.digitsNumber_injective 13
  · simp only [PythonBase2b.run_length,Stateless.digits_length]
  · simpa only [PythonBase2b.run] using PythonBase2b.run_values_bounded bytes 13 10
  · intro d hd
    unfold Stateless.digits at hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
    exact Nat.mod_lt _ (by decide)
  · rw [PythonBase2b.run_thirteen_value bytes length,digits_number_radix]
    have decoded := Security.radix_digits value 13 10
    rw [show (2^13)^10 = 2^130 by decide,Nat.mod_eq_of_lt valueBound] at decoded
    simpa [value,Nat.shiftRight_eq_div_pow] using decoded.symm

/-- The pinned source loop and bit-window model agree on every full-byte
    sequence of 4-bit windows. This covers the 32-digit WOTS message case. -/
theorem source_four_windows (bytes : Bytes) :
    PythonBase2b.run bytes 4 (2*bytes.length) =
      baseWindows bytes 4 (2*bytes.length) := by
  have windows := base_windows_eq bytes 4 (2*bytes.length) (by omega)
  have shift : 8*bytes.length - 2*bytes.length*4 = 0 := by omega
  simp only [shift,Nat.shiftRight_zero] at windows
  rw [windows]
  apply PythonBase2b.digitsNumber_injective 4
  · simp only [PythonBase2b.run_length,Stateless.digits_length]
  · simpa only [PythonBase2b.run] using
      PythonBase2b.run_values_bounded bytes 4 (2*bytes.length)
  · intro d hd
    unfold Stateless.digits at hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
    exact Nat.mod_lt _ (by decide)
  · have acc := PythonBase2b.run_accumulator bytes 4 (2*bytes.length)
    rw [PythonBase2b.fold_four_pairs] at acc
    unfold PythonBase2b.Accumulator at acc
    simp only [PythonBase2b.readPrefix_full] at acc
    simp at acc
    have num : PythonBase2b.digitsNumber 4
        (PythonBase2b.run bytes 4 (2*bytes.length)) = fromBytes bytes := by
      rw [PythonBase2b.run_four]
      exact acc.symm
    rw [num,digits_number_radix]
    have decoded := Security.radix_digits (fromBytes bytes) 4 (2*bytes.length)
    have bound : fromBytes bytes < (2^4)^(2*bytes.length) := by
      have raw := (beBytes_read bytes).1
      have pow : (2^4)^(2*bytes.length) = 256^bytes.length := by
        rw [show (256:Nat) = 2^8 by decide,← Nat.pow_mul,← Nat.pow_mul]
        congr 1
        omega
      rw [pow]
      exact raw
    rw [Nat.mod_eq_of_lt bound] at decoded
    exact decoded.symm

/-- The pinned WOTS-TW checksum extracts three 4-bit digits from two bytes. -/
theorem source_checksum_windows (bytes : Bytes) (length : bytes.length = 2) :
    PythonBase2b.run bytes 4 3 = baseWindows bytes 4 3 := by
  have full := source_four_windows bytes
  rw [length] at full
  have short := congrArg (List.take 3) full
  change (PythonBase2b.run bytes 4 (3+1)).take 3 =
    (baseWindows bytes 4 4).take 3 at short
  rw [PythonBase2b.run_succ_take] at short
  simpa [baseWindows,List.range_succ] using short

/-- Stateless digest parsing with the source-shaped Python 13-bit loop. -/
def sourceStatelessSelection [HashSemantics] (pk : StatefulPublicKey)
    (r : Node) (msg : Bytes) : Stateless.Selection :=
  let inner := evalHash (r.val ++ pk.seed.val ++ pk.slRoot.val ++ msg)
  let d := (evalHash (r.val ++ pk.seed.val ++ inner.val ++ List.replicate 4 0)).val
  let localIndices := PythonBase2b.run (slice d 0 17) 13 10
  ⟨localIndices.mapIdx (fun j i => j*8192+i),
    fromBytes (slice d 17 22) % 2^36,
    fromBytes (slice d 22 24) % 512⟩

theorem source_stateless_selection_eq [HashSemantics]
    (pk : StatefulPublicKey) (r : Node) (msg : Bytes) :
    sourceStatelessSelection pk r msg = statelessSelection pk r msg := by
  let d := (evalHash (r.val ++ pk.seed.val ++
    (evalHash (r.val ++ pk.seed.val ++ pk.slRoot.val ++ msg)).val ++
    List.replicate 4 0)).val
  have length : (slice d 0 17).length = 17 := by
    simp [slice,d,(evalHash _).property]
  simp only [sourceStatelessSelection,statelessSelection]
  rw [source_fors_windows (slice d 0 17) length]

theorem stateless_selection_eq [HashSemantics] (pk : StatefulPublicKey) (r : Node) (msg : Bytes) :
    statelessSelection pk r msg = Stateless.select pk r msg := by
  unfold statelessSelection
  let digest := evalHash (r.val ++ pk.seed.val ++
    (evalHash (r.val ++ pk.seed.val ++ pk.slRoot.val ++ msg)).val ++ List.replicate 4 0)
  have len : (slice digest.val 0 17).length = 17 := by simp [slice,digest.property]
  change Stateless.Selection.mk ((baseWindows (slice digest.val 0 17) 13 10).mapIdx _) _ _ = _
  rw [base_windows_eq _ _ _ (by rw [len]; decide),len]
  simp [Stateless.select,Stateless.selectDigest,slice,digest]

private theorem indexed_climb_eq (branch : Merkle.Branch) (i j : Nat) (v : Node) (xs : List Node) :
    climbIndexed branch i j v xs = Merkle.climb branch j (i >>> j) v xs := by
  induction xs generalizing j v with
  | nil => rfl
  | cons s xs ih =>
    have up : (i >>> j)/2 = i >>> (j+1) := by
      simp [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.pow_succ]
    have two := Nat.mod_lt (i >>> j) (show 0 < 2 by decide)
    by_cases even : (i >>> j)%2 = 0
    · have odd : (i >>> j)%2 ≠ 1 := by omega
      simp only [climbIndexed,Merkle.climb,even,ite_true,up]
      exact ih ..
    · have odd : (i >>> j)%2 = 1 := by omega
      simp only [climbIndexed,odd,ite_true,Merkle.climb,up]
      exact ih ..

theorem fors_roots_eq [HashSemantics] (seed : Node) (site : Stateless.Site) (indices : List Nat)
    (sig : List Node) :
    pythonForsRoots seed site indices sig = Stateless.forsRoots seed site indices sig := by
  induction indices generalizing sig with
  | nil => rfl
  | cons i is ih =>
    cases sig with
    | nil => rfl
    | cons s ss =>
      simp only [pythonForsRoots,Stateless.forsRoots,climbFors,indexed_climb_eq,Nat.shiftRight_zero,ih,Params.forsHeight]
      rfl

theorem fors_recovery_eq [HashSemantics] (seed : Node) (site : Stateless.Site) (indices : List Nat)
    (sig : List Node) :
    recoverFors seed site indices sig = Stateless.forsRecover seed site indices sig := by
  rw [recoverFors,fors_roots_eq]
  rfl

private theorem tw_indices_eq (msg : Node) : twIndices msg = Stateless.twDigits msg := by
  unfold twIndices Stateless.twDigits
  rw [base_windows_eq _ _ _ (by rw [msg.property]; decide),msg.property]
  rfl

theorem recoverTW_eq [HashSemantics] (seed : Node) (site : Stateless.Site) (msg : Node) (sig : List Node) :
    recoverTW seed site msg sig = Stateless.twRecover seed site msg sig := by
  have chain (i j : Nat) (v : Node) : twChain seed site i j v =
      WotsC.walk (Stateless.chainStep seed site i) j v (WotsC.remaining j) :=
    range_chain _ _ _ _
  have fold (i : Nat) (ds : List Nat) (vs : List Node) :
      ((ds.zip vs).zipIdx i).map (fun ((d,v),j) => twChain seed site j d v) =
        WotsC.endpoints (Stateless.chainStep seed site) i ds vs := by
    induction ds generalizing i vs with
    | nil => rfl
    | cons d ds ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
        simp only [List.zip_cons_cons,List.zipIdx_cons,List.map_cons,WotsC.endpoints,
          Security.Shared.id_bind,Security.Shared.id_pure,chain]
        exact congrArg (_ :: ·) (by simpa only [chain] using ih (i+1) vs)
  simp only [recoverTW,Stateless.twRecover,tw_indices_eq,fold]
  rfl

theorem xmss_recovery_eq [HashSemantics] (seed : Node) (site : Stateless.Site) (msg : Node) (sig : List Node) :
    recoverXmss seed site msg sig = Stateless.xmssRecover seed site msg sig := by
  simp only [recoverXmss,Stateless.xmssRecover,indexed_climb_eq,recoverTW_eq,Nat.shiftRight_zero]
  rfl

private theorem hypertree_from [HashSemantics] (seed : Node) (tree leaf : Nat)
    (n layer : Nat) (msg : Node) (sig : List Node) :
    hypertree seed n layer (tree/512^layer)
      ((if layer = 0 then leaf else tree/512^(layer-1))%512) msg sig =
      Stateless.recoverLayers seed msg sig ((List.range' layer n).map (Stateless.layerSite tree leaf)) := by
  induction n generalizing layer msg sig with
  | zero => rfl
  | succ n ih =>
    have nextTree : (tree/512^layer) >>> 9 = tree/512^(layer+1) := by
      simp [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.pow_succ]
    simp only [hypertree,xmss_recovery_eq,List.range'_succ,List.map_cons,Stateless.recoverLayers,nextTree]
    exact ih (layer+1) _ (sig.drop 44)

theorem verify_stateless_eq [HashSemantics] (key : StatefulPublicKey) (msg : Bytes) (s : Stateless.Signature) :
    verifyStateless key msg s = Stateless.verify key msg s := by
  simp only [verifyStateless,Stateless.verify,stateless_selection_eq,fors_recovery_eq]
  let sel := Stateless.select key s.r msg
  have leaf : sel.leaf % 512 = sel.leaf := by
    apply Nat.mod_eq_of_lt
    exact Nat.mod_lt _ (by decide)
  have fold := hypertree_from key.seed sel.tree sel.leaf 5 0
    (Stateless.forsRecover key.seed sel.bottom sel.indices s.fors.val) s.ht.val
  simp only [Nat.pow_zero,Nat.div_one,ite_true,leaf] at fold
  rw [fold]
  rfl


private theorem last_field {α : Type} (body : List α) (first middle final : Nat)
    (valid : body.length = first+middle+final) :
    (((body.drop first).drop middle).take final) = (body.drop first).drop middle := by
  apply List.take_of_length_le
  simp only [List.length_drop,valid]
  omega

theorem stateless_fields_eq (body : Bytes) :
    statelessFields body = parseStatelessBody body := by
  by_cases exactSize : body.length = 5776
  · have valid : body.length = 16+2240+3520 := exactSize.trans (by decide +kernel)
    simp only [statelessFields,parseStatelessBody,List.splitAt_eq,last_field body 16 2240 3520 valid]
  · have fails : (guard ((body.length == 5776) = true) : Option Unit) = none := by
      simp [guard,exactSize]
      rfl
    simp only [statelessFields,parseStatelessBody,fails,bind,Option.bind]

-- The input bound is the type annotation of shrincs_verify in the pinned file.
theorem verify_translation [HashSemantics] (msg sig ctx pk : Bytes)
    (bounded : msg.length ≤ Params.maxMessageBytes) :
    PythonVerifier.verify msg sig ctx pk = Shrincs.verify msg sig ctx pk := by
  cases sig with
  | nil =>
    cases hp : StatefulPublicKey.parse pk <;>
      by_cases h : ctx.length > 255 <;> by_cases hk : pk.length = 48 <;>
      simp [PythonVerifier.verify,Shrincs.verify,verifyStateful,verifyStatefulWith,parseStateful,h,hk,hp,Id.run]
  | cons indicator body =>
    by_cases tooLong : ctx.length > 255
    · by_cases stateless : indicator = 255 <;>
        cases hk : StatefulPublicKey.parse pk <;>
        simp [PythonVerifier.verify,Shrincs.verify,tooLong,stateless,verifyStateful,verifyStatefulWith,boundMessage,hk]
    · cases hp : StatefulPublicKey.parse pk with
      | none =>
        by_cases stateless : indicator = 255 <;>
          simp [PythonVerifier.verify,Shrincs.verify,tooLong,stateless,verifyStateful,verifyStatefulWith,hp]
      | some key =>
        have valid := key_len hp
        by_cases stateless : indicator = 255
        · subst indicator
          simp [PythonVerifier.verify,Shrincs.verify,tooLong,hp,valid,boundMessage,Nat.not_lt_of_ge bounded,
            stateless_fields_eq]
          cases parseStatelessBody body <;> simp [verify_stateless_eq,Id.run]
        · simp [PythonVerifier.verify,Shrincs.verify,tooLong,hp,valid,stateless,verifyStateful,verifyStatefulWith,
            stateful_header,boundMessage,Nat.not_lt_of_ge bounded]
          cases hs : parseStateful (indicator::body) with
          | none => rfl
          | some s =>
            have fit := (stateful_bytes_parsed hs).1.2.2.2
            change s.path.length = s.position.location.depth at fit
            have chains : s.chains.length = 32 := (stateful_bytes_parsed hs).1.2.2.1
            simp only [stateful_message_eq,recoverWots_eq _ _ _ _ _ chains,climb_eq _ _ _ _ (Nat.le_of_eq fit)]
            rfl

end Shrincs.PythonVerifier
