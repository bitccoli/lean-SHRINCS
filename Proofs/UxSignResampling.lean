import Proofs.AddressOracle
import Proofs.TableAwayCoupling
import Proofs.SignCache

namespace Shrincs.Security.Work
open Shared Replay Oracle ROM.FirstHidden
set_option maxRecDepth 4096

/-- Byte-level structural signature shared by every key-generation hash input:
    bytes 16 and 48 lie inside the 48-byte zero padding of `paddedSeed`, and
    byte 73 is the compressed ADRS role tag, which is never the `.grind` tag 22. -/
def IsKeygenInput (a : Bytes) : Prop :=
  a[16]? = some 0 ∧ a[48]? = some 0 ∧ ∃ tag : UInt8, a[73]? = some tag ∧ tag ≠ 22

private theorem padded_getElem?_16 (seed : Node) (tail : Bytes) :
    (paddedSeed seed ++ tail)[16]? = some 0 := by
  have h1 : (paddedSeed seed).length = 64 := by simp [paddedSeed,seed.property]
  rw [List.getElem?_append_left (by omega)]
  unfold paddedSeed
  rw [List.getElem?_append_right (by simp [seed.property])]
  simp [seed.property]

private theorem padded_getElem?_48 (seed : Node) (tail : Bytes) :
    (paddedSeed seed ++ tail)[48]? = some 0 := by
  have h1 : (paddedSeed seed).length = 64 := by simp [paddedSeed,seed.property]
  rw [List.getElem?_append_left (by omega)]
  unfold paddedSeed
  rw [List.getElem?_append_right (by simp [seed.property])]
  simp [seed.property]

private theorem packAddress_getElem?_9 (p : Position) (f : AddressFields) (tail : Bytes) :
    (packAddress p f ++ tail)[9]? = some f.tag := by
  have hp : p.bytes.length = 9 := by
    simp [Position.bytes,LeanSVM.Sha256.u64ToBeBytes]
  unfold packAddress
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega)]
  simp [hp]

private theorem addressed_keygen_input (seed : Node) (p : Position) (f : AddressFields)
    (tail : Bytes) (notGrind : f.tag ≠ 22) :
    IsKeygenInput (paddedSeed seed ++ packAddress p f ++ tail) := by
  have hpad : (paddedSeed seed).length = 64 := by simp [paddedSeed,seed.property]
  refine ⟨?_,?_,f.tag,?_,notGrind⟩
  · rw [List.append_assoc]; exact padded_getElem?_16 seed _
  · rw [List.append_assoc]; exact padded_getElem?_48 seed _
  · rw [List.append_assoc,List.getElem?_append_right (by omega)]
    simpa [hpad] using packAddress_getElem?_9 p f tail

private theorem stateful_keygen_input (seed : Node) (p : Position) (r : StatefulRole)
    (tail : Bytes) (notGrind : r.fields.tag ≠ 22) :
    IsKeygenInput (paddedSeed seed ++ addressBytes p r ++ tail) :=
  addressed_keygen_input seed p r.fields tail notGrind

private theorem stateless_keygen_input (seed : Node) (p : Position) (r : StatelessRole)
    (tail : Bytes) (notGrind : r.fields.tag ≠ 22) :
    IsKeygenInput (paddedSeed seed ++ statelessAddressBytes p r ++ tail) :=
  addressed_keygen_input seed p r.fields tail notGrind

private theorem inputs_pure_nil (H : Bytes → Digest) (v : α) :
    inputs H (pure v : Query α) = [] := rfl

private theorem inputs_query_map (H : Bytes → Digest) (r : Phase) (f : Digest → α) (x : Bytes) :
    inputs H (f <$> query r x) = [x] := by
  simp [inputs,Query.audit,query,Functor.map,Query.bind]

private theorem inputs_bind_mem {H : Bytes → Digest} {p : Query α} {f : α → Query β} {a : Bytes}
    (h : a ∈ inputs H (p >>= f)) :
    a ∈ inputs H p ∨ a ∈ inputs H (f (p.read H)) := by
  rw [inputs_bind] at h
  exact List.mem_append.mp h

private theorem inputs_mapM_mem {H : Bytes → Digest} {xs : List α} {f : α → Query β} {a : Bytes}
    (h : a ∈ inputs H (xs.mapM f)) :
    ∃ x ∈ xs, a ∈ inputs H (f x) := by
  induction xs with
  | nil =>
      change a ∈ [] at h
      cases h
  | cons x xs ih =>
      simp only [List.mapM_cons] at h
      rcases inputs_bind_mem h with head | rest
      · exact ⟨x,List.mem_cons_self,head⟩
      · rcases inputs_bind_mem rest with tail | done
        · obtain ⟨y,hy,ha⟩ := ih tail
          exact ⟨y,List.mem_cons_of_mem _ hy,ha⟩
        · change a ∈ [] at done
          cases done

private theorem inputs_walk_mem {H : Bytes → Digest} {step : Nat → Node → Query Node}
    {start : Nat} {v : Node} {n : Nat} {a : Bytes}
    (h : a ∈ inputs H (WotsC.walk step start v n))
    (all : ∀ i x b, b ∈ inputs H (step i x) → IsKeygenInput b) :
    IsKeygenInput a := by
  induction n generalizing start v with
  | zero =>
      change a ∈ [] at h
      cases h
  | succ n ih =>
      simp only [WotsC.walk] at h
      rcases inputs_bind_mem h with head | tail
      · exact all start v a head
      · exact ih tail

private theorem inputs_tree_mem {H : Bytes → Digest}
    {leaf : Nat → Query Node} {parent : Nat → Nat → Node → Node → Query Node}
    {h i : Nat} {a : Bytes}
    (mem : a ∈ inputs H (Oracle.tree leaf parent h i))
    (hl : ∀ j b, b ∈ inputs H (leaf j) → IsKeygenInput b)
    (hp : ∀ lv j l r b, b ∈ inputs H (parent lv j l r) → IsKeygenInput b) :
    IsKeygenInput a := by
  induction h generalizing i with
  | zero => exact hl i a mem
  | succ h ih =>
      simp only [Oracle.tree] at mem
      rcases inputs_bind_mem mem with left | rest
      · exact ih left
      · rcases inputs_bind_mem rest with right | top
        · exact ih right
        · exact hp (h+1) i _ _ a top

private theorem sfLeaf_inputs_keygen (H : Bytes → Digest) (r : Phase)
    (k : StatefulSecretKey) (loc : Location) {a : Bytes}
    (mem : a ∈ inputs H (sfLeaf (query r) k loc)) :
    IsKeygenInput a := by
  unfold sfLeaf at mem
  rcases inputs_bind_mem mem with tips | pkCall
  · obtain ⟨c,_,hc⟩ := inputs_mapM_mem tips
    rcases inputs_bind_mem hc with sec | walk
    · unfold sfSecret at sec
      rw [inputs_query_map,List.mem_singleton] at sec
      subst sec
      exact stateful_keygen_input k.publicKey.seed loc.position
        (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32) k.skSeed.val
        (by simp [StatefulRole.fields])
    · exact inputs_walk_mem walk fun j x b hb => by
        change b ∈ inputs H (truncate16 <$> query r
          (paddedSeed k.publicKey.seed ++ addressBytes loc.position (.chain c.toUInt32 j.toUInt32) ++ x.val)) at hb
        rw [inputs_query_map,List.mem_singleton] at hb
        subst hb
        exact stateful_keygen_input k.publicKey.seed loc.position
          (.chain c.toUInt32 j.toUInt32) x.val (by simp [StatefulRole.fields])
  · rw [inputs_query_map,List.mem_singleton] at pkCall
    subst pkCall
    exact stateful_keygen_input k.publicKey.seed loc.position .wotsPk _ (by simp [StatefulRole.fields])

private theorem fxValue_inputs_keygen (H : Bytes → Digest) (r : Phase)
    (k : StatefulSecretKey) (loc : Location) (n : Nat) {a : Bytes}
    (mem : a ∈ inputs H (fxValue (query r) k loc n)) :
    IsKeygenInput a := by
  induction n generalizing loc with
  | zero => exact sfLeaf_inputs_keygen H r k loc mem
  | succ n ih =>
      simp only [fxValue] at mem
      split at mem
      · exact sfLeaf_inputs_keygen H r k loc mem
      · rcases inputs_bind_mem mem with left | rest
        · exact ih _ left
        · rcases inputs_bind_mem rest with right | top
          · exact ih _ right
          · change a ∈ inputs H (truncate16 <$> query r
              (paddedSeed k.publicKey.seed ++ addressBytes loc.position .tree ++ _)) at top
            rw [inputs_query_map,List.mem_singleton] at top
            subst top
            exact stateful_keygen_input k.publicKey.seed loc.position .tree _ (by simp [StatefulRole.fields])

private theorem slLeaf_inputs_keygen (H : Bytes → Digest) (r : Phase)
    (seed sk : Node) (p : Position) (i : Nat) {a : Bytes}
    (mem : a ∈ inputs H (slLeaf (query r) seed sk p i)) :
    IsKeygenInput a := by
  unfold slLeaf at mem
  rcases inputs_bind_mem mem with tips | pkCall
  · obtain ⟨c,_,hc⟩ := inputs_mapM_mem tips
    rcases inputs_bind_mem hc with sec | walk
    · unfold slSecret tweak at sec
      rw [inputs_query_map,List.mem_singleton] at sec
      subst sec
      exact stateless_keygen_input seed p (.wotsPrf i.toUInt32 c.toUInt32) sk.val
        (by simp [StatelessRole.fields])
    · exact inputs_walk_mem walk fun j x b hb => by
        unfold slStep tweak at hb
        rw [inputs_query_map,List.mem_singleton] at hb
        subst hb
        exact stateless_keygen_input seed p (.chain i.toUInt32 c.toUInt32 j.toUInt32) x.val
          (by simp [StatelessRole.fields])
  · unfold tweak at pkCall
    rw [inputs_query_map,List.mem_singleton] at pkCall
    subst pkCall
    exact stateless_keygen_input seed p (.wotsPk i.toUInt32) _ (by simp [StatelessRole.fields])

/-- Every raw SHA-256 input queried by `Oracle.generateKey` satisfies `IsKeygenInput`. -/
theorem generateKey_inputs_keygen (H : Bytes → Digest) (sk prf seed : Node) (layout : Layout)
    {a : Bytes} (mem : a ∈ inputs H (Oracle.generateKey (query .keygen) sk prf seed layout)) :
    IsKeygenInput a := by
  have split : inputs H (Oracle.generateKey (query .keygen) sk prf seed layout) =
      inputs H (Oracle.tree (slLeaf (query .keygen) seed sk ⟨4,0⟩)
        (slParent (query .keygen) seed ⟨4,0⟩) Params.xmssHeight 0) ++
      inputs H (fxValue (query .keygen)
        ⟨sk,prf,layout,⟨seed,(Oracle.tree (slLeaf (query .keygen) seed sk ⟨4,0⟩)
          (slParent (query .keygen) seed ⟨4,0⟩) Params.xmssHeight 0).read H,seed⟩⟩
        Fxmss.root layout.depth) := by
    simp only [Oracle.generateKey,inputs_bind,inputs_pure_nil,List.append_nil]
  rw [split] at mem
  rcases List.mem_append.mp mem with sl | sf
  · refine inputs_tree_mem sl (fun j b hb => slLeaf_inputs_keygen H .keygen seed sk ⟨4,0⟩ j hb) ?_
    intro lv j l r b hb
    unfold slParent tweak at hb
    rw [inputs_query_map,List.mem_singleton] at hb
    subst hb
    exact stateless_keygen_input seed ⟨4,0⟩ (.xmss lv.toUInt32 j.toUInt32) (l.val ++ r.val)
      (by simp [StatelessRole.fields])
  · exact fxValue_inputs_keygen H .keygen _ Fxmss.root layout.depth sf

private theorem sample_answers_subset {p : Query α} {s : Table} {x : α} {tr : Trace} {last : Table}
    (run : p.sample s = some (x,tr,last)) :
    ∀ k ∈ last.answers.map Prod.fst, k ∈ s.answers.map Prod.fst ∨ k ∈ tr.map Entry.input := by
  induction p generalizing s x tr last with
  | done v =>
      cases run
      intro k hk
      exact Or.inl hk
  | ask role bs next ih =>
      simp only [Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨⟨d,u⟩,ans,⟨y,es,ft⟩,sub,eq⟩ := run
      cases eq
      intro k hk
      rcases ih d sub k hk with inU | inTail
      · unfold Table.answer at ans
        cases hlook : s.answers.lookup bs with
        | some d' =>
            simp only [hlook,Option.some.injEq,Prod.mk.injEq] at ans
            rcases ans with ⟨_,rfl⟩
            exact Or.inl inU
        | none =>
            cases hf : s.fresh with
            | nil => simp [hlook,hf] at ans
            | cons df rest =>
                simp only [hlook,hf,Option.some.injEq,Prod.mk.injEq] at ans
                rcases ans with ⟨_,rfl⟩
                simp only [List.map_cons,List.mem_cons] at inU
                rcases inU with rfl | inS
                · exact Or.inr List.mem_cons_self
                · exact Or.inl inS
      · exact Or.inr (List.mem_cons_of_mem _ inTail)

/-- Every key in `cacheDivergences` of two sampled keygen tables satisfies `IsKeygenInput`. -/
theorem keygen_divergences_isKeygen {sk prf seed : Node} {layout : Layout}
    {ds₁ ds₂ : List Digest} {k₁ k₂ : StatefulSecretKey} {tr₁ tr₂ : Trace} {t₁ t₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[],ds₁⟩ =
      some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[],ds₂⟩ =
      some (k₂,tr₂,t₂))
    {a : Bytes} (mem : a ∈ cacheDivergences t₁ t₂) :
    IsKeygenInput a := by
  have inUnion := (List.mem_filter.mp mem).1
  rcases List.mem_append.mp inUnion with inLeft | inRight
  · have h := sample_answers_subset run₁ a inLeft
    rcases h with empty | inTr
    · cases empty
    · have ha : a ∈ inputs (ROM.world t₁).digest
          (Oracle.generateKey (query .keygen) sk prf seed layout) := by
        simpa [inputs,ROM.sampled_audit run₁] using inTr
      exact generateKey_inputs_keygen _ sk prf seed layout ha
  · have h := sample_answers_subset run₂ a inRight
    rcases h with empty | inTr
    · cases empty
    · have ha : a ∈ inputs (ROM.world t₂).digest
          (Oracle.generateKey (query .keygen) sk prf seed layout) := by
        simpa [inputs,ROM.sampled_audit run₂] using inTr
      exact generateKey_inputs_keygen _ sk prf seed layout ha

/-! ### Phase A: HMAC, messageHash, and grindHash are unconditionally non-keygen -/

private theorem not_keygen_hmac_inner (prf : Node) (input : Bytes) :
    ¬ IsKeygenInput ((prf.val ++ List.replicate 48 255).map (· ^^^ 0x36) ++ input) := by
  intro ⟨h16,_,_⟩
  have hlen : ((prf.val ++ List.replicate 48 255).map (· ^^^ 0x36)).length = 64 := by
    simp [prf.property]
  rw [List.getElem?_append_left (by omega),List.getElem?_map,
      List.getElem?_append_right (by simp [prf.property])] at h16
  simp [prf.property] at h16

private theorem not_keygen_hmac_outer (prf : Node) (inner : Digest) :
    ¬ IsKeygenInput ((prf.val ++ List.replicate 48 255).map (· ^^^ 0x5c) ++ inner.val) := by
  intro ⟨h16,_,_⟩
  have hlen : ((prf.val ++ List.replicate 48 255).map (· ^^^ 0x5c)).length = 64 := by
    simp [prf.property]
  rw [List.getElem?_append_left (by omega),List.getElem?_map,
      List.getElem?_append_right (by simp [prf.property])] at h16
  simp [prf.property] at h16

private theorem not_keygen_msg_inner (r seed sfRoot : Node) (p : Position) (f : Bytes)
    (nonzeroHeight : p.height ≠ 0) :
    ¬ IsKeygenInput (r.val ++ seed.val ++ sfRoot.val ++ p.bytes ++ f) := by
  intro ⟨_,h48,_⟩
  have hpre : (r.val ++ seed.val ++ sfRoot.val).length = 48 := by
    simp [r.property,seed.property,sfRoot.property]
  rw [List.append_assoc,List.getElem?_append_right (by omega),hpre] at h48
  simp [Position.bytes] at h48
  exact nonzeroHeight h48

private theorem not_keygen_msg_outer (r seed : Node) (inner : Digest) (p : Position) :
    ¬ IsKeygenInput (r.val ++ seed.val ++ inner.val ++ p.bytes) := by
  intro ⟨_,_,tag,h73,_⟩
  have hlen : (r.val ++ seed.val ++ inner.val ++ p.bytes).length = 73 := by
    simp [r.property,seed.property,inner.property,Position.bytes,LeanSVM.Sha256.u64ToBeBytes]
  rw [List.getElem?_eq_none (by omega)] at h73
  cases h73

private theorem not_keygen_grind (seed : Node) (p : Position) (d : Digest) (c : UInt16) :
    ¬ IsKeygenInput (grindInput seed p d c) := by
  intro ⟨_,_,tag,h73,ne22⟩
  unfold grindInput at h73
  have hpad : (paddedSeed seed).length = 64 := by simp [paddedSeed,seed.property]
  have hp : p.bytes.length = 9 := by simp [Position.bytes,LeanSVM.Sha256.u64ToBeBytes]
  have htake : (addressBytes p .grind).take 10 = p.bytes ++ [22] := by
    unfold addressBytes StatefulRole.fields packAddress
    simp only [List.append_assoc]
    rw [List.take_append,hp]
    simp [List.take_of_length_le (by omega : p.bytes.length ≤ 10)]
  simp only [List.append_assoc] at h73
  rw [List.getElem?_append_right (by omega)] at h73
  simp only [hpad,show 73 - 64 = 9 by rfl,htake,List.append_assoc] at h73
  rw [List.getElem?_append_right (by omega)] at h73
  simp [hp] at h73
  exact ne22 h73.symm

/-- Phase A of `Oracle.sfSign`: HMAC randomizer, message hash, and grinding loop. -/
def sfSignPrefix (hash : Hash m) [Monad m] (k : StatefulSecretKey) (loc : Location) (f : Bytes) :
    m (Option (Node × UInt16 × List Nat)) := do
  let p := loc.position
  let pk := k.publicKey
  let r ← hmac hash (k.skPrf.val ++ List.replicate 48 255) (pk.seed.val ++ p.bytes ++ f)
  let msg ← messageHash hash r pk.seed pk.sfRoot p f
  match ← grind (fun j => wotsDigits <$> grindHash hash pk.seed p msg j) 0 65536 with
  | none => return none
  | some (c,ds) => return some (r,c,ds)

/-- Phase B of `Oracle.sfSign`: FXMSS opening and shortened WOTS+C chains. -/
def sfSignBody (hash : Hash m) [Monad m] (k : StatefulSecretKey) (loc : Location)
    (r : Node) (c : UInt16) (ds : List Nat) : m (Except Error Bytes) := do
  let some auth ← fxOpening hash k loc Fxmss.root k.layout.depth
    | return .error .invalidFxmssStructure
  let vs ← chains (sfSecret hash k loc.position) (sfStep hash k.publicKey.seed loc.position) 0 ds
  return .ok (StatefulSignature.mk loc.position r c vs auth).bytes

theorem sfSign_split (hash : Hash Query) (k : StatefulSecretKey) (loc : Location) (f : Bytes) :
    sfSign hash k loc f = (sfSignPrefix hash k loc f >>= fun res =>
      match res with
      | none => pure (.error .wotsCGrindExhausted)
      | some (r,c,ds) => sfSignBody hash k loc r c ds) := by
  unfold sfSign sfSignPrefix sfSignBody
  simp only [bind_assoc]
  congr 1; funext r
  congr 1; funext msg
  congr 1; funext g
  cases g with
  | none => rfl
  | some p =>
      rcases p with ⟨c,ds⟩
      rfl

private theorem sample_bind_some {p : Query α} {f : α → Query β} {s last : Table}
    {y : β} {tr : Trace} (run : (p >>= f).sample s = some (y,tr,last)) :
    ∃ x tr1 mid tr2,
      p.sample s = some (x,tr1,mid) ∧
      (f x).sample mid = some (y,tr2,last) ∧
      tr = tr1 ++ tr2 := by
  rw [sample_bind_trace] at run
  obtain ⟨⟨x,tr1,mid⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨y',tr2,last'⟩,h2',eq⟩ := Option.bind_eq_some_iff.mp h2
  cases eq
  exact ⟨x,tr1,mid,tr2,h1,h2',rfl⟩

private theorem sample_query_inv {role : Phase} {bs : Bytes} {s last : Table} {d : Digest} {tr : Trace}
    (run : (query role bs).sample s = some (d,tr,last)) :
    tr = [⟨role,bs,d⟩] := by
  simp only [query,Query.sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨⟨d',u⟩,_,⟨y,es,ft⟩,h1,h2⟩ := run
  cases h1
  cases h2
  rfl

private theorem sample_map_inv {f : α → β} {p : Query α} {s last : Table} {y : β} {tr : Trace}
    (run : (f <$> p).sample s = some (y,tr,last)) :
    ∃ x, p.sample s = some (x,tr,last) ∧ f x = y := by
  change (p >>= fun x => pure (f x)).sample s = some (y,tr,last) at run
  obtain ⟨x,tr1,mid,tr2,h1,h2,htr⟩ := sample_bind_some run
  cases h2
  exact ⟨x,by simpa [htr] using h1,rfl⟩

private theorem sample_grind_not_keygen {seed : Node} {p : Position} {msg : Digest}
    {start n : Nat} {s last : Table} {res : Option (UInt16 × List Nat)} {tr : Trace}
    (run : (grind (fun j => wotsDigits <$> grindHash (query .signing) seed p msg j) start n).sample s =
      some (res,tr,last)) :
    ∀ row ∈ tr, ¬ IsKeygenInput row.input := by
  induction n generalizing start s last res tr with
  | zero =>
      cases run
      intro row mem
      cases mem
  | succ n ih =>
      simp only [grind] at run
      obtain ⟨w,tr1,u,tr2,h1,h2,htr⟩ := sample_bind_some run
      obtain ⟨node,hnode,_⟩ := sample_map_inv h1
      obtain ⟨d,hd,_⟩ := sample_map_inv hnode
      have htr1 : tr1 = [⟨.signing,grindInput seed p msg start.toUInt16,d⟩] := sample_query_inv hd
      rw [htr,htr1]
      intro row mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact not_keygen_grind seed p msg start.toUInt16
      · cases w with
        | some ds =>
            cases h2
            cases tail
        | none =>
            exact ih h2 row tail

/-- Every hash input in Phase A of `Oracle.sfSign` fails `IsKeygenInput` whenever `loc.position.height ≠ 0`. -/
theorem sfSignPrefix_not_keygen {k : StatefulSecretKey} {loc : Location} {f : Bytes}
    (nonzeroHeight : loc.position.height ≠ 0)
    {s last : Table} {res : Option (Node × UInt16 × List Nat)} {tr : Trace}
    (run : (sfSignPrefix (query .signing) k loc f).sample s = some (res,tr,last)) :
    ∀ row ∈ tr, ¬ IsKeygenInput row.input := by
  unfold sfSignPrefix at run
  obtain ⟨r,trHmac,uHmac,trRest1,hHmac,rest1,htr1⟩ := sample_bind_some run
  obtain ⟨msg,trMsg,uMsg,trRest2,hMsg,rest2,htr2⟩ := sample_bind_some rest1
  obtain ⟨g,trGrind,uGrind,trRest3,hGrind,rest3,htr3⟩ := sample_bind_some rest2
  have htr3nil : trRest3 = [] := by cases g <;> cases rest3 <;> rfl
  rw [htr1,htr2,htr3,htr3nil,List.append_nil]
  intro row mem
  rcases List.mem_append.mp mem with inHmac | rest
  · unfold hmac at hHmac
    obtain ⟨d1,t1,_,t2,h1,h2,ht⟩ := sample_bind_some hHmac
    obtain ⟨d2,hd2,_⟩ := sample_map_inv h2
    rw [ht,sample_query_inv h1,sample_query_inv hd2] at inHmac
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at inHmac
    rcases inHmac with rfl | rfl
    · exact not_keygen_hmac_inner k.skPrf _
    · exact not_keygen_hmac_outer k.skPrf d1
  · rcases List.mem_append.mp rest with inMsg | inGrind
    · unfold messageHash at hMsg
      obtain ⟨d1,t1,_,t2,h1,h2,ht⟩ := sample_bind_some hMsg
      rw [ht,sample_query_inv h1,sample_query_inv h2] at inMsg
      simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at inMsg
      rcases inMsg with rfl | rfl
      · exact not_keygen_msg_inner r k.publicKey.seed k.publicKey.sfRoot loc.position f nonzeroHeight
      · exact not_keygen_msg_outer r k.publicKey.seed d1 loc.position
    · exact sample_grind_not_keygen hGrind row inGrind

/-! ### Phase B: Address-world evaluation of `fxOpening` and `chains` -/

/-- The unique compressed address whose digest is the output of `fxValue`. -/
def fxFinalAddress (k : StatefulSecretKey) (loc : Location) (n : Nat) : Bytes :=
  if n = 0 ∨ (k.layout.shape = .ux ∧ loc.index = 1) then
    addressBytes loc.position .wotsPk
  else
    addressBytes loc.position .tree

/-- The sibling-root compressed addresses emitted by `fxOpening`. -/
def fxOpeningAddresses (k : StatefulSecretKey) (target p : Location) : Nat → List Bytes
  | 0 => []
  | n+1 =>
    if k.layout.shape = .ux ∧ p.index = 1 then []
    else
      let bit := target.index.testBit (target.depth - (p.depth + 1))
      fxOpeningAddresses k target (Fxmss.child p bit.toNat) n ++
        [fxFinalAddress k (Fxmss.child p (!bit).toNat) n]

/-- The unique compressed address whose digest is the output of WOTS+C chain `c` at digit `d`. -/
def chainFinalAddress (k : StatefulSecretKey) (p : Position) (c d : Nat) : Bytes :=
  match d with
  | 0 => addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32)
  | m+1 => addressBytes p (.chain c.toUInt32 m.toUInt32)

/-- All disclosed chain-endpoint addresses for a WOTS+C digit vector `ds`. -/
def chainsAddresses (k : StatefulSecretKey) (p : Position) (c : Nat) : List Nat → List Bytes
  | [] => []
  | d :: ds => chainFinalAddress k p c d :: chainsAddresses k p (c+1) ds

private theorem read_query_map (H : Bytes → Digest) (r : Phase) (f : Digest → α) (x : Bytes) :
    (f <$> query r x).read H = f (H x) := rfl

private theorem sfLeaf_read_addressWorld (tr : Trace) (r : Phase)
    (k : StatefulSecretKey) (loc : Location) :
    (sfLeaf (query r) k loc).read (addressWorld tr) =
      truncate16 (((addressCache tr).lookup (addressBytes loc.position .wotsPk)).getD
        ⟨List.replicate 32 0,by simp⟩) := by
  unfold sfLeaf
  rw [read_bind,read_query_map]
  simp only [addressWorld,padded_address]

theorem fxValue_read_addressWorld (tr : Trace) (r : Phase)
    (k : StatefulSecretKey) (loc : Location) (n : Nat) :
    (fxValue (query r) k loc n).read (addressWorld tr) =
      truncate16 (((addressCache tr).lookup (fxFinalAddress k loc n)).getD
        ⟨List.replicate 32 0,by simp⟩) := by
  cases n with
  | zero =>
      simp only [fxValue,fxFinalAddress,true_or,ite_true]
      exact sfLeaf_read_addressWorld tr r k loc
  | succ n =>
      by_cases h : k.layout.shape = .ux ∧ loc.index = 1
      · simp only [fxValue,fxFinalAddress,h]
        exact sfLeaf_read_addressWorld tr r k loc
      · simp only [fxValue,fxFinalAddress,h,ite_false,Nat.succ_ne_zero,or_self,read_bind]
        change (truncate16 <$> query r
          (paddedSeed k.publicKey.seed ++ addressBytes loc.position .tree ++ _)).read (addressWorld tr) = _
        rw [read_query_map]
        simp only [addressWorld,padded_address]

theorem fxOpening_read_addressWorld_eq {tr₁ tr₂ : Trace} {changed : Bytes}
    (aligned : RowsAlignedAway changed tr₁ tr₂) (r : Phase)
    (k : StatefulSecretKey) (target p : Location) (n : Nat)
    (away : changed ∉ fxOpeningAddresses k target p n) :
    (fxOpening (query r) k target p n).read (addressWorld tr₁) =
      (fxOpening (query r) k target p n).read (addressWorld tr₂) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      by_cases h : k.layout.shape = .ux ∧ p.index = 1
      · simp only [fxOpening,h]; rfl
      · simp only [fxOpeningAddresses,h,ite_false,List.mem_append,List.mem_singleton,not_or] at away
        obtain ⟨awayTail,awayHead⟩ := away
        simp only [fxOpening,h,ite_false,read_bind]
        rw [ih (Fxmss.child p (target.index.testBit (target.depth - (p.depth + 1))).toNat) awayTail]
        cases (fxOpening (query r) k target
          (Fxmss.child p (target.index.testBit (target.depth - (p.depth + 1))).toNat) n).read
          (addressWorld tr₂) with
        | none => rfl
        | some tail =>
            simp only [read_bind,fxValue_read_addressWorld]
            rw [addressCache_lookup_aligned_away aligned (Ne.symm awayHead)]
            rfl

private theorem walk_read_addressWorld_succ (tr : Trace) (r : Phase)
    (seed : Node) (p : Position) (c start m : Nat) (v : Node) :
    (WotsC.walk (sfStep (query r) seed p c) start v (m+1)).read (addressWorld tr) =
      truncate16 (((addressCache tr).lookup
        (addressBytes p (.chain c.toUInt32 (start + m).toUInt32))).getD
        ⟨List.replicate 32 0,by simp⟩) := by
  induction m generalizing start v with
  | zero =>
      simp only [WotsC.walk,read_bind,Nat.add_zero]
      change (truncate16 <$> query r
        (paddedSeed seed ++ addressBytes p (.chain c.toUInt32 start.toUInt32) ++ v.val)).read
        (addressWorld tr) = _
      rw [read_query_map]
      simp only [addressWorld,padded_address]
  | succ m ih =>
      rw [WotsC.walk,read_bind]
      have h := ih (start + 1) ((sfStep (query r) seed p c start v).read (addressWorld tr))
      simpa only [Nat.add_assoc,Nat.add_comm 1 m] using h

theorem chain_read_addressWorld (tr : Trace) (r : Phase)
    (k : StatefulSecretKey) (p : Position) (c d : Nat) :
    (sfSecret (query r) k p c >>= fun v =>
      WotsC.walk (sfStep (query r) k.publicKey.seed p c) 0 v d).read (addressWorld tr) =
      truncate16 (((addressCache tr).lookup (chainFinalAddress k p c d)).getD
        ⟨List.replicate 32 0,by simp⟩) := by
  cases d with
  | zero =>
      simp only [chainFinalAddress,WotsC.walk,sfSecret,read_bind]
      change (truncate16 <$> query r _).read (addressWorld tr) = _
      rw [read_query_map]
      simp only [addressWorld,padded_address]
  | succ m =>
      simp only [chainFinalAddress,read_bind]
      simpa only [Nat.zero_add] using walk_read_addressWorld_succ tr r k.publicKey.seed p c 0 m _

theorem chains_read_addressWorld_eq {tr₁ tr₂ : Trace} {changed : Bytes}
    (aligned : RowsAlignedAway changed tr₁ tr₂) (r : Phase)
    (k : StatefulSecretKey) (p : Position) (c : Nat) (ds : List Nat)
    (away : changed ∉ chainsAddresses k p c ds) :
    (chains (sfSecret (query r) k p) (sfStep (query r) k.publicKey.seed p) c ds).read
        (addressWorld tr₁) =
      (chains (sfSecret (query r) k p) (sfStep (query r) k.publicKey.seed p) c ds).read
        (addressWorld tr₂) := by
  induction ds generalizing c with
  | nil => rfl
  | cons d ds ih =>
      simp only [chainsAddresses,List.mem_cons,not_or] at away
      obtain ⟨awayHead,awayTail⟩ := away
      simp only [chains,read_bind]
      have hhead : (sfSecret (query r) k p c >>= fun v =>
          WotsC.walk (sfStep (query r) k.publicKey.seed p c) 0 v d).read (addressWorld tr₁) =
        (sfSecret (query r) k p c >>= fun v =>
          WotsC.walk (sfStep (query r) k.publicKey.seed p c) 0 v d).read (addressWorld tr₂) := by
        rw [chain_read_addressWorld,chain_read_addressWorld,
            addressCache_lookup_aligned_away aligned (Ne.symm awayHead)]
      have hhead' : (WotsC.walk (sfStep (query r) k.publicKey.seed p c) 0
          ((sfSecret (query r) k p c).read (addressWorld tr₁)) d).read (addressWorld tr₁) =
        (WotsC.walk (sfStep (query r) k.publicKey.seed p c) 0
          ((sfSecret (query r) k p c).read (addressWorld tr₂)) d).read (addressWorld tr₂) := by
        simpa only [read_bind] using hhead
      rw [hhead',ih (c+1) awayTail]
      rfl

/-! ### Connecting `fxOpening` and `chains` inputs to `Oracle.generateKey` without unfolding -/

private theorem sfLeaf_eq_same_fields (hash : Hash m) [Monad m]
    {k₁ k₂ : StatefulSecretKey}
    (hsk : k₁.skSeed = k₂.skSeed) (hlay : k₁.layout = k₂.layout)
    (hseed : k₁.publicKey.seed = k₂.publicKey.seed) (loc : Location) :
    sfLeaf hash k₁ loc = sfLeaf hash k₂ loc := by
  unfold sfLeaf sfSecret
  rw [hsk,hlay,hseed]

private theorem fxValue_eq_same_fields (hash : Hash m) [Monad m]
    {k₁ k₂ : StatefulSecretKey}
    (hsk : k₁.skSeed = k₂.skSeed) (hlay : k₁.layout = k₂.layout)
    (hseed : k₁.publicKey.seed = k₂.publicKey.seed) (loc : Location) (n : Nat) :
    fxValue hash k₁ loc n = fxValue hash k₂ loc n := by
  induction n generalizing loc with
  | zero => exact sfLeaf_eq_same_fields hash hsk hlay hseed loc
  | succ n ih =>
      simp only [fxValue,hlay,hseed]
      split
      · exact sfLeaf_eq_same_fields hash hsk hlay hseed loc
      · rw [ih,ih]

/-- `fxValue` inputs for the returned key are a subset of `Oracle.generateKey` inputs. -/
theorem fxValue_inputs_subset_generateKey (H : Bytes → Digest)
    (sk prf seed : Node) (layout : Layout) (key : StatefulSecretKey)
    (hsk : key.skSeed = sk) (hlay : key.layout = layout)
    (hseed : key.publicKey.seed = seed) :
    inputs H (fxValue (query .keygen) key Fxmss.root layout.depth) ⊆
      inputs H (Oracle.generateKey (query .keygen) sk prf seed layout) := by
  let sl := Oracle.tree (slLeaf (query .keygen) seed sk ⟨4,0⟩)
    (slParent (query .keygen) seed ⟨4,0⟩) Params.xmssHeight 0
  let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.read H,seed⟩⟩
  have split : inputs H (Oracle.generateKey (query .keygen) sk prf seed layout) =
      inputs H sl ++ inputs H (fxValue (query .keygen) base Fxmss.root layout.depth) := by
    simp only [Oracle.generateKey,inputs_bind,inputs_pure_nil,List.append_nil,sl,base]
  rw [split,fxValue_eq_same_fields (k₁ := key) (k₂ := base) (query .keygen) hsk hlay hseed Fxmss.root layout.depth]
  exact List.subset_append_right ..

private theorem wotsDigits_spec {word : Node} {ds : List Nat}
    (h : wotsDigits word = some ds) :
    ds.length = 32 ∧ ∀ d ∈ ds, d ≤ 15 := by
  unfold wotsDigits at h
  by_cases hsum : (word.val.flatMap fun byte => [byte.toNat / 16, byte.toNat % 16]).sum = Params.targetSum
  · simp only [hsum,ite_true,Option.some.injEq] at h
    subst h
    refine ⟨?_,?_⟩
    · have hw : word.val.length = 16 := word.property
      have hl (xs : List UInt8) :
          (xs.flatMap fun b => [b.toNat / 16, b.toNat % 16]).length = 2 * xs.length := by
        induction xs with
        | nil => simp
        | cons x xs ih => simp [ih]; omega
      rw [hl,hw]
    · intro d hd
      obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl
      · have := b.toNat_lt; omega
      · omega
  · simp [hsum] at h

private theorem grind_digits_spec {seed : Node} {p : Position} {msg : Digest}
    {start n : Nat} {s last : Table} {c : UInt16} {ds : List Nat} {tr : Trace}
    (run : (grind (fun j => wotsDigits <$> grindHash (query .signing) seed p msg j) start n).sample s =
      some (some (c,ds),tr,last)) :
    ds.length = 32 ∧ ∀ d ∈ ds, d ≤ 15 := by
  induction n generalizing start s last tr with
  | zero => cases run
  | succ n ih =>
      simp only [grind] at run
      obtain ⟨w,tr1,u,tr2,h1,h2,_⟩ := sample_bind_some run
      obtain ⟨node,_,hw⟩ := sample_map_inv h1
      cases w with
      | some ds' =>
          cases h2
          exact wotsDigits_spec hw
      | none =>
          exact ih h2

private theorem sfSignPrefix_digits_spec {k : StatefulSecretKey} {loc : Location} {f : Bytes}
    {s last : Table} {r : Node} {c : UInt16} {ds : List Nat} {tr : Trace}
    (run : (sfSignPrefix (query .signing) k loc f).sample s = some (some (r,c,ds),tr,last)) :
    ds.length = 32 ∧ ∀ d ∈ ds, d ≤ 15 := by
  unfold sfSignPrefix at run
  obtain ⟨r',_,_,_, _,rest1,_⟩ := sample_bind_some run
  obtain ⟨msg,_,_,_,_,rest2,_⟩ := sample_bind_some rest1
  obtain ⟨g,_,_,_,hGrind,rest3,_⟩ := sample_bind_some rest2
  cases g with
  | none => cases rest3
  | some p =>
      cases rest3
      exact grind_digits_spec hGrind

private theorem walk_audit_length (H : Bytes → Digest) (step : Nat → Node → Query Node)
    (fixed : ∀ i x, ((step i x).audit H).2.length = 1) (start : Nat) (v : Node) (n : Nat) :
    ((WotsC.walk step start v n).audit H).2.length = n := by
  induction n generalizing start v with
  | zero => rfl
  | succ n ih =>
      simp only [WotsC.walk,audit_bind,List.length_append,fixed,ih]
      omega

private theorem mapM_audit_length {α β : Type} (H : Bytes → Digest) (xs : List α)
    (f : α → Query β) (c : Nat) (fixed : ∀ x, ((f x).audit H).2.length = c) :
    ((xs.mapM f).audit H).2.length = xs.length * c := by
  have hpure : ∀ {γ : Type} (v : γ), ((pure v : Query γ).audit H).2.length = 0 := fun _ => rfl
  induction xs with
  | nil => simp [List.mapM_nil,hpure]
  | cons x xs ih =>
      simp only [List.mapM_cons,audit_bind,List.length_append,fixed,ih,hpure,
        List.length_cons,Nat.succ_mul]
      omega

private theorem sfLeaf_audit_length (H : Bytes → Digest) (r : Phase)
    (k : StatefulSecretKey) (loc : Location) :
    ((sfLeaf (query r) k loc).audit H).2.length = 513 := by
  unfold sfLeaf
  have hq : ∀ (f : Digest → Node) (bs : Bytes), ((f <$> query r bs).audit H).2.length = 1 := by
    intro f bs; simp [Functor.map,Query.bind,query,Query.audit]
  have hstep : ∀ (c j : Nat) (x : Node),
      ((sfStep (query r) k.publicKey.seed loc.position c j x).audit H).2.length = 1 :=
    fun c j x => hq truncate16 _
  rw [audit_bind,List.length_append]
  have h1 : (((List.range 32).mapM fun c =>
      sfSecret (query r) k loc.position c >>= fun v =>
        WotsC.walk (sfStep (query r) k.publicKey.seed loc.position c) 0 v 15).audit H).2.length = 32 * 16 := by
    rw [mapM_audit_length H (List.range 32) _ 16 (fun c => by
      rw [audit_bind,List.length_append,
        show ((sfSecret (query r) k loc.position c).audit H).2.length = 1 from hq truncate16 _,
        walk_audit_length H _ (hstep c)])]
    simp
  rw [h1,hq]

private theorem fxValue_audit_length_eq (H₁ H₂ : Bytes → Digest) (r : Phase)
    (k : StatefulSecretKey) (loc : Location) (n : Nat) :
    ((fxValue (query r) k loc n).audit H₁).2.length =
      ((fxValue (query r) k loc n).audit H₂).2.length := by
  induction n generalizing loc with
  | zero => simp only [fxValue,sfLeaf_audit_length]
  | succ n ih =>
      simp only [fxValue]
      split
      · simp only [sfLeaf_audit_length]
      · have hq : ∀ (H : Bytes → Digest) (l r' : Node),
            ((parentHash (query r) k.publicKey.seed loc.position l r').audit H).2.length = 1 := by
          intro H l r'
          change ((truncate16 <$> query r _).audit H).2.length = 1
          simp [Functor.map,Query.bind,query,Query.audit]
        simp only [audit_bind,List.length_append,ih,hq]

private theorem fxOpening_isSome_eq (H₁ H₂ : Bytes → Digest) (r : Phase)
    (k : StatefulSecretKey) (target p : Location) (n : Nat) :
    ((fxOpening (query r) k target p n).read H₁).isSome =
      ((fxOpening (query r) k target p n).read H₂).isSome := by
  induction n generalizing p with
  | zero =>
      simp only [fxOpening]
      split <;> rfl
  | succ n ih =>
      simp only [fxOpening]
      split
      · split <;> rfl
      · simp only [read_bind]
        have h := ih (Fxmss.child p (target.index.testBit (target.depth - (p.depth + 1))).toNat)
        cases h1 : (fxOpening (query r) k target _ n).read H₁ <;>
          cases h2 : (fxOpening (query r) k target _ n).read H₂ <;>
          simp [h1,h2] at h ⊢
        · rfl
        · simp [read_map]

private theorem fxOpening_audit_length_eq (H₁ H₂ : Bytes → Digest) (r : Phase)
    (k : StatefulSecretKey) (target p : Location) (n : Nat) :
    ((fxOpening (query r) k target p n).audit H₁).2.length =
      ((fxOpening (query r) k target p n).audit H₂).2.length := by
  induction n generalizing p with
  | zero =>
      simp only [fxOpening]
      split <;> rfl
  | succ n ih =>
      simp only [fxOpening]
      split
      · split <;> rfl
      · simp only [audit_bind,List.length_append,ih]
        have h := fxOpening_isSome_eq H₁ H₂ r k target
          (Fxmss.child p (target.index.testBit (target.depth - (p.depth + 1))).toNat) n
        cases h1 : (fxOpening (query r) k target _ n).read H₁ <;>
          cases h2 : (fxOpening (query r) k target _ n).read H₂ <;>
          simp [h1,h2] at h ⊢
        · rfl
        · have hmap : ∀ {α β : Type} (H : Bytes → Digest) (f : α → β) (q : Query α),
              ((f <$> q).audit H).2.length = (q.audit H).2.length := by
            intro α β H f q
            change ((q >>= fun x => pure (f x)).audit H).2.length = _
            rw [audit_bind,List.length_append]
            rfl
          simp only [hmap,fxValue_audit_length_eq H₁ H₂]

private theorem chains_audit_length_eq (H₁ H₂ : Bytes → Digest) (r : Phase)
    (k : StatefulSecretKey) (p : Position) (c : Nat) (ds : List Nat) :
    ((chains (sfSecret (query r) k p) (sfStep (query r) k.publicKey.seed p) c ds).audit H₁).2.length =
      ((chains (sfSecret (query r) k p) (sfStep (query r) k.publicKey.seed p) c ds).audit H₂).2.length := by
  have hq : ∀ (H : Bytes → Digest) (f : Digest → Node) (bs : Bytes),
      ((f <$> query r bs).audit H).2.length = 1 := by
    intro H f bs; simp [Functor.map,Query.bind,query,Query.audit]
  have hstep : ∀ (H : Bytes → Digest) (c j : Nat) (x : Node),
      ((sfStep (query r) k.publicKey.seed p c j x).audit H).2.length = 1 :=
    fun H c j x => hq H truncate16 _
  induction ds generalizing c with
  | nil => rfl
  | cons d ds ih =>
      simp only [chains,audit_bind,List.length_append,
        show ∀ H, ((sfSecret (query r) k p c).audit H).2.length = 1 from fun H => hq H _ _,
        walk_audit_length H₁ _ (hstep H₁ c),
        walk_audit_length H₂ _ (hstep H₂ c),ih]
      rfl

/-- Resampling one unreleased nonroot UXMSS keygen draw preserves the exact
    `Oracle.sfSign` wire result (including grind exhaustion), its trace length,
    `TableAway (cacheDivergences afterKey newTable)`, and cache monotonicity. -/
theorem ux_sfSign_resampling
    (sk prf seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    {ds : List Digest} (length : uxKeygenDraws ≤ ds.length)
    {key : StatefulSecretKey} {trace : Trace} {afterKey : Table}
    (keyRun : (Oracle.generateKey (query .keygen) sk prf seed layout).sample ⟨[],ds⟩ =
      some (key,trace,afterKey))
    (index : Nat) (notSl : index ≠ 287742) (notSf : index ≠ 292367)
    (replacement : Digest) (changed : Bytes)
    (changedAt : (trace.map (inputAddress ∘ Entry.input))[index]? = some changed) :
    ∃ newTrace newTable,
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample
        ⟨[],ds.set index replacement⟩ = some (key,newTrace,newTable) ∧
      ∀ {laterL laterR : Table} {f : Bytes} {sig : Except Error Bytes}
        {sigTraceL : Trace} {nextL : Table},
        let loc := Fxmss.child Fxmss.root 1
        TableAway (cacheDivergences afterKey newTable) laterL laterR →
        (∀ a d, afterKey.answers.lookup a = some d → laterL.answers.lookup a = some d) →
        (∀ a d, newTable.answers.lookup a = some d → laterR.answers.lookup a = some d) →
        (Oracle.sfSign (query .signing) key loc f).sample laterL =
          some (sig,sigTraceL,nextL) →
        (∀ r c digits preTr midL,
          (sfSignPrefix (query .signing) key loc f).sample laterL =
            some (some (r,c,digits), preTr, midL) →
          changed ∉ fxOpeningAddresses key loc Fxmss.root layout.depth ∧
          changed ∉ chainsAddresses key loc.position 0 digits) →
        ∃ sigTraceR nextR,
          (Oracle.sfSign (query .signing) key loc f).sample laterR =
            some (sig,sigTraceR,nextR) ∧
          sigTraceL.length = sigTraceR.length ∧
          TableAway (cacheDivergences afterKey newTable) nextL nextR ∧
          (∀ a d, afterKey.answers.lookup a = some d → nextL.answers.lookup a = some d) ∧
          (∀ a d, newTable.answers.lookup a = some d → nextR.answers.lookup a = some d) := by
  obtain ⟨newTrace,newTable,newRun,aligned,_⟩ :=
    ux_nonroot_address_worlds sk prf seed layout shape depth
      length keyRun index notSl notSf replacement changed changedAt
  refine ⟨newTrace,newTable,newRun,?_⟩
  intro laterL laterR f sig sigTraceL nextL loc away extL extR sfRun unreleased
  obtain ⟨hsk,_,hlay⟩ := generated_secret_fields sk prf seed layout keyRun
  have hseed : key.publicKey.seed = seed := by
    have audited := ROM.sampled_audit keyRun
    have value := congrArg Prod.fst audited
    rw [audit_read] at value
    simp only [Oracle.generateKey,read_bind] at value
    exact (congrArg (fun k => k.publicKey.seed) value).symm
  have nonzeroH : loc.position.height ≠ 0 := by decide
  rw [sfSign_split] at sfRun
  obtain ⟨preRes,preTrL,midL,bodyTrL,preRunL,bodyRunL,hSigTrL⟩ := sample_bind_some sfRun
  have preAway : ∀ row ∈ preTrL, row.input ∉ cacheDivergences afterKey newTable := by
    intro row mem inDiv
    exact sfSignPrefix_not_keygen nonzeroH preRunL row mem
      (keygen_divergences_isKeygen keyRun newRun inDiv)
  obtain ⟨midR,preRunR,midAway⟩ :=
    sample_away (cacheDivergences afterKey newTable) _ away preRunL preAway
  have midExtL : ∀ a d, afterKey.answers.lookup a = some d → midL.answers.lookup a = some d :=
    fun a d h => sample_cached_after preRunL (extL a d h)
  have midExtR : ∀ a d, newTable.answers.lookup a = some d → midR.answers.lookup a = some d :=
    fun a d h => sample_cached_after preRunR (extR a d h)
  cases preRes with
  | none =>
      cases bodyRunL
      refine ⟨preTrL,midR,?_,by simp [hSigTrL],midAway,midExtL,midExtR⟩
      rw [sfSign_split,sample_bind_trace,preRunR]
      change some (_,preTrL ++ [],midR) = _
      simp
  | some p =>
      rcases p with ⟨r,c,digits⟩
      obtain ⟨hWidth,hBounds⟩ := sfSignPrefix_digits_spec preRunL
      have oldDistinct : (trace.map (inputAddress ∘ Entry.input)).Nodup := by
        simpa [addresses,ROM.sampled_audit keyRun] using
          ux_keygen_addresses_unique (ROM.world afterKey).digest sk prf seed layout shape depth
      have newDistinct : (newTrace.map (inputAddress ∘ Entry.input)).Nodup := by
        simpa [addresses,ROM.sampled_audit newRun] using
          ux_keygen_addresses_unique (ROM.world newTable).digest sk prf seed layout shape depth
      have fxSubL : inputs (ROM.world afterKey).digest
          (fxOpening (query .signing) key loc Fxmss.root layout.depth) ⊆
          inputs (ROM.world afterKey).digest
            (Oracle.generateKey (query .keygen) sk prf seed layout) :=
        List.Subset.trans
          (opening_reuses_tree (ROM.world afterKey).digest .signing .keygen key loc Fxmss.root layout.depth)
          (fxValue_inputs_subset_generateKey _ sk prf seed layout key hsk hlay hseed)
      have fxSubR : inputs (ROM.world newTable).digest
          (fxOpening (query .signing) key loc Fxmss.root layout.depth) ⊆
          inputs (ROM.world newTable).digest
            (Oracle.generateKey (query .keygen) sk prf seed layout) :=
        List.Subset.trans
          (opening_reuses_tree (ROM.world newTable).digest .signing .keygen key loc Fxmss.root layout.depth)
          (fxValue_inputs_subset_generateKey _ sk prf seed layout key hsk hlay hseed)
      have chSubL : inputs (ROM.world afterKey).digest
          (chains (sfSecret (query .signing) key loc.position)
            (sfStep (query .signing) key.publicKey.seed loc.position) 0 digits) ⊆
          inputs (ROM.world afterKey).digest
            (Oracle.generateKey (query .keygen) sk prf seed layout) := by
        have h1 := ux_first_chains_reuse_tree (ROM.world afterKey).digest .signing .keygen key
          (hlay ▸ shape) digits hWidth hBounds
        have h2 := fxValue_inputs_subset_generateKey (ROM.world afterKey).digest sk prf seed layout
          key hsk hlay hseed
        rw [depth] at h2
        exact List.Subset.trans h1 h2
      have chSubR : inputs (ROM.world newTable).digest
          (chains (sfSecret (query .signing) key loc.position)
            (sfStep (query .signing) key.publicKey.seed loc.position) 0 digits) ⊆
          inputs (ROM.world newTable).digest
            (Oracle.generateKey (query .keygen) sk prf seed layout) := by
        have h1 := ux_first_chains_reuse_tree (ROM.world newTable).digest .signing .keygen key
          (hlay ▸ shape) digits hWidth hBounds
        have h2 := fxValue_inputs_subset_generateKey (ROM.world newTable).digest sk prf seed layout
          key hsk hlay hseed
        rw [depth] at h2
        exact List.Subset.trans h1 h2
      have fxRepL := replay_from_keygen keyRun midExtL fxSubL
      have fxRepR := replay_from_keygen newRun midExtR fxSubR
      have chRepL := replay_from_keygen keyRun midExtL chSubL
      have chRepR := replay_from_keygen newRun midExtR chSubR
      have unrel := unreleased r c digits preTrL midL preRunL
      have fxReadEq :
          (fxOpening (query .signing) key loc Fxmss.root layout.depth).read
              (ROM.world afterKey).digest =
          (fxOpening (query .signing) key loc Fxmss.root layout.depth).read
              (ROM.world newTable).digest := by
        rw [replay_read_by_address keyRun oldDistinct fxSubL,
            replay_read_by_address newRun newDistinct fxSubR]
        exact fxOpening_read_addressWorld_eq aligned .signing key loc Fxmss.root layout.depth unrel.1
      have chReadEq :
          (chains (sfSecret (query .signing) key loc.position)
              (sfStep (query .signing) key.publicKey.seed loc.position) 0 digits).read
              (ROM.world afterKey).digest =
          (chains (sfSecret (query .signing) key loc.position)
              (sfStep (query .signing) key.publicKey.seed loc.position) 0 digits).read
              (ROM.world newTable).digest := by
        rw [replay_read_by_address keyRun oldDistinct chSubL,
            replay_read_by_address newRun newDistinct chSubR]
        exact chains_read_addressWorld_eq aligned .signing key loc.position 0 digits unrel.2
      unfold sfSignBody at bodyRunL
      rw [hlay] at bodyRunL
      obtain ⟨fxRes,fxTrL,fxMidL,chTrL,fxSampleL,afterFxL,hBodyTrL⟩ := sample_bind_some bodyRunL
      rw [fxRepL] at fxSampleL
      simp only [Option.some.injEq,Prod.mk.injEq] at fxSampleL
      obtain ⟨hfxVal,hfxTr,rfl⟩ := fxSampleL
      rw [audit_read] at hfxVal
      cases hfx : (fxOpening (query .signing) key loc Fxmss.root layout.depth).read
          (ROM.world afterKey).digest with
      | none =>
          rw [hfx] at hfxVal
          subst hfxVal
          cases afterFxL
          refine ⟨preTrL ++ (((fxOpening (query .signing) key loc Fxmss.root layout.depth).audit
            (ROM.world newTable).digest).2 ++ []),midR,?_,?_,midAway,midExtL,midExtR⟩
          · rw [sfSign_split,sample_bind_trace,preRunR]
            simp only [Option.bind_eq_bind,Option.bind_some,sfSignBody,hlay]
            rw [sample_bind_trace,fxRepR]
            simp only [Option.bind_eq_bind,Option.bind_some,audit_read,← fxReadEq,hfx]
            rfl
          · simp only [hSigTrL,hBodyTrL,← hfxTr,List.length_append,List.length_nil,
              fxOpening_audit_length_eq (ROM.world afterKey).digest (ROM.world newTable).digest]
      | some auth =>
          rw [hfx] at hfxVal
          subst hfxVal
          obtain ⟨vs,vsTrL,vsMidL,retTrL,vsSampleL,afterVsL,hChTrL⟩ := sample_bind_some afterFxL
          rw [chRepL] at vsSampleL
          simp only [Option.some.injEq,Prod.mk.injEq] at vsSampleL
          obtain ⟨hvsVal,hvsTr,rfl⟩ := vsSampleL
          rw [audit_read] at hvsVal
          cases afterVsL
          refine ⟨preTrL ++ (((fxOpening (query .signing) key loc Fxmss.root layout.depth).audit
            (ROM.world newTable).digest).2 ++
            (((chains (sfSecret (query .signing) key loc.position)
              (sfStep (query .signing) key.publicKey.seed loc.position) 0 digits).audit
              (ROM.world newTable).digest).2 ++ [])),midR,?_,?_,midAway,midExtL,midExtR⟩
          · rw [sfSign_split,sample_bind_trace,preRunR]
            simp only [Option.bind_eq_bind,Option.bind_some,sfSignBody,hlay]
            rw [sample_bind_trace,fxRepR]
            simp only [Option.bind_eq_bind,Option.bind_some,audit_read,← fxReadEq,hfx]
            rw [sample_bind_trace,chRepR]
            simp only [Option.bind_eq_bind,Option.bind_some,audit_read,← chReadEq,← hvsVal]
            rfl
          · simp only [hSigTrL,hBodyTrL,hChTrL,← hfxTr,← hvsTr,List.length_append,List.length_nil,
              fxOpening_audit_length_eq (ROM.world afterKey).digest (ROM.world newTable).digest,
              chains_audit_length_eq (ROM.world afterKey).digest (ROM.world newTable).digest]

end Shrincs.Security.Work
