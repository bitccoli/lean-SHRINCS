import Proofs.ResidualDomainSeparation
import Proofs.KeygenAddresses
import Proofs.UnreleasedPredecessor

namespace Shrincs.Security.ROM.FirstHidden
open Shared

variable [HashSemantics]
set_option exponentiation.threshold 512

omit [HashSemantics] in
/-- A 102-byte WOTS step can equal an addressed block only when that block
    contains exactly one 16-byte node. -/
theorem block_step_singleton {seed : Node} {b : Block}
    {k : WotsKey} {c j : Nat} {v : Node}
    (eq : b.bytes seed = stepInput seed k c j v) :
    b.payload.length = 1 := by
  have lengths := congrArg List.length eq
  rw [block_bytes_length, step_input_length] at lengths
  omega

/-- A valid WOTS compression contains 32 or 35 endpoints, hence can never
    be mistaken for a single WOTS chain step. -/
theorem valid_chains_block_ne_step (seed : Node)
    (k : WotsKey) (w : Node) (vs : List Node)
    (valid : ValidChains k w vs)
    (other : WotsKey) (c j : Nat) (v : Node) :
    ((Call.chains k w vs).block seed).bytes seed ≠
      stepInput seed other c j v := by
  intro eq
  have singleton := block_step_singleton eq
  change (WotsC.endpoints (k.step seed) 0 (k.digits w) vs).length = 1 at singleton
  have endpointLength := Cost.endpoints_length (k.step seed) (k.digits w) vs 0 valid.1
  rw [endpointLength] at singleton
  cases k with
  | sf p =>
      obtain ⟨ds,hd⟩ := Option.isSome_iff_exists.mp valid.2
      simp [WotsKey.digits,hd,(WotsC.digit_facts hd).1] at singleton
  | sl p keypair =>
      simp [WotsKey.digits,Stateless.twDigits_length] at singleton

omit [HashSemantics] in
private theorem block_input_address (seed : Node) (b : Block) :
    Work.inputAddress (b.bytes seed) = b.address.val := by
  have padded : (paddedSeed seed).length = 64 := Cost.padded_length seed
  have addr : b.address.val.length = 22 := b.address.property
  simp only [Block.bytes, List.append_assoc, Work.inputAddress,
    List.drop_left' padded, List.take_left' addr]

omit [HashSemantics] in
private theorem stateless_step_address (seed : Node) (p : Position)
    (keypair : UInt32) (c j : Nat) (v : Node) :
    Work.inputAddress (stepInput seed (.sl p keypair) c j v) =
      statelessAddressBytes p (.chain keypair c.toUInt32 j.toUInt32) := by
  have padded : (paddedSeed seed).length = 64 := Cost.padded_length seed
  have addr : (statelessAddressBytes p
      (.chain keypair c.toUInt32 j.toUInt32)).length = 22 :=
    Cost.sl_address_length ..
  simp only [stepInput, List.append_assoc, Work.inputAddress,
    List.drop_left' padded, List.take_left' addr]

omit [HashSemantics] in
theorem step_input_same_key (seed : Node)
    (k other : WotsKey) (c j c' j' : Nat) (v v' : Node)
    (equal : stepInput seed k c j v =
      stepInput seed other c' j' v') : k = other := by
  have addressEq := congrArg Work.inputAddress equal
  cases k with
  | sf p =>
      cases other with
      | sf q =>
          change Work.inputAddress
            (paddedSeed seed ++ addressBytes p (.chain c.toUInt32 j.toUInt32) ++ v.val) =
            Work.inputAddress
              (paddedSeed seed ++ addressBytes q (.chain c'.toUInt32 j'.toUInt32) ++ v'.val)
            at addressEq
          rw [Work.padded_address,Work.padded_address] at addressEq
          exact congrArg WotsKey.sf (statefulAddress_injective addressEq).1
      | sl q keypair =>
          change Work.inputAddress
            (paddedSeed seed ++ addressBytes p (.chain c.toUInt32 j.toUInt32) ++ v.val) =
            Work.inputAddress
              (stepInput seed (.sl q keypair) c' j' v') at addressEq
          rw [Work.padded_address,stateless_step_address] at addressEq
          exact False.elim (address_domains_disjoint p q
            (.chain c.toUInt32 j.toUInt32)
            (.chain keypair c'.toUInt32 j'.toUInt32) addressEq)
  | sl p keypair =>
      cases other with
      | sf q =>
          change Work.inputAddress
            (stepInput seed (.sl p keypair) c j v) =
            Work.inputAddress
              (paddedSeed seed ++ addressBytes q (.chain c'.toUInt32 j'.toUInt32) ++ v'.val)
            at addressEq
          rw [stateless_step_address,Work.padded_address] at addressEq
          exact False.elim (address_domains_disjoint q p
            (.chain c'.toUInt32 j'.toUInt32)
            (.chain keypair c.toUInt32 j.toUInt32) addressEq.symm)
      | sl q keypair' =>
          rw [stateless_step_address,stateless_step_address] at addressEq
          obtain ⟨position,roles⟩ := statelessAddress_injective addressEq
          obtain ⟨keyEq,_,_⟩ := StatelessRole.chain.inj roles
          cases position
          cases keyEq
          rfl

omit [HashSemantics] in
theorem step_input_coordinates (seed : Node) (k : WotsKey)
    (c j c' j' : Nat) (v v' : Node)
    (equal : stepInput seed k c j v = stepInput seed k c' j' v')
    (cBound : c < 35) (cBound' : c' < 35)
    (jBound : j < 15) (jBound' : j' < 15) :
    c = c' ∧ j = j' := by
  have addr := congrArg Work.inputAddress equal
  cases k with
  | sf p =>
      change Work.inputAddress
        (paddedSeed seed ++ addressBytes p (.chain c.toUInt32 j.toUInt32) ++ v.val) =
        Work.inputAddress
          (paddedSeed seed ++ addressBytes p (.chain c'.toUInt32 j'.toUInt32) ++ v'.val)
        at addr
      rw [Work.padded_address,Work.padded_address] at addr
      obtain ⟨ce,je⟩ := StatefulRole.chain.inj (statefulAddress_injective addr).2
      have cn := congrArg UInt32.toNat ce
      have jn := congrArg UInt32.toNat je
      constructor
      · simpa [Nat.mod_eq_of_lt (show c < 2^32 by omega),
          Nat.mod_eq_of_lt (show c' < 2^32 by omega)] using cn
      · simpa [Nat.mod_eq_of_lt (show j < 2^32 by omega),
          Nat.mod_eq_of_lt (show j' < 2^32 by omega)] using jn
  | sl p keypair =>
      rw [stateless_step_address,stateless_step_address] at addr
      obtain ⟨_,ce,je⟩ := StatelessRole.chain.inj (statelessAddress_injective addr).2
      have cn := congrArg UInt32.toNat ce
      have jn := congrArg UInt32.toNat je
      constructor
      · simpa [Nat.mod_eq_of_lt (show c < 2^32 by omega),
          Nat.mod_eq_of_lt (show c' < 2^32 by omega)] using cn
      · simpa [Nat.mod_eq_of_lt (show j < 2^32 by omega),
          Nat.mod_eq_of_lt (show j' < 2^32 by omega)] using jn

/-- A predecessor is absent from the suffix of that same WOTS opening,
    for either stateful or stateless chain layouts. -/
theorem predecessor_not_same_suffix {seed : Node} {k : WotsKey}
    {ds : List Nat} {vs : List Node} {input : Bytes} {y : Node}
    (size : ds.length ≤ 35)
    (bounded : ∀ d ∈ ds, d ≤ 15)
    (producer : Before seed k 0 ds vs input y) :
    input ∉ chainInputs seed k 0 ds vs := by
  intro replay
  obtain ⟨i,j,x,di,_,eq⟩ := producer
  obtain ⟨i',d,j',get',lower,high,x',eq'⟩ :=
    suffix_site bounded replay
  have ilt := (List.getElem?_eq_some_iff.mp di).1
  have ilt' := (List.getElem?_eq_some_iff.mp get').1
  have upper := bounded (j+1) (List.mem_iff_getElem?.mpr ⟨i,di⟩)
  obtain ⟨sameChain,sameStep⟩ :=
    step_input_coordinates seed k (0+i) j (0+i') j' x x'
      (eq.symm.trans eq')
      (by omega) (by omega) (by omega) high
  have same : i = i' := by omega
  subst i'
  have digit := Option.some.inj (di.symm.trans get')
  omega

/-- The exact remaining issued-signature property needed to eliminate the
    released residual: all logged WOTS openings at one key are identical. -/
def BookSiteDeterministic (pk : StatefulPublicKey) (t : Transcript) : Prop :=
  ∀ k w vs w' vs',
    Call.chains k w vs ∈ book pk t →
    Call.chains k w' vs' ∈ book pk t →
    (w,vs) = (w',vs')

omit [HashSemantics] in
theorem valid_chain_digit_bounds (k : WotsKey) (w : Node)
    (vs : List Node) (valid : ValidChains k w vs) :
    (k.digits w).length ≤ 35 ∧ ∀ d ∈ k.digits w, d ≤ 15 := by
  cases k with
  | sf p =>
      obtain ⟨ds,hd⟩ := Option.isSome_iff_exists.mp valid.2
      simp only [WotsKey.digits,hd,Option.getD_some]
      have facts := WotsC.digit_facts hd
      exact ⟨by omega,facts.2.2⟩
  | sl p keypair =>
      constructor
      · simp [WotsKey.digits,Stateless.twDigits_length]
      · intro d hd
        change d ∈ Stateless.twDigits w at hd
        rcases List.mem_append.mp hd with h | h <;>
          unfold Stateless.digits at h <;>
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;>
          exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

omit [HashSemantics] in
/-- A FORS leaf compression address is disjoint from every WOTS chain step
    address, including across the stateful/stateless boundary. -/
theorem fors_block_ne_step (seed : Node) (site : Stateless.Site)
    (i : Nat) (values : List Node) (k : WotsKey)
    (c j : Nat) (v : Node) :
    (Block.mk (forsAddress site 0 i).val values).bytes seed ≠
      stepInput seed k c j v := by
  intro equal
  have addressEq := congrArg Work.inputAddress equal
  rw [block_input_address] at addressEq
  cases k with
  | sf p =>
      change _ = Work.inputAddress
        (paddedSeed seed ++ addressBytes p (.chain c.toUInt32 j.toUInt32) ++ v.val)
        at addressEq
      rw [Work.padded_address] at addressEq
      exact address_domains_disjoint p site.position
        (.chain c.toUInt32 j.toUInt32)
        (.forsTree site.keypair.toUInt32 0 i.toUInt32) addressEq.symm
  | sl p keypair =>
      rw [stateless_step_address] at addressEq
      have roles := (statelessAddress_injective addressEq).2
      cases roles

/-- A singleton raw gate in a decoded opening is necessarily a FORS leaf
    gate. Stateful openings have no singleton raw gate. -/
theorem opening_singleton_raw_fors {pk : StatefulPublicKey}
    {x : Triple} {o : Opening} (opened : opening pk x = some o)
    {block : RawBlock}
    (member : Call.raw block ∈ (o.tree.eval pk.seed).calls)
    (singleton : block.payload.length = 1) :
    ∃ site i, block.address = forsAddress site 0 i := by
  have source := opening_sources opened _ member
  obtain ⟨_,one⟩ : Source o.challenge o.header.sfPosition (.raw block) := source
  obtain ⟨addresses,challenge,addrMem⟩ := one singleton
  cases dec : decodeSignature x.signature with
  | none => simp [opening,dec] at opened
  | some sig =>
      cases sig with
      | stateful s =>
          simp only [opening,dec,Option.bind_eq_bind,
            Option.bind_some,Option.bind_eq_some_iff] at opened
          obtain ⟨f,hf,ds,hd,_,_,eq⟩ := opened
          cases eq
          cases challenge
      | stateless s =>
          simp only [opening,dec,Option.bind_eq_bind,
            Option.bind_some,Option.bind_eq_some_iff] at opened
          obtain ⟨f,hf,eq⟩ := opened
          cases eq
          have same : (Stateless.select pk s.r f).indices.map
              (forsAddress (Stateless.select pk s.r f).bottom 0) = addresses := by
            exact Sum.inr.inj challenge
          rw [← same] at addrMem
          obtain ⟨i,hi,addrEq⟩ := List.mem_map.mp addrMem
          exact ⟨(Stateless.select pk s.r f).bottom,i,addrEq.symm⟩

/-- No compression or Merkle/FORS gate in a well-formed candidate opening
    has the same raw SHA input as a WOTS suffix step. -/
theorem opening_block_ne_step {pk : StatefulPublicKey}
    {x : Triple} {o : Opening} (opened : opening pk x = some o)
    {candidate : Call} (member : candidate ∈ (o.tree.eval pk.seed).calls)
    (k : WotsKey) (c j : Nat) (v : Node) :
    (candidate.block pk.seed).bytes pk.seed ≠
      stepInput pk.seed k c j v := by
  cases candidate with
  | chains key word values =>
      have source := opening_sources opened _ member
      exact valid_chains_block_ne_step pk.seed key word values
        source.1 k c j v
  | raw block =>
      intro eq
      have singleton := block_step_singleton eq
      obtain ⟨site,i,address⟩ :=
        opening_singleton_raw_fors opened member singleton
      have blockEq : Call.block pk.seed (.raw block) =
          ⟨(forsAddress site 0 i).val,block.payload⟩ := by
        simp [Call.block,address]
      rw [blockEq] at eq
      exact fors_block_ne_step pk.seed site i block.payload k c j v eq

/-- Every call in the honest `book` came from a checked issued opening, so
    its gate block also has a disjoint address from every WOTS step. -/
theorem book_block_ne_step {pk : StatefulPublicKey} {t : Transcript}
    {logged : Call} (member : logged ∈ book pk t)
    (k : WotsKey) (c j : Nat) (v : Node) :
    (logged.block pk.seed).bytes pk.seed ≠
      stepInput pk.seed k c j v := by
  obtain ⟨rec,recordMem,callMem⟩ := List.mem_flatMap.mp member
  obtain ⟨z,issued,checkedRec⟩ := List.mem_filterMap.mp recordMem
  obtain ⟨opened,checkedZ,recordEq⟩ := Option.map_eq_some_iff.mp checkedRec
  subst rec
  exact opening_block_ne_step
    (checked_some_opening checkedZ) callMem k c j v

/-- A logged raw input equal to a WOTS step is necessarily a suffix step
    inside a logged WOTS chain call. -/
theorem book_raw_step_is_suffix {pk : StatefulPublicKey} {t : Transcript}
    {logged : Call} (member : logged ∈ book pk t)
    {a : Bytes} (raw : a ∈ logged.rawInputs pk.seed)
    (k : WotsKey) (c j : Nat) (v : Node)
    (step : a = stepInput pk.seed k c j v) :
    ∃ key word values, logged = .chains key word values ∧
      a ∈ chainInputs pk.seed key 0 (key.digits word) values := by
  cases logged with
  | raw block =>
      have head : a = (Call.block pk.seed (.raw block)).bytes pk.seed := by
        simpa only [Call.rawInputs,List.mem_singleton] using raw
      exact False.elim ((book_block_ne_step member k c j v)
        (head.symm.trans step))
  | chains key word values =>
      rcases List.mem_cons.mp raw with head | suffix
      · exact False.elim ((book_block_ne_step member k c j v)
          (head.symm.trans step))
      · exact ⟨key,word,values,rfl,suffix⟩

private theorem walk_input_is_step (seed : Node) (k : WotsKey)
    (c j : Nat) (v : Node) : ∀ (n : Nat) {a : Bytes},
      a ∈ walkInputs seed k c j v n →
        ∃ step x, a = stepInput seed k c step x
  | 0, _, member => by cases member
  | n+1, a, member => by
      rcases List.mem_cons.mp member with head | tail
      · exact ⟨j,v,head⟩
      · exact walk_input_is_step seed k c (j+1)
          (k.step seed c j v) n tail

theorem chain_input_is_step (seed : Node) (k : WotsKey) :
    ∀ (c : Nat) (ds : List Nat) (vs : List Node) {a : Bytes},
      a ∈ chainInputs seed k c ds vs →
        ∃ chain step v, a = stepInput seed k chain step v
  | _, [], _, _, member => by cases member
  | _, _::_, [], _, member => by cases member
  | c, d::ds, v::vs, a, member => by
      rcases List.mem_append.mp member with head | tail
      · obtain ⟨step,x,eq⟩ :=
          walk_input_is_step seed k c d v (WotsC.remaining d) head
        exact ⟨c,step,x,eq⟩
      · exact chain_input_is_step seed k (c+1) ds vs tail

/-- The fresh-gate `Eligible` alternative can never be a released input of
    another logged verifier call. Its only possible raw overlap was a WOTS
    suffix, whose address is disjoint from every candidate gate. -/
theorem eligible_new_gate_not_book_raw
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {o : Opening} (opened : opening pk x = some o)
    {a : Bytes}
    (freshGate : ∃ c ∈ (o.tree.eval pk.seed).calls,
      (c.block pk.seed).bytes pk.seed = a ∧
      ∀ r ∈ book pk t, a ≠ (r.block pk.seed).bytes pk.seed)
    {logged : Call} (member : logged ∈ book pk t)
    (raw : a ∈ logged.rawInputs pk.seed) : False := by
  obtain ⟨key,word,values,rfl,suffix⟩ :=
    eligible_new_gate_book_suffix freshGate member raw
  obtain ⟨candidate,candidateMem,candidateInput,_⟩ := freshGate
  obtain ⟨chain,step,value,input⟩ :=
    chain_input_is_step pk.seed key 0 (key.digits word) values suffix
  exact (opening_block_ne_step opened candidateMem key chain step value)
    (candidateInput.trans input)

omit [HashSemantics] in
/-- With a nonzero public seed, every actual released residual is now a
    WOTS predecessor case sharing a logged suffix input. The fresh-gate
    alternative is impossible at every signing quota. -/
theorem released_operand_only_predecessor
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (residual : letI : HashSemantics := world last
      ReleasedOperand pk t x tr last
        (released pk (bitcoinSchedule l b A e r)))
    (nonzero : pk.seed.val ≠ List.replicate 16 0) :
    letI : HashSemantics := world last
    ∃ o a y, opening pk x = some o ∧
      y ∈ exposedTargets pk t ∧
      ∃ logged ∈ book pk t, a ∈ logged.rawInputs pk.seed ∧
        ∃ k w vs z ws,
          Call.chains k w vs ∈ book pk t ∧
          Call.chains k z ws ∈ (o.tree.eval pk.seed).calls ∧
          (w,vs) ≠ (z,ws) ∧
          a ∈ chainInputs pk.seed k 0 (k.digits z) ws ∧
          Before pk.seed k 0 (k.digits w) vs a y := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,opened,target,eligible,logged,loggedMem,raw⟩ :=
    released_operand_book_input run residual nonzero
  rcases eligible with fresh | predecessor
  · exact False.elim (eligible_new_gate_not_book_raw opened fresh
      loggedMem raw)
  · exact ⟨o,a,y,opened,target,logged,loggedMem,raw,predecessor⟩

omit [HashSemantics] in
/-- Every logged raw overlap with a released predecessor comes from a WOTS
    suffix at the same WOTS key. This isolates the remaining question to
    words and digits used by honest signatures at one site. -/
theorem released_operand_same_site_suffix
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (residual : letI : HashSemantics := world last
      ReleasedOperand pk t x tr last
        (released pk (bitcoinSchedule l b A e r)))
    (nonzero : pk.seed.val ≠ List.replicate 16 0) :
    letI : HashSemantics := world last
    ∃ o a y k w vs z ws donorWord donorValues,
      opening pk x = some o ∧
      y ∈ exposedTargets pk t ∧
      Call.chains k w vs ∈ book pk t ∧
      Call.chains k z ws ∈ (o.tree.eval pk.seed).calls ∧
      (w,vs) ≠ (z,ws) ∧
      a ∈ chainInputs pk.seed k 0 (k.digits z) ws ∧
      Before pk.seed k 0 (k.digits w) vs a y ∧
      Call.chains k donorWord donorValues ∈ book pk t ∧
      a ∈ chainInputs pk.seed k 0 (k.digits donorWord) donorValues := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,opened,target,logged,loggedMem,raw,
    k,w,vs,z,ws,oldMember,newMember,different,candidate,before⟩ :=
      released_operand_only_predecessor run residual nonzero
  have beforeCopy := before
  obtain ⟨i,j,value,_,_,step⟩ := before
  obtain ⟨donorKey,donorWord,donorValues,loggedEq,suffix⟩ :=
    book_raw_step_is_suffix loggedMem raw k (0+i) j value step
  subst logged
  obtain ⟨chain,stepIndex,stepValue,suffixEq⟩ :=
    chain_input_is_step pk.seed donorKey 0
      (donorKey.digits donorWord) donorValues suffix
  have sameKey : donorKey = k :=
    (step_input_same_key pk.seed donorKey k chain stepIndex (0+i) j
      stepValue value (suffixEq.symm.trans step))
  subst donorKey
  exact ⟨o,a,y,k,w,vs,z,ws,donorWord,donorValues,
    opened,target,oldMember,newMember,different,candidate,beforeCopy,
    loggedMem,suffix⟩

omit [HashSemantics] in
/-- The released residual is impossible once honest issued chains at a
    shared WOTS site are shown to be identical. -/
theorem released_operand_impossible_of_site_deterministic
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (residual : letI : HashSemantics := world last
      ReleasedOperand pk t x tr last
        (released pk (bitcoinSchedule l b A e r)))
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    (sameSite : letI : HashSemantics := world last
      BookSiteDeterministic pk t) : False := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,k,w,vs,z,ws,donorWord,donorValues,
    _,_,oldMember,_,_,_,before,donorMember,suffix⟩ :=
      released_operand_same_site_suffix run residual nonzero
  obtain ⟨_,_,_,source⟩ := book_source oldMember
  have bounds := valid_chain_digit_bounds k w vs source.1
  obtain ⟨wordEq,valuesEq⟩ :=
    Prod.mk.inj (sameSite k w vs donorWord donorValues oldMember donorMember)
  subst donorWord
  subst donorValues
  exact predecessor_not_same_suffix bounds.1 bounds.2 before suffix

omit [HashSemantics] in
/-- Every logged chain used in the residual comparison comes from a checked
    issued response that the combined signer actually returned. -/
theorem logged_chain_signer_origin
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table} {k : WotsKey}
    {w : Node} {vs : List Node}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (logged : letI : HashSemantics := world last
      Call.chains k w vs ∈ book pk t) :
    letI : HashSemantics := world last
    ∃ z ∈ t.issued, IssuedFromSigner (keyFromTape l e) z ∧
      ∃ o, checked pk z = some o ∧
        Call.chains k w vs ∈ (o.tree.eval pk.seed).calls := by
  letI : HashSemantics := world last
  obtain ⟨rec,recMem,callMem⟩ := List.mem_flatMap.mp logged
  obtain ⟨z,issued,checkedRec⟩ := List.mem_filterMap.mp recMem
  obtain ⟨o,checkedZ,recEq⟩ := Option.map_eq_some_iff.mp checkedRec
  cases recEq
  exact ⟨z,issued,sampled_game_issued_signed run z issued,
    o,checkedZ,callMem⟩

end Shrincs.Security.ROM.FirstHidden
