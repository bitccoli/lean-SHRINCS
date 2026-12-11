import Proofs.ForestCoverage

namespace Shrincs.Security.DigestSpace
open Stateless ForestCoverage

def encode (i : Fin (2^256)) : Digest := ⟨beBytes 32 i.val,beBytes_length ..⟩
def domain := (List.finRange (2^256)).map encode

attribute [local irreducible] beBytes fromBytes

private theorem encode_inj {a b} (eq : encode a = encode b) : a = b := by
  have h := congrArg (fun d : Digest => fromBytes d.val) eq
  simp only [encode,from_beBytes 32 a.val a.isLt,from_beBytes 32 b.val b.isLt] at h
  exact Fin.ext h

theorem all_digests (d : Digest) : d ∈ domain := by
  obtain ⟨bound,dec⟩ := beBytes_read d.val
  rw [d.property] at bound dec
  exact List.mem_map.mpr ⟨⟨_,bound⟩,List.mem_finRange _,Subtype.ext dec⟩

theorem domain_nodup : domain.Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange _).imp fun h eq => h (encode_inj eq))

@[simp] theorem domain_length : domain.length = 2^256 := by simp [domain]

private theorem fiber {β : Type} [DecidableEq β] (project : Digest → β) (y : β)
    (unused : Digest → Fin n) (recover : ∀ d e, project d = project e → unused d = unused e → d = e) :
    domain.countP (fun x => decide (project x = y)) ≤ n := by
  let xs := domain.filter fun x => decide (project x = y)
  have distinct : xs.Nodup := domain_nodup.filter _
  have inj : (xs.map unused).Nodup := List.pairwise_map.mpr (distinct.imp_of_mem (by
    intro a b ha hb ne eq
    have ea : project a = y := of_decide_eq_true (List.mem_filter.mp ha).2
    have eb : project b = y := of_decide_eq_true (List.mem_filter.mp hb).2
    exact ne (recover _ _ (ea.trans eb.symm) eq)))
  have lim := inj.length_le_of_subset (l₂ := List.finRange n) (fun ⦃x⦄ _ => List.mem_finRange x)
  simpa only [xs,List.length_map,List.length_finRange,List.countP_eq_length_filter] using lim

private theorem bytes_eq {bs cs : Bytes} (len : bs.length = cs.length) (num : fromBytes bs = fromBytes cs) :
    bs = cs := (beBytes_read bs).2.symm.trans (by rw [len,num,(beBytes_read cs).2])

theorem prefix_fiber (y : Node) : domain.countP (fun x => decide (truncate16 x = y)) ≤ 2^128 := by
  let tail := fun d : Digest => d.val.drop 16
  have len (d : Digest) : (tail d).length = 16 := by simp [tail,d.property]
  let unused := fun d : Digest => (⟨fromBytes (tail d),by
    have := (beBytes_read (tail d)).1; rwa [len] at this⟩ : Fin (2^128))
  apply fiber truncate16 y unused
  intro d e hd ht
  have eq := bytes_eq ((len d).trans (len e).symm) (congrArg Fin.val ht)
  exact Subtype.ext (by simpa [tail,truncate16] using congr (congrArg List.append (congrArg Subtype.val hd)) eq)

private def chunk (d : Digest) (start n : Nat) := (d.val.drop start).take n

private theorem chunk_length (d : Digest) {start n} (h : start+n ≤ 32) :
    (chunk d start n).length = n := by simp [chunk,d.property]; omega

private theorem chunk_lt (d : Digest) (start n) (h : start+n ≤ 32) :
    fromBytes (chunk d start n) < 256^n := by
  have b := (beBytes_read (chunk d start n)).1
  rwa [chunk_length d h] at b

private def part (d : Digest) (start n : Nat) := fromBytes (chunk d start n)

private theorem parts_reassemble (d : Digest) :
    chunk d 0 17 ++ (chunk d 17 5 ++ (chunk d 22 2 ++ chunk d 24 8)) = d.val := by
  have tail : chunk d 24 8 = d.val.drop 24 := List.take_of_length_le (by simp [d.property])
  rw [tail]
  have splice (i n : Nat) : chunk d i n ++ d.val.drop (i+n) = d.val.drop i := by
    simp [chunk,← List.drop_drop]
  rw [show 24 = 22 + 2 by decide,splice,show 22 = 17+5 by decide,splice,
      show 17 = 0+17 by decide,splice,List.drop_zero]

private def unused (d : Digest) : Fin (2^198) :=
  ⟨(((part d 0 17 % 2^123)*16 + part d 17 5 / 2^36)*128 + part d 22 2 / 512)*2^64 + part d 24 8,by
    have h1 : part d 17 5 < 2^40 := chunk_lt d _ _ (by decide)
    have h2 : part d 22 2 < 2^16 := chunk_lt d _ _ (by decide)
    have h3 : part d 24 8 < 2^64 := chunk_lt d _ _ (by decide)
    omega⟩

private theorem first_index (d : Digest) :
    (selectDigest d).indices.headD 0 = part d 0 17 / 2^123 := by
  let v := fromBytes (d.val.take 17)
  have top : digits (v >>> 6) 13 10 = (((v >>> 6) >>> (13*9)) % 8192) :: digits (v >>> 6) 13 9 := by
    simp [digits,show 10 = 9+1 by decide,List.range_succ]
  change ((digits (v >>> 6) 13 10).mapIdx _).headD 0 = _
  rw [top]
  simp only [List.mapIdx_cons,List.headD_cons,Nat.zero_add,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  change part d 0 17 / 2^123 % 8192 = part d 0 17 / 2^123
  have h : part d 0 17 < 2^136 := chunk_lt d _ _ (by decide)
  omega

attribute [local irreducible] chunk

private theorem address_parts {d e : Digest} (h : firstAddress d = firstAddress e) :
    part d 0 17 / 2^123 = part e 0 17 / 2^123 ∧
    part d 17 5 % 2^36 = part e 17 5 % 2^36 ∧ part d 22 2 % 512 = part e 22 2 % 512 := by
  have addr := congrArg (fun a : RawAddress => a.val.val) h
  obtain ⟨pos,role⟩ := statelessAddress_injective addr
  obtain ⟨leaf,_,coord⟩ := StatelessRole.forsTree.inj role
  have tree := congrArg (fun p : Position => p.index.toNat) pos
  have idx := congrArg UInt32.toNat coord
  have ix (x : Digest) : (selectDigest x).indices.headD 0 < 8192 := by
    rw [first_index]; have : part x 0 17 < 2^136 := chunk_lt x 0 17 (by decide); omega
  change ((selectDigest d).indices.headD 0) % 2^32 = ((selectDigest e).indices.headD 0) % 2^32 at idx
  rw [Nat.mod_eq_of_lt (by have := ix d; omega),Nat.mod_eq_of_lt (by have := ix e; omega),first_index,first_index] at idx
  have l := congrArg UInt32.toNat leaf
  change (fromBytes _ % 512) % 2^32 = (fromBytes _ % 512) % 2^32 at l
  change (fromBytes _ % 2^36) % 2^64 = (fromBytes _ % 2^36) % 2^64 at tree
  refine ⟨idx,?_,?_⟩ <;> unfold part chunk <;> omega

theorem address_fiber (y : RawAddress) : domain.countP (fun x => decide (firstAddress x = y)) ≤ 2^198 := by
  apply fiber firstAddress y unused
  intro d e address residual
  obtain ⟨a,b,c⟩ := address_parts address
  have u := congrArg Fin.val residual
  change (((_ % 2^123)*16 + _ / 2^36)*128 + _ / 512)*2^64 + _ =
      (((_ % 2^123)*16 + _ / 2^36)*128 + _ / 512)*2^64 + _ at u
  have bds (x : Digest) : part x 17 5 < 2^40 ∧ part x 22 2 < 2^16 ∧ part x 24 8 < 2^64 :=
    ⟨chunk_lt x 17 5 (by decide),chunk_lt x 22 2 (by decide),chunk_lt x 24 8 (by decide)⟩
  obtain ⟨bd,cd,dd⟩ := bds d
  obtain ⟨be,ce,de⟩ := bds e
  have recover (i n : Nat) (h : i+n ≤ 32) (eq : part d i n = part e i n) : chunk d i n = chunk e i n :=
    bytes_eq ((chunk_length _ h).trans (chunk_length _ h).symm) (by simpa only [part] using eq)
  apply Subtype.ext
  rw [← parts_reassemble d,← parts_reassemble e,
    recover 0 17 (by decide) (by omega),recover 17 5 (by decide) (by omega),
    recover 22 2 (by decide) (by omega),recover 24 8 (by decide) (by omega)]

/-- Pack the site into 45 bits and retain the ten local indices. -/
def selected (d : Digest) : Nat × List Nat :=
  ((selectDigest d).tree*512+(selectDigest d).leaf,
    digits (fromBytes (d.val.take 17) >>> 6) 13 10)

private def spare (d : Digest) :=
  (((part d 0 17 % 64)*16 + part d 17 5 / 2^36)*128 + part d 22 2 / 512)*2^64 + part d 24 8

private theorem chunk_bounds (d : Digest) : part d 0 17 < 2^136 ∧ part d 17 5 < 2^40 ∧
    part d 22 2 < 2^16 ∧ part d 24 8 < 2^64 :=
  ⟨chunk_lt d 0 17 (by decide),chunk_lt d 17 5 (by decide),
    chunk_lt d 22 2 (by decide),chunk_lt d 24 8 (by decide)⟩

private theorem spare_lt (d : Digest) : spare d < 2^81 := by
  obtain ⟨_,b,c,f⟩ := chunk_bounds d
  unfold spare; omega

attribute [local semireducible] chunk

private theorem selection_inj {d e : Digest} (h : selected d = selected e) (sp : spare d = spare e) : d = e := by
  obtain ⟨site,ds⟩ := Prod.mk.inj h
  have val := congrArg (radixValue (2^13)) ds
  simp only [radix_digits,Nat.shiftRight_eq_div_pow] at val
  change (part d 0 17 / 64) % 2^130 = (part e 0 17 / 64) % 2^130 at val
  change part d 17 5 % 2^36 *512 + part d 22 2%512 = part e 17 5 %2^36 *512 + part e 22 2%512 at site
  unfold spare at sp
  obtain ⟨ad,bd,cd,dd⟩ := chunk_bounds d
  obtain ⟨ae,be,ce,de⟩ := chunk_bounds e
  have recover (i n : Nat) (hi : i+n ≤ 32) (eq : part d i n = part e i n) : chunk d i n = chunk e i n :=
    bytes_eq ((chunk_length _ hi).trans (chunk_length _ hi).symm) eq
  apply Subtype.ext
  rw [← parts_reassemble d,← parts_reassemble e,
    recover 0 17 (by decide) (by omega),recover 17 5 (by decide) (by omega),
    recover 22 2 (by decide) (by omega),recover 24 8 (by decide) (by omega)]

theorem selected_fiber (y : Nat × List Nat) :
    domain.countP (fun x => decide (selected x = y)) ≤ 2^81 :=
  fiber selected y (fun d => ⟨spare d,spare_lt d⟩)
    (fun _ _ eq rest => selection_inj eq (congrArg Fin.val rest))

private theorem selected_mem (d : Digest) : selected d ∈ selections := by
  apply List.mem_flatMap.mpr
  let ds := (selected d).2
  refine ⟨(selected d).1,List.mem_range.mpr ?_,List.mem_map.mpr ⟨ds,?_,rfl⟩⟩
  · change _ % 2^36 * 512 + _ % 512 < 2^45
    omega
  · have ok (xs : List Nat) (valid : ∀ x ∈ xs, x ∈ leaves) : xs ∈ Grinding.draws leaves xs.length := by
      induction xs with
      | nil => simp [Grinding.draws]
      | cons v vs ih =>
        exact List.mem_flatMap.mpr ⟨v,valid v List.mem_cons_self,
          List.mem_map.mpr ⟨vs,ih (fun x hx => valid x (List.mem_cons_of_mem _ hx)),rfl⟩⟩
    have size : ds.length = 10 := digits_length ..
    rw [← size]
    apply ok
    intro v hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (Nat.mod_lt _ (by decide))

attribute [local irreducible] domain selections

private theorem selection_upper (p : Nat × List Nat → Bool) :
    domain.countP (fun d => p (selected d)) ≤ selections.countP p * 2^81 := by
  let xs := domain.filter fun d => p (selected d)
  let ys := selections.filter p
  let pack := fun d => (selected d,spare d)
  have nd : (xs.map pack).Nodup := List.pairwise_map.mpr
    ((domain_nodup.filter _).imp (fun ne eq => ne (selection_inj (congrArg Prod.fst eq) (congrArg Prod.snd eq))))
  have sub : xs.map pack ⊆ ys.flatMap (fun sel => (List.range (2^81)).map (sel,·)) := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
    exact List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨selected_mem d,(List.mem_filter.mp hd).2⟩,
      List.mem_map.mpr ⟨_,List.mem_range.mpr (spare_lt d),rfl⟩⟩
  have len (ss : List (Nat × List Nat)) (n : Nat) :
      (ss.flatMap fun sel => (List.range n).map (sel,·)).length = ss.length*n := by
    simp [List.length_flatMap,List.map_const']
  simpa only [xs,ys,List.length_map,len,List.countP_eq_length_filter] using nd.length_le_of_subset sub

/-- Exact uniformity, over every 32-byte digest. Each normalized selection has
    81 discarded bits, including the padding at all three slice boundaries. -/
theorem selection_uniform (p : Nat × List Nat → Bool) :
    domain.countP (fun d => p (selected d)) = selections.countP p * 2^81 := by
  have yes := selection_upper p
  have no := selection_upper (fun s => !p s)
  have split := List.length_eq_countP_add_countP (fun d => p (selected d)) (l := domain)
  have parts := List.length_eq_countP_add_countP p (l := selections)
  rw [domain_length] at split
  rw [selection_count] at parts
  have neg (v : Bool) : decide (¬ v = true) = !v := by cases v <;> rfl
  simp only [neg] at split parts
  omega

theorem fixed_history_digests (rows : Nat → List (Nat → Bool)) (len : ∀ s, (rows s).length = 10) :
    domain.countP (fun d => accepts (rows (selected d).1) (selected d).2) =
      (sites.map fun s => ((rows s).map fun p => leaves.countP p).prod).sum * 2^81 := by
  exact (selection_uniform (fun (s,xs) => accepts (rows s) xs)).trans
    (congrArg (· * 2^81) (fixed_history rows len))

def siteOf (id : Nat) : Site := ⟨⟨0,(id/512).toUInt64⟩,id%512⟩

theorem selected_site (d : Digest) : siteOf (selected d).1 = (selectDigest d).bottom := by
  have lim : (selectDigest d).leaf < 512 := Nat.mod_lt _ (by decide)
  have a : ((selectDigest d).tree*512+(selectDigest d).leaf)/512 = (selectDigest d).tree := by omega
  have b : ((selectDigest d).tree*512+(selectDigest d).leaf)%512 = (selectDigest d).leaf := by omega
  simp only [siteOf,selected,Selection.bottom,a,b]

/-- Specialization to a fixed public signing history and the actual BIP
    addresses. A new independent 32-byte message digest is the only draw. -/
theorem fixed_public_history (pk : StatefulPublicKey) (t : Transcript) :
    let log := published pk t
    let rows := fun s => rowsAt log (siteOf s) 0 10
    domain.countP (fun d => accepts (rowsAt log (selectDigest d).bottom 0 10) (selected d).2) =
      (sites.map fun s => ((rows s).map fun p => leaves.countP p).prod).sum * 2^81 := by
  simpa only [selected_site] using
    fixed_history_digests (fun s => rowsAt (published pk t) (siteOf s) 0 10) (fun _ => rows_length ..)

end Shrincs.Security.DigestSpace
