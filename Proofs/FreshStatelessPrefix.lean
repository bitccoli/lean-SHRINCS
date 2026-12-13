import Proofs.FreshStatelessDispatch

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

private theorem sl_hmac_pad_prefix16 (prf : Node) (mask : UInt8)
    (tail : Bytes) :
    (((prf.val ++ List.replicate 48 0).map (· ^^^ mask) ++ tail).drop 16).take 16 =
      List.replicate 16 mask := by
  simp [List.map_append,prf.property]

theorem eligible_not_stateless_hmac [HashSemantics]
    {pk : StatefulPublicKey} {t : Transcript} {o : Opening}
    {a : Bytes} {y : Node} (eligible : Eligible pk t o a y)
    (prf : Node) (tail : Bytes) :
    a ∉ inputs evalHash
      (Oracle.hmac (query .signing)
        (prf.val ++ List.replicate 48 0) tail) := by
  simp only [Oracle.hmac,inputs_bind,inputs_map]
  intro member
  rcases List.mem_append.mp member with inner | outer
  · have eq : a = (prf.val ++ List.replicate 48 0).map (· ^^^ 0x36) ++ tail := by
      simpa [inputs,query,Query.audit] using inner
    have padded := eligible_padded_prefix16 eligible
    rw [eq,sl_hmac_pad_prefix16] at padded
    simp at padded
  · let d := (query .signing
        ((prf.val ++ List.replicate 48 0).map (· ^^^ 0x36) ++ tail)).read evalHash
    have eq : a = (prf.val ++ List.replicate 48 0).map (· ^^^ 0x5c) ++ d.val := by
      simpa [inputs,query,Query.audit,d] using outer
    have padded := eligible_padded_prefix16 eligible
    rw [eq,sl_hmac_pad_prefix16] at padded
    simp at padded

theorem eligible_not_stateless_selection [HashSemantics]
    {pk : StatefulPublicKey} {t : Transcript} {o : Opening}
    {a : Bytes} {y : Node} (eligible : Eligible pk t o a y)
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    (r : Node) (f : Bytes) :
    a ∉ inputs evalHash (Oracle.selection (query .signing) pk r f) := by
  simp only [Oracle.selection,inputs_bind,inputs_map]
  intro member
  rcases List.mem_append.mp member with inner | outer
  · exact (eligible_ne_seed_inner eligible nonzero r (pk.slRoot.val ++ f))
      (by simpa [inputs,query,Query.audit,List.append_assoc] using inner)
  · let d := (query .signing (r.val ++ pk.seed.val ++ pk.slRoot.val ++ f)).read evalHash
    have short : (r.val ++ pk.seed.val ++ d.val ++ [0,0,0,0]).length < 86 := by
      simp [r.property,pk.seed.property,d.property]
    exact (eligible_ne_short eligible short)
      (by simpa [inputs,query,Query.audit,d,List.append_assoc] using outer)

/-- After excluding HMAC and message selection, every eligible stateless
    signer input lies in FORS opening/recovery or the XMSS signing layers. -/
theorem eligible_stateless_signer_tail [HashSemantics]
    (k : StatefulSecretKey) (f : Bytes) (rand : Option Node)
    {t : Transcript} {o : Opening} {a : Bytes} {y : Node}
    (eligible : Eligible k.publicKey t o a y)
    (nonzero : k.publicKey.seed.val ≠ List.replicate 16 0)
    (member : a ∈ inputs evalHash (Oracle.slSign (query .signing) k f rand)) :
    let r := (Oracle.hmac (query .signing)
      (k.skPrf.val ++ List.replicate 48 0)
      ((rand.getD k.publicKey.seed).val ++ f)).read evalHash
    let sel := (Oracle.selection (query .signing) k.publicKey r f).read evalHash
    let fsQuery := sel.indices.mapM
      (Oracle.forsOpen (query .signing) k.publicKey.seed k.skSeed sel.bottom)
    let fs := fsQuery.read evalHash
    let root := (Oracle.recoverForest (query .signing)
      k.publicKey.seed sel fs.flatten).read evalHash
    a ∈ inputs evalHash fsQuery ∨
      a ∈ inputs evalHash
        (Oracle.recoverForest (query .signing)
          k.publicKey.seed sel fs.flatten) ∨
      a ∈ inputs evalHash
        (Oracle.signLayers (query .signing)
          k.publicKey.seed k.skSeed root sel.sites) := by
  intro r sel fsQuery fs root
  simp only [Oracle.slSign,inputs_bind] at member
  simp only [List.mem_append] at member
  rcases member with hmac | selection | fors | recover | layers | pureCall
  · exact False.elim (eligible_not_stateless_hmac eligible k.skPrf
      ((rand.getD k.publicKey.seed).val ++ f) hmac)
  · exact False.elim (eligible_not_stateless_selection eligible nonzero r f selection)
  · exact Or.inl fors
  · exact Or.inr (Or.inl recover)
  · exact Or.inr (Or.inr layers)
  · cases pureCall

end Shrincs.Security.ROM.FirstHidden
