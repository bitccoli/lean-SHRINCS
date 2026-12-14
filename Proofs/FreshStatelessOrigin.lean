import Proofs.FreshStatefulOnly

set_option exponentiation.threshold 512

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

/-- In any depth-eight mixed-path sampled game, a fresh no-hit operand cannot
    come from keygen, issued inspection, or a stateful signer. Its honest
    producer must be a stateless-tag signing invocation. -/
theorem fresh_prequery_stateless_signer_origin
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (depth : l.depth = 8)
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    (fresh : FreshPrequery pk t x tr last) :
    letI : HashSemantics := world last
    ∃ o a y, opening pk x = some o ∧
      y ∈ exposedTargets pk t ∧ Eligible pk t o a y ∧
      a ∉ inputs evalHash (keyProgram l e) ∧
      (∃ z ∈ t.issued, z.signature.head? = some 255 ∧
        ∃ q rand,
          let k := (keyProgram l e).read evalHash
          let p := Oracle.sign (query .signing) z.message z.context k q rand
          p.read evalHash = .ok z.signature ∧ a ∈ inputs evalHash p) ∧
      FirstOrdinaryOperand tr a := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,opened,target,eligible,notKeygen,
    ⟨z,issued,q,rand,signed,input⟩,firstOrd⟩ :=
    fresh_prequery_signer_origin run fresh nonzero
  let k := keyFromTape l e
  have pkEq : pk = k.publicKey := sampled_game_public_key run
  have fields := keyFromTape_fields l e
  have skEq : k.skSeed = (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node) := fields.1
  have prfEq : k.skPrf = (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node) := fields.2.1
  have layoutEq : k.layout = l := fields.2.2.1
  have seedEq : k.publicKey.seed = (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) := fields.2.2.2
  have tag : z.signature.head? = some 255 := by
    by_cases tag : z.signature.head? = some 255
    · exact tag
    · rw [pkEq] at eligible nonzero
      rw [keyProgram_read] at signed input
      change a ∉ inputs evalHash
        (Oracle.generateKey (query .keygen)
          (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node)
          (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node)
          (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) l) at notKeygen
      cases shape : l.shape with
      | ux =>
          have shapeK : k.layout.shape = .ux := by rw [layoutEq]; exact shape
          have depthK : k.layout.depth = 8 := by rw [layoutEq]; exact depth
          exact False.elim ((eligible_not_ux_dispatch _ _ _ l k skEq
            layoutEq seedEq shapeK depthK z.message z.context q rand
            z.signature signed tag eligible nonzero notKeygen) input)
      | bx =>
          have shapeK : k.layout.shape = .bx := by rw [layoutEq]; exact shape
          exact False.elim ((eligible_not_bx_dispatch _ _ _ l k skEq
            layoutEq seedEq shapeK z.message z.context q rand
            z.signature signed tag eligible nonzero notKeygen) input)
  exact ⟨o,a,y,opened,target,eligible,notKeygen,
    ⟨z,issued,tag,q,rand,signed,input⟩,firstOrd⟩

end Shrincs.Security.ROM.FirstHidden
