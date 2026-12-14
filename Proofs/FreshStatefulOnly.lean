import Proofs.FreshStatefulOnlyTag

set_option exponentiation.threshold 512

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay

theorem keyFromTape_fields [HashSemantics] (l : Layout) (e : Fin (2^384)) :
    let k := keyFromTape l e
    k.skSeed = (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node) ∧
    k.skPrf = (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node) ∧
    k.layout = l ∧
    k.publicKey.seed = (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) := by
  simp [keyFromTape,generateKey]

/-- No fresh no-hit residual can originate in an issued stateful BXMSS signer
    when the completed actual game has no stateless signing quota. -/
theorem bx_stateful_only_no_fresh_prequery
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (shape : l.shape = .bx)
    (noSl : b.stateless = 0)
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    (fresh : FreshPrequery pk t x tr last) : False := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,opened,target,eligible,notKeygen,
    ⟨z,issued,q,rand,signed,input⟩,_⟩ :=
    fresh_prequery_signer_origin run fresh nonzero
  have pkEq : pk = (keyFromTape l e).publicKey := sampled_game_public_key run
  have tag := sampled_stateful_only_issued_tag run noSl issued
  let k := keyFromTape l e
  have fields := keyFromTape_fields l e
  have skEq : k.skSeed = (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node) := fields.1
  have prfEq : k.skPrf = (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node) := fields.2.1
  have layoutEq : k.layout = l := fields.2.2.1
  have seedEq : k.publicKey.seed = (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) := fields.2.2.2
  have shapeK : k.layout.shape = .bx := by rw [layoutEq]; exact shape
  rw [pkEq] at eligible nonzero
  rw [keyProgram_read] at signed input
  change a ∉ inputs evalHash
    (Oracle.generateKey (query .keygen)
      (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node)
      (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node)
      (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) l) at notKeygen
  exact (eligible_not_bx_dispatch _ _ _ l k skEq layoutEq seedEq shapeK
    z.message z.context q rand z.signature signed tag eligible nonzero
    notKeygen) input

/-- The matching UXMSS result covers every selected leaf, so no special
    counter-zero premise is needed even though this profile permits one use. -/
theorem ux_stateful_only_no_fresh_prequery
    {l : Layout} {b : Budget} {A : Adversary n}
    {e : Fin (2^384)} {r : Fin n} {ds : List Digest}
    {pk : StatefulPublicKey} {t : Transcript} {x : Triple}
    {tr : Trace} {last : Table}
    (run : (game l b A e r).sample ⟨[],ds⟩ =
      some ((pk,some (t,x,true)),tr,last))
    (shape : l.shape = .ux) (depth : l.depth = 8)
    (noSl : b.stateless = 0)
    (nonzero : pk.seed.val ≠ List.replicate 16 0)
    (fresh : FreshPrequery pk t x tr last) : False := by
  letI : HashSemantics := world last
  obtain ⟨o,a,y,opened,target,eligible,notKeygen,
    ⟨z,issued,q,rand,signed,input⟩,_⟩ :=
    fresh_prequery_signer_origin run fresh nonzero
  have pkEq : pk = (keyFromTape l e).publicKey := sampled_game_public_key run
  have tag := sampled_stateful_only_issued_tag run noSl issued
  let k := keyFromTape l e
  have fields := keyFromTape_fields l e
  have skEq : k.skSeed = (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node) := fields.1
  have prfEq : k.skPrf = (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node) := fields.2.1
  have layoutEq : k.layout = l := fields.2.2.1
  have seedEq : k.publicKey.seed = (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) := fields.2.2.2
  have shapeK : k.layout.shape = .ux := by rw [layoutEq]; exact shape
  have depthK : k.layout.depth = 8 := by rw [layoutEq]; exact depth
  rw [pkEq] at eligible nonzero
  rw [keyProgram_read] at signed input
  change a ∉ inputs evalHash
    (Oracle.generateKey (query .keygen)
      (⟨beBytes 16 (e.val/2^256),beBytes_length ..⟩ : Node)
      (⟨beBytes 16 (e.val/2^128),beBytes_length ..⟩ : Node)
      (⟨beBytes 16 e.val,beBytes_length ..⟩ : Node) l) at notKeygen
  exact (eligible_not_ux_dispatch _ _ _ l k skEq layoutEq seedEq shapeK depthK
    z.message z.context q rand z.signature signed tag eligible nonzero
    notKeygen) input

end Shrincs.Security.ROM.FirstHidden
