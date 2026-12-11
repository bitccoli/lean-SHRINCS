import Proofs.OriginMaterial

namespace Shrincs.Security.ROM.FirstHidden
open Shared
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] slTreeOriginQuery sfTreeOriginQuery

/-- The two root computations retain their source expressions while the
    second computation receives the first root in its key record. -/
def keygenAtHeightOriginQuery (height : Nat) (r : Phase)
    (sk prf seed : Node) (layout : Layout) : OriginQuery StatefulSecretKey :=
  let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
  (slTreeOriginQuery r frame [] ⟨4,0⟩ height 0).bindAt frame []
    fun sl tr =>
      let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.value,seed⟩⟩
      (sfTreeOriginQuery r base tr Fxmss.root layout.depth).bindAt frame tr
        fun sf _ => .done {base with publicKey := ⟨seed,sl.value,sf.value⟩}

theorem keygenAtHeight_origin_sound (height : Nat) (r : Phase)
    (sk prf seed : Node) (layout : Layout) :
    let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
    (keygenAtHeightOriginQuery height r sk prf seed layout).SourceSound
      frame [] := by
  let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
  let slQ := slTreeOriginQuery r frame [] ⟨4,0⟩ height 0
  change (slQ.bindAt frame [] (fun sl tr =>
    let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.value,seed⟩⟩
    (sfTreeOriginQuery r base tr Fxmss.root layout.depth).bindAt frame tr
      fun sf _ => .done {base with publicKey := ⟨seed,sl.value,sf.value⟩})).SourceSound
        frame []
  apply OriginQuery.bindAt_sound_reachable frame [] slQ _
    (sl_tree_origin_sound r frame [] ⟨4,0⟩ height 0)
  apply OriginQuery.allDoneAt_mono frame [] slQ
    (fun _ _ => True) _ (OriginQuery.allDoneAt_true frame [] slQ)
  intro sl tr _
  let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.value,seed⟩⟩
  have same : SameMaterial base frame := ⟨rfl,rfl,rfl⟩
  let sfQ := sfTreeOriginQuery r base tr Fxmss.root layout.depth
  apply OriginQuery.bindAt_sound_reachable frame tr sfQ _
    (sfQ.sourceSound_same_material same tr
      (sf_tree_origin_sound r base tr Fxmss.root layout.depth))
  exact OriginQuery.allDoneAt_true frame tr sfQ

theorem keygenAtHeight_origin_erases (height : Nat) (r : Phase)
    (sk prf seed : Node) (layout : Layout) :
    let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
    (keygenAtHeightOriginQuery height r sk prf seed layout).erase frame [] =
      keygenAtHeight height r sk prf seed layout := by
  let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
  let slQ := slTreeOriginQuery r frame [] ⟨4,0⟩ height 0
  let continuation : OriginNode → Trace → OriginQuery StatefulSecretKey :=
    fun sl tr =>
      let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.value,seed⟩⟩
      (sfTreeOriginQuery r base tr Fxmss.root layout.depth).bindAt frame tr
        fun sf _ => .done {base with publicKey := ⟨seed,sl.value,sf.value⟩}
  let ordinary : OriginNode → Query StatefulSecretKey := fun sl =>
    let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.value,seed⟩⟩
    Oracle.fxValue (query r) base Fxmss.root layout.depth >>=
      fun sf => pure {base with publicKey := ⟨seed,sl.value,sf⟩}
  have back : slQ.AllDoneAt frame []
      (fun sl tr => ((continuation sl tr).erase frame tr >>=
        fun result => pure (id result)) = ordinary sl) := by
    apply OriginQuery.allDoneAt_mono frame [] slQ (fun _ _ => True) _
      (OriginQuery.allDoneAt_true frame [] slQ)
    intro sl tr _
    let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl.value,seed⟩⟩
    have same : SameMaterial base frame := ⟨rfl,rfl,rfl⟩
    let sfQ := sfTreeOriginQuery r base tr Fxmss.root layout.depth
    have finish : sfQ.AllDoneAt frame tr
        (fun sf tr' =>
          ((OriginQuery.done {base with publicKey :=
            ⟨seed,sl.value,sf.value⟩}).erase frame tr' >>=
              fun result => pure (id result)) =
            pure {base with publicKey := ⟨seed,sl.value,sf.value⟩}) := by
      apply OriginQuery.allDoneAt_mono frame tr sfQ (fun _ _ => True) _
        (OriginQuery.allDoneAt_true frame tr sfQ)
      intro sf tr' _
      rfl
    change ((sfQ.bindAt frame tr (fun sf _ => .done {base with publicKey :=
      ⟨seed,sl.value,sf.value⟩})).erase frame tr >>=
        fun result => pure (id result)) = ordinary sl
    have mapped :
        ((sfQ.bindAt frame tr (fun sf _ => .done {base with publicKey :=
          ⟨seed,sl.value,sf.value⟩})).erase frame tr >>=
          fun result => pure (id result)) =
        (sfQ.erase frame tr >>= fun sf => pure {base with publicKey :=
          ⟨seed,sl.value,sf.value⟩}) :=
      OriginQuery.erase_bindAt_map_reachable frame tr sfQ
        (fun sf _ => .done {base with publicKey := ⟨seed,sl.value,sf.value⟩})
        id (fun sf => pure {base with publicKey := ⟨seed,sl.value,sf.value⟩})
        finish
    rw [mapped]
    change (sfQ.erase frame tr >>= fun sf => pure {base with publicKey :=
      ⟨seed,sl.value,sf.value⟩}) = ordinary sl
    rw [← sfQ.erase_same_material same tr]
    have mapBind :
        (sfQ.erase base tr >>= fun sf => pure {base with publicKey :=
          ⟨seed,sl.value,sf.value⟩}) =
        ((sfQ.erase base tr >>= fun sf => pure sf.value) >>=
          fun sf => pure {base with publicKey := ⟨seed,sl.value,sf⟩}) := by simp
    rw [mapBind,sf_tree_origin_erases]
  have mapped : ((slQ.bindAt frame [] continuation).erase frame [] >>=
      fun result => pure (id result)) =
      slQ.erase frame [] >>= ordinary :=
    OriginQuery.erase_bindAt_map_reachable frame [] slQ continuation
      id ordinary back
  change (slQ.bindAt frame [] continuation).erase frame [] = _
  have mapped' : (slQ.bindAt frame [] continuation).erase frame [] =
      slQ.erase frame [] >>= ordinary := by simpa using mapped
  rw [mapped']
  change (slQ.erase frame [] >>= ordinary) = _
  have mapBind : (slQ.erase frame [] >>= ordinary) =
      ((slQ.erase frame [] >>= fun sl => pure sl.value) >>=
        fun slRoot =>
          let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,slRoot,seed⟩⟩
          Oracle.fxValue (query r) base Fxmss.root layout.depth >>=
            fun sf => pure {base with publicKey := ⟨seed,slRoot,sf⟩}) := by
    simp [ordinary]
  rw [mapBind,sl_tree_origin_erases]
  rfl

theorem pinned_keygen_origin_erases (r : Phase)
    (sk prf seed : Node) (layout : Layout) :
    let frame : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,seed,seed⟩⟩
    (keygenAtHeightOriginQuery Params.xmssHeight r sk prf seed layout).erase
      frame [] = Oracle.generateKey (query r) sk prf seed layout := by
  simpa only [keygenAtHeight_pinned] using
    keygenAtHeight_origin_erases Params.xmssHeight r sk prf seed layout

end Shrincs.Security.ROM.FirstHidden
