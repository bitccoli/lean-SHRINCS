import Proofs.PublishedPrefixes

namespace Shrincs.Security.Shared
open Shrincs.Security.Replay

/-- Every hash call in the audited program has the same phase tag. -/
def PhaseOnly (role : Phase) (program : Query α) : Prop :=
  ∀ H entry, entry ∈ (program.audit H).2 → entry.phase = role

theorem phase_pure (role : Phase) (value : α) :
    PhaseOnly role (.done value) := by
  intro H entry member
  cases member

theorem phase_query (role : Phase) (input : Bytes) :
    PhaseOnly role (query role input) := by
  intro H entry member
  simp [query,Query.audit] at member
  subst entry
  rfl

theorem phase_bind (role : Phase) (program : Query α)
    (next : α → Query β)
    (front : PhaseOnly role program)
    (back : ∀ value, PhaseOnly role (next value)) :
    PhaseOnly role (program >>= next) := by
  intro H entry member
  rw [audit_bind] at member
  exact (List.mem_append.mp member).elim
    (front H entry) (back _ H entry)

theorem phase_map (role : Phase) (program : Query α)
    (f : α → β) (front : PhaseOnly role program) :
    PhaseOnly role (f <$> program) := by
  change PhaseOnly role (program >>= fun value => .done (f value))
  exact phase_bind role program _ front
    (fun value => phase_pure role (f value))

theorem phase_mapM (role : Phase) (xs : List α)
    (f : α → Query β)
    (each : ∀ value ∈ xs, PhaseOnly role (f value)) :
    PhaseOnly role (xs.mapM f) := by
  induction xs with
  | nil => exact phase_pure role []
  | cons x rest ih =>
      simp only [List.mapM_cons]
      apply phase_bind role (f x)
      · exact each x List.mem_cons_self
      · intro value
        apply phase_bind role (rest.mapM f)
        · exact ih (fun v member =>
            each v (List.mem_cons_of_mem _ member))
        · intro tail
          exact phase_pure role (value :: tail)

theorem phase_walk (role : Phase)
    (step : Nat → α → Query α)
    (each : ∀ start value, PhaseOnly role (step start value))
    (start : Nat) (value : α) (count : Nat) :
    PhaseOnly role (WotsC.walk step start value count) := by
  induction count generalizing start value with
  | zero => exact phase_pure role value
  | succ count ih =>
      exact phase_bind role (step start value)
        (fun next => WotsC.walk step (start+1) next count)
        (each start value) (fun next => ih (start+1) next)

theorem phase_tree (role : Phase)
    (leaf : Nat → Query Node)
    (parent : Nat → Nat → Node → Node → Query Node)
    (leaves : ∀ index, PhaseOnly role (leaf index))
    (parents : ∀ height index left right,
      PhaseOnly role (parent height index left right))
    (height index : Nat) :
    PhaseOnly role (Oracle.tree leaf parent height index) := by
  induction height generalizing index with
  | zero => exact leaves index
  | succ height ih =>
      apply phase_bind role (Oracle.tree leaf parent height (2*index))
      · exact ih (2*index)
      · intro left
        apply phase_bind role
          (Oracle.tree leaf parent height (2*index+1))
        · exact ih (2*index+1)
        · intro right
          exact parents (height+1) index left right

theorem phase_node_hash (role : Phase) (input : Bytes) :
    PhaseOnly role (truncate16 <$> query role input) :=
  phase_map role _ _ (phase_query role input)

theorem phase_sf_secret (role : Phase)
    (k : StatefulSecretKey) (position : Position) (chain : Nat) :
    PhaseOnly role (Oracle.sfSecret (query role) k position chain) := by
  unfold Oracle.sfSecret
  exact phase_node_hash role _

theorem phase_sl_secret (role : Phase) (seed sk : Node)
    (site : Stateless.Site) (chain : Nat) :
    PhaseOnly role (Oracle.slSecret (query role) seed sk site chain) := by
  unfold Oracle.slSecret Oracle.tweak
  exact phase_node_hash role _

theorem phase_sf_step (role : Phase) (seed : Node)
    (position : Position) (chain step : Nat) (value : Node) :
    PhaseOnly role
      (Oracle.sfStep (query role) seed position chain step value) := by
  change PhaseOnly role (truncate16 <$> query role _)
  exact phase_node_hash role _

theorem phase_sl_step (role : Phase) (seed : Node)
    (site : Stateless.Site) (chain step : Nat) (value : Node) :
    PhaseOnly role
      (Oracle.slStep (query role) seed site chain step value) := by
  unfold Oracle.slStep Oracle.tweak
  exact phase_node_hash role _

theorem phase_sl_parent (role : Phase) (seed : Node)
    (position : Position) (height index : Nat) (left right : Node) :
    PhaseOnly role
      (Oracle.slParent (query role) seed position height index left right) := by
  unfold Oracle.slParent Oracle.tweak
  exact phase_node_hash role _

theorem phase_sf_parent (role : Phase) (seed : Node)
    (position : Position) (left right : Node) :
    PhaseOnly role
      (parentHash (query role) seed position left right) := by
  change PhaseOnly role (truncate16 <$> query role _)
  exact phase_node_hash role _

theorem phase_sf_public_leaf_hash (role : Phase) (seed : Node)
    (position : Position) (tips : List Node) :
    PhaseOnly role
      (truncate16 <$> query role
        (paddedSeed seed ++ addressBytes position .wotsPk ++
          tips.flatMap Subtype.val)) :=
  phase_node_hash role _

theorem phase_sf_leaf (role : Phase)
    (k : StatefulSecretKey) (location : Location) :
    PhaseOnly role (Oracle.sfLeaf (query role) k location) := by
  unfold Oracle.sfLeaf
  apply phase_bind role
  · apply phase_mapM role (List.range 32)
    intro chain _
    apply phase_bind role (Oracle.sfSecret (query role) k
      location.position chain)
    · exact phase_sf_secret role k location.position chain
    · intro secret
      exact phase_walk role
        (Oracle.sfStep (query role) k.publicKey.seed location.position chain)
        (fun step value => phase_sf_step role k.publicKey.seed
          location.position chain step value)
        0 secret 15
  · intro tips
    exact phase_sf_public_leaf_hash role k.publicKey.seed
      location.position tips

theorem phase_sl_leaf (role : Phase) (seed sk : Node)
    (position : Position) (index : Nat) :
    PhaseOnly role
      (Oracle.slLeaf (query role) seed sk position index) := by
  unfold Oracle.slLeaf
  apply phase_bind role
  · apply phase_mapM role (List.range 35)
    intro chain _
    apply phase_bind role
      (Oracle.slSecret (query role) seed sk ⟨position,index⟩ chain)
    · exact phase_sl_secret role seed sk ⟨position,index⟩ chain
    · intro secret
      exact phase_walk role
        (Oracle.slStep (query role) seed ⟨position,index⟩ chain)
        (fun step value => phase_sl_step role seed
          ⟨position,index⟩ chain step value)
        0 secret 15
  · intro tips
    unfold Oracle.tweak
    exact phase_node_hash role _

theorem phase_fx_value (role : Phase)
    (k : StatefulSecretKey) (location : Location) (height : Nat) :
    PhaseOnly role
      (Oracle.fxValue (query role) k location height) := by
  induction height generalizing location with
  | zero => exact phase_sf_leaf role k location
  | succ height ih =>
      simp only [Oracle.fxValue]
      split
      · exact phase_sf_leaf role k location
      · apply phase_bind role
          (Oracle.fxValue (query role) k (Fxmss.child location 0) height)
        · exact ih (Fxmss.child location 0)
        · intro left
          apply phase_bind role
            (Oracle.fxValue (query role) k (Fxmss.child location 1) height)
          · exact ih (Fxmss.child location 1)
          · intro right
            exact phase_sf_parent role k.publicKey.seed
              location.position left right

theorem phase_generate_key (role : Phase)
    (sk prf seed : Node) (layout : Layout) :
    PhaseOnly role
      (Oracle.generateKey (query role) sk prf seed layout) := by
  unfold Oracle.generateKey
  apply phase_bind role
    (Oracle.tree
      (Oracle.slLeaf (query role) seed sk ⟨4,0⟩)
      (Oracle.slParent (query role) seed ⟨4,0⟩)
      Params.xmssHeight 0)
  · apply phase_tree role
    · intro index
      exact phase_sl_leaf role seed sk ⟨4,0⟩ index
    · intro height index left right
      exact phase_sl_parent role seed ⟨4,0⟩
        height index left right
  · intro slRoot
    apply phase_bind role
      (Oracle.fxValue (query role)
        ⟨sk,prf,layout,⟨seed,slRoot,seed⟩⟩
        Fxmss.root layout.depth)
    · exact phase_fx_value role
        ⟨sk,prf,layout,⟨seed,slRoot,seed⟩⟩
        Fxmss.root layout.depth
    · intro sfRoot
      exact phase_pure role _

theorem sampled_generate_key_phase
    (role : Phase) (sk prf seed : Node) (layout : Layout)
    (start : Table) {key : StatefulSecretKey}
    {trace : Trace} {last : Table}
    (run :
      (Oracle.generateKey (query role) sk prf seed layout).sample start =
        some (key,trace,last)) :
    ∀ entry ∈ trace, entry.phase = role := by
  have audited := Shrincs.Security.ROM.sampled_audit run
  intro entry member
  exact phase_generate_key role sk prf seed layout
    (Shrincs.Security.ROM.world last).digest entry
    (by rw [audited]; exact member)

theorem sampled_generate_key_private
    (sk prf seed : Node) (layout : Layout)
    (start : Table) {key : StatefulSecretKey}
    {trace : Trace} {last : Table}
    (run :
      (Oracle.generateKey (query .keygen) sk prf seed layout).sample start =
        some (key,trace,last)) :
    ∀ entry ∈ trace, Shrincs.Security.ROM.FirstHidden.ordinary entry.phase = false := by
  intro entry member
  rw [sampled_generate_key_phase .keygen sk prf seed layout start run
    entry member]
  rfl

end Shrincs.Security.Shared
