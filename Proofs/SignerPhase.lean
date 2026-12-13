import Proofs.KeygenPhase
import Proofs.GameSigningRowCoverage

namespace Shrincs.Security.Shared
open Shrincs.Security.Replay
set_option maxHeartbeats 1000000

/-- Every HMAC call inherits the phase of its supplied SHA callback. -/
theorem phase_hmac (role : Phase) (key input : Bytes) :
    PhaseOnly role (Oracle.hmac (query role) key input) := by
  unfold Oracle.hmac
  apply phase_bind role (query role (key.map (· ^^^ 0x36) ++ input))
  · exact phase_query role _
  · intro inner
    exact phase_node_hash role _

theorem phase_message_hash (role : Phase) (r seed root : Node)
    (p : Position) (framed : Bytes) :
    PhaseOnly role (messageHash (query role) r seed root p framed) := by
  unfold messageHash
  apply phase_bind role (query role _)
  · exact phase_query role _
  · intro inner
    exact phase_query role _

theorem phase_grind_hash (role : Phase) (seed : Node)
    (p : Position) (digest : Digest) (counter : UInt16) :
    PhaseOnly role (grindHash (query role) seed p digest counter) := by
  unfold grindHash
  exact phase_node_hash role _

theorem phase_grind (role : Phase)
    (test : UInt16 → Query (Option (List Nat)))
    (each : ∀ counter, PhaseOnly role (test counter))
    (start count : Nat) :
    PhaseOnly role (Oracle.grind test start count) := by
  induction count generalizing start with
  | zero => exact phase_pure role none
  | succ n ih =>
      simp only [Oracle.grind]
      apply phase_bind role (test start.toUInt16)
      · exact each _
      · intro result
        cases result with
        | some ds => exact phase_pure role (some (start.toUInt16,ds))
        | none => exact ih (start+1)

theorem phase_chains (role : Phase)
    (secret : Nat → Query Node) (step : Nat → Nat → Node → Query Node)
    (secretPhase : ∀ c, PhaseOnly role (secret c))
    (stepPhase : ∀ c j v, PhaseOnly role (step c j v))
    (start : Nat) (digits : List Nat) :
    PhaseOnly role (Oracle.chains secret step start digits) := by
  induction digits generalizing start with
  | nil => exact phase_pure role []
  | cons digit tail ih =>
      simp only [Oracle.chains]
      apply phase_bind role (secret start)
      · exact secretPhase start
      · intro value
        apply phase_bind role (WotsC.walk (step start) 0 value digit)
        · exact phase_walk role (step start)
            (stepPhase start) 0 value digit
        · intro tip
          apply phase_bind role (Oracle.chains secret step (start+1) tail)
          · exact ih (start+1)
          · intro tips
            exact phase_pure role (tip::tips)

theorem phase_fx_opening (role : Phase) (k : StatefulSecretKey)
    (target p : Location) (height : Nat) :
    PhaseOnly role (Oracle.fxOpening (query role) k target p height) := by
  induction height generalizing p with
  | zero => exact phase_pure role _
  | succ height ih =>
      simp only [Oracle.fxOpening]
      by_cases short : k.layout.shape = .ux ∧ p.index = 1
      · simp only [short]
        exact phase_pure role _
      · simp only [short,ite_false]
        let bit := target.index.testBit (target.depth - (p.depth+1))
        apply phase_bind role
          (Oracle.fxOpening (query role) k target
            (Fxmss.child p bit.toNat) height)
        · exact ih _
        · intro tail
          cases tail with
          | none => exact phase_pure role none
          | some xs =>
              apply phase_bind role
                (Oracle.fxValue (query role) k
                  (Fxmss.child p (!bit).toNat) height)
              · exact phase_fx_value role k _ height
              · intro sibling
                exact phase_pure role (some (xs ++ [sibling]))

theorem phase_sf_sign (role : Phase) (k : StatefulSecretKey)
    (loc : Location) (framed : Bytes) :
    PhaseOnly role (Oracle.sfSign (query role) k loc framed) := by
  simp only [Oracle.sfSign]
  let p := loc.position
  let pk := k.publicKey
  apply phase_bind role
    (Oracle.hmac (query role)
      (k.skPrf.val ++ List.replicate 48 255)
      (pk.seed.val ++ p.bytes ++ framed))
  · exact phase_hmac role _ _
  · intro randomizer
    apply phase_bind role
      (messageHash (query role) randomizer pk.seed pk.sfRoot p framed)
    · exact phase_message_hash role _ _ _ _ _
    · intro digest
      apply phase_bind role
        (Oracle.grind
          (fun j => wotsDigits <$> grindHash (query role) pk.seed p digest j)
          0 65536)
      · apply phase_grind role
        intro counter
        exact phase_map role _ _
          (phase_grind_hash role pk.seed p digest counter)
      · intro candidate
        cases candidate with
        | none =>
            exact phase_pure role (Except.error Error.wotsCGrindExhausted : Except Error Bytes)
        | some row =>
            obtain ⟨counter,digits⟩ := row
            apply phase_bind role
              (Oracle.fxOpening (query role) k loc Fxmss.root
                k.layout.depth)
            · exact phase_fx_opening role k loc Fxmss.root k.layout.depth
            · intro auth
              cases auth with
              | none =>
                  exact phase_pure role (Except.error Error.invalidFxmssStructure : Except Error Bytes)
              | some nodes =>
                  apply phase_bind role
                    (Oracle.chains (Oracle.sfSecret (query role) k p)
                      (Oracle.sfStep (query role) pk.seed p) 0 digits)
                  · apply phase_chains role
                    · intro c
                      exact phase_sf_secret role k p c
                    · intro c j value
                      exact phase_sf_step role pk.seed p c j value
                  · intro vs
                    exact phase_pure role (Except.ok
                      (StatefulSignature.mk p randomizer counter vs nodes).bytes : Except Error Bytes)

theorem phase_path (role : Phase)
    (leaf : Nat → Query Node)
    (parent : Nat → Nat → Node → Node → Query Node)
    (leaves : ∀ i, PhaseOnly role (leaf i))
    (parents : ∀ h i l r, PhaseOnly role (parent h i l r))
    (level index count : Nat) :
    PhaseOnly role (Oracle.path leaf parent level index count) := by
  induction count generalizing level index with
  | zero => exact phase_pure role []
  | succ count ih =>
      simp only [Oracle.path]
      apply phase_bind role
        (Oracle.tree leaf parent level
          (if index % 2 = 0 then index+1 else index-1))
      · exact phase_tree role leaf parent leaves parents _ _
      · intro sibling
        apply phase_bind role
          (Oracle.path leaf parent (level+1) (index/2) count)
        · exact ih _ _
        · intro tail
          exact phase_pure role (sibling::tail)

theorem phase_climb (role : Phase)
    (parent : Nat → Nat → Node → Node → Query Node)
    (parents : ∀ h i l r, PhaseOnly role (parent h i l r))
    (height index : Nat) (value : Node) (path : List Node) :
    PhaseOnly role (Oracle.climb parent height index value path) := by
  induction path generalizing height index value with
  | nil => exact phase_pure role value
  | cons sibling rest ih =>
      simp only [Oracle.climb]
      split
      · apply phase_bind role
          (parent (height+1) (index/2) value sibling)
        · exact parents _ _ _ _
        · intro next
          exact ih _ _ _
      · apply phase_bind role
          (parent (height+1) (index/2) sibling value)
        · exact parents _ _ _ _
        · intro next
          exact ih _ _ _

theorem phase_endpoints (role : Phase)
    (step : Nat → Nat → Node → Query Node)
    (each : ∀ c j v, PhaseOnly role (step c j v))
    (chain : Nat) (digits : List Nat) (values : List Node) :
    PhaseOnly role (WotsC.endpoints step chain digits values) := by
  induction digits generalizing chain values with
  | nil => exact phase_pure role []
  | cons digit rest ih =>
      cases values with
      | nil => exact phase_pure role []
      | cons value tail =>
          simp only [WotsC.endpoints]
          apply phase_bind role
            (WotsC.walk (step chain) digit value (WotsC.remaining digit))
          · exact phase_walk role (step chain) (each chain) _ _ _
          · intro tip
            apply phase_bind role
              (WotsC.endpoints step (chain+1) rest tail)
            · exact ih _ _
            · intro tips
              exact phase_pure role (tip::tips)

theorem phase_tweak (role : Phase) (seed : Node) (p : Position)
    (tag : StatelessRole) (payload : Bytes) :
    PhaseOnly role (Oracle.tweak (query role) seed p tag payload) := by
  unfold Oracle.tweak
  exact phase_node_hash role _

theorem phase_xmss (role : Phase) (seed : Node)
    (site : Stateless.Site) (msg : Node) (sig : List Node) :
    PhaseOnly role (Oracle.xmss (query role) seed site msg sig) := by
  unfold Oracle.xmss
  apply phase_bind role
    (WotsC.endpoints (Oracle.slStep (query role) seed site)
      0 (Stateless.twDigits msg) (sig.take 35))
  · exact phase_endpoints role _
      (fun c j v => phase_sl_step role seed site c j v) _ _ _
  · intro tips
    apply phase_bind role
      (Oracle.tweak (query role) seed site.position
        (.wotsPk site.keypair.toUInt32) (tips.flatMap Subtype.val))
    · exact phase_tweak role _ _ _ _
    · intro leaf
      exact phase_climb role
        (Oracle.slParent (query role) seed site.position)
        (fun h i l r => phase_sl_parent role seed site.position h i l r)
        0 site.keypair leaf (sig.drop 35)

theorem phase_fors_hash (role : Phase) (seed : Node)
    (site : Stateless.Site) (height index : Nat) (payload : Bytes) :
    PhaseOnly role (Oracle.forsHash (query role) seed site height index payload) := by
  unfold Oracle.forsHash
  exact phase_tweak role _ _ _ _

theorem phase_fors_parent (role : Phase) (seed : Node)
    (site : Stateless.Site) (height index : Nat) (left right : Node) :
    PhaseOnly role (Oracle.forsParent (query role) seed site height index left right) := by
  unfold Oracle.forsParent
  exact phase_fors_hash role _ _ _ _ _

theorem phase_fors_open (role : Phase) (seed sk : Node)
    (site : Stateless.Site) (index : Nat) :
    PhaseOnly role (Oracle.forsOpen (query role) seed sk site index) := by
  unfold Oracle.forsOpen
  apply phase_bind role
    (Oracle.tweak (query role) seed site.position
      (.forsPrf site.keypair.toUInt32 index.toUInt32) sk.val)
  · exact phase_tweak role _ _ _ _
  · intro secret
    apply phase_bind role
      (Oracle.path
        (fun j => Oracle.tweak (query role) seed site.position
          (.forsPrf site.keypair.toUInt32 j.toUInt32) sk.val >>= fun v =>
          Oracle.forsHash (query role) seed site 0 j v.val)
        (Oracle.forsParent (query role) seed site)
        0 index Params.forsHeight)
    · apply phase_path role
      · intro j
        apply phase_bind role
          (Oracle.tweak (query role) seed site.position
            (.forsPrf site.keypair.toUInt32 j.toUInt32) sk.val)
        · exact phase_tweak role _ _ _ _
        · intro v
          exact phase_fors_hash role _ _ _ _ _
      · intro h i l r
        exact phase_fors_parent role _ _ _ _ _ _
    · intro auth
      exact phase_pure role (secret::auth)

theorem phase_forest (role : Phase) (seed : Node)
    (site : Stateless.Site) (indices : List Nat) (values : List Node) :
    PhaseOnly role (Oracle.forest (query role) seed site indices values) := by
  induction indices generalizing values with
  | nil => exact phase_pure role []
  | cons index rest ih =>
      cases values with
      | nil => exact phase_pure role []
      | cons value tail =>
          simp only [Oracle.forest]
          apply phase_bind role
            (Oracle.forsHash (query role) seed site 0 index value.val)
          · exact phase_fors_hash role _ _ _ _ _
          · intro leaf
            apply phase_bind role
              (Oracle.climb (Oracle.forsParent (query role) seed site)
                0 index leaf (tail.take Params.forsHeight))
            · exact phase_climb role _
                (fun h i l r => phase_fors_parent role seed site h i l r)
                _ _ _ _
            · intro root
              apply phase_bind role
                (Oracle.forest (query role) seed site rest
                  (tail.drop Params.forsHeight))
              · exact ih _
              · intro roots
                exact phase_pure role (root::roots)

theorem phase_recover_forest (role : Phase) (seed : Node)
    (sel : Stateless.Selection) (sig : List Node) :
    PhaseOnly role (Oracle.recoverForest (query role) seed sel sig) := by
  unfold Oracle.recoverForest
  apply phase_bind role
    (Oracle.forest (query role) seed sel.bottom sel.indices sig)
  · exact phase_forest role _ _ _ _
  · intro roots
    exact phase_tweak role _ _ _ _

theorem phase_selection (role : Phase) (pk : StatefulPublicKey)
    (randomizer : Node) (framed : Bytes) :
    PhaseOnly role (Oracle.selection (query role) pk randomizer framed) := by
  unfold Oracle.selection
  apply phase_bind role (query role _)
  · exact phase_query role _
  · intro inner
    exact phase_map role _ _ (phase_query role _)

theorem phase_sign_layers (role : Phase) (seed sk msg : Node)
    (sites : List Stateless.Site) :
    PhaseOnly role (Oracle.signLayers (query role) seed sk msg sites) := by
  induction sites generalizing msg with
  | nil => exact phase_pure role []
  | cons site rest ih =>
      simp only [Oracle.signLayers]
      apply phase_bind role
        (Oracle.chains
          (Oracle.slSecret (query role) seed sk site)
          (Oracle.slStep (query role) seed site)
          0 (Stateless.twDigits msg))
      · apply phase_chains role
        · intro c
          exact phase_sl_secret role seed sk site c
        · intro c j v
          exact phase_sl_step role seed site c j v
      · intro values
        apply phase_bind role
          (Oracle.path
            (Oracle.slLeaf (query role) seed sk site.position)
            (Oracle.slParent (query role) seed site.position)
            0 site.keypair Params.xmssHeight)
        · apply phase_path role
          · intro i
            exact phase_sl_leaf role seed sk site.position i
          · intro h i l r
            exact phase_sl_parent role seed site.position h i l r
        · intro auth
          apply phase_bind role
            (Oracle.xmss (query role) seed site msg (values ++ auth))
          · exact phase_xmss role _ _ _ _
          · intro root
            apply phase_bind role
              (Oracle.signLayers (query role) seed sk root rest)
            · exact ih root
            · intro tail
              exact phase_pure role ((values ++ auth) ++ tail)

theorem phase_sl_sign (role : Phase) (k : StatefulSecretKey)
    (framed : Bytes) (rand : Option Node) :
    PhaseOnly role (Oracle.slSign (query role) k framed rand) := by
  simp only [Oracle.slSign]
  apply phase_bind role
    (Oracle.hmac (query role)
      (k.skPrf.val ++ List.replicate 48 0)
      ((rand.getD k.publicKey.seed).val ++ framed))
  · exact phase_hmac role _ _
  · intro randomizer
    apply phase_bind role
      (Oracle.selection (query role) k.publicKey randomizer framed)
    · exact phase_selection role _ _ _
    · intro sel
      apply phase_bind role
        (sel.indices.mapM
          (Oracle.forsOpen (query role) k.publicKey.seed
            k.skSeed sel.bottom))
      · apply phase_mapM role
        intro index _
        exact phase_fors_open role _ _ _ _
      · intro fs
        apply phase_bind role
          (Oracle.recoverForest (query role) k.publicKey.seed
            sel fs.flatten)
        · exact phase_recover_forest role _ _ _
        · intro root
          apply phase_bind role
            (Oracle.signLayers (query role) k.publicKey.seed
              k.skSeed root sel.sites)
          · exact phase_sign_layers role _ _ _ _
          · intro ht
            exact phase_pure role _

theorem phase_sign (role : Phase) (msg ctx : Bytes)
    (k : StatefulSecretKey) (counter : Option UInt64)
    (rand : Option Node) :
    PhaseOnly role (Oracle.sign (query role) msg ctx k counter rand) := by
  unfold Oracle.sign
  split
  · exact phase_pure role _
  · split
    · split
      · exact phase_pure role _
      · exact phase_sf_sign role _ _ _
    · split
      · exact phase_pure role _
      · apply phase_map role
        exact phase_sl_sign role _ _ _

/-- Successful, failed, stateful, and stateless signing attempts all label
    their oracle calls as signing calls. -/
theorem sampled_sign_phase (msg ctx : Bytes) (k : StatefulSecretKey)
    (counter : Option UInt64) (rand : Option Node)
    (start : Table)
    {result : Except Error Bytes} {trace : Trace}
    {last : Table}
    (run : (Oracle.sign (query .signing) msg ctx k counter rand).sample
      start = some (result,trace,last)) :
    ∀ entry ∈ trace, entry.phase = .signing := by
  have audited := Shrincs.Security.ROM.sampled_audit run
  intro entry member
  exact phase_sign .signing msg ctx k counter rand
    (Shrincs.Security.ROM.world last).digest entry
    (by rw [audited]; exact member)

end Shrincs.Security.Shared
