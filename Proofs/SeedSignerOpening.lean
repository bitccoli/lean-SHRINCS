import Proofs.SeedSignerCache
import Proofs.BxSignCache

namespace Shrincs.Security.ROM.FirstHidden
open Shared Oracle Work

/-- The authentication path as a pure function of its FXMSS node outputs. -/
def openingValues (shape : TreeShape) (node : Location → Nat → Node)
    (target p : Location) : Nat → Option (List Node)
  | 0 => if p = target then some [] else none
  | n+1 =>
      if shape = .ux ∧ p.index = 1 then
        if p = target then some [] else none
      else
        let bit := target.index.testBit (target.depth - (p.depth+1))
        (openingValues shape node target (Fxmss.child p bit.toNat) n).map
          (fun tail => tail ++ [node (Fxmss.child p (!bit).toNat) n])

theorem fxOpening_read_openingValues (H : Bytes → Digest)
    (r : Phase) (k : StatefulSecretKey) (target p : Location) (n : Nat) :
    (fxOpening (query r) k target p n).read H =
      openingValues k.layout.shape
        (fun loc n => (fxValue (query r) k loc n).read H) target p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      by_cases h : k.layout.shape = .ux ∧ p.index = 1
      · simp only [fxOpening,openingValues,h]
        rfl
      · simp only [fxOpening,openingValues,h,ite_false,read_bind]
        rw [ih]
        cases (openingValues k.layout.shape
          (fun loc n => (fxValue (query r) k loc n).read H) target
          (Fxmss.child p
            (target.index.testBit (target.depth - (p.depth + 1))).toNat) n) with
        | none => rfl
        | some tail => simp only [read_bind,read_pure,Option.map_some]

/-- The complete path values are invariant under seed resampling when the
    two keygen address caches agree. -/
theorem fxOpening_read_seed_pair {tr₁ tr₂ : Trace}
    (cache : addressCache tr₁ = addressCache tr₂)
    (r : Phase) (k₁ k₂ : StatefulSecretKey)
    (layout : k₁.layout = k₂.layout)
    (target p : Location) (n : Nat) :
    (fxOpening (query r) k₁ target p n).read (addressWorld tr₁) =
      (fxOpening (query r) k₂ target p n).read (addressWorld tr₂) := by
  rw [fxOpening_read_openingValues,fxOpening_read_openingValues]
  have nodes :
      (fun loc n => (fxValue (query r) k₁ loc n).read (addressWorld tr₁)) =
      (fun loc n => (fxValue (query r) k₂ loc n).read (addressWorld tr₂)) := by
    funext loc n
    exact fxValue_read_seed_pair cache r k₁ k₂ layout loc n
  rw [congrArg Layout.shape layout,nodes]

private theorem sampled_keygen_public_seed
    (sk prf seed : Node) (layout : Layout)
    {ds : List Digest} {k : StatefulSecretKey} {tr : Trace} {last : Table}
    (run : (Oracle.generateKey (query .keygen) sk prf seed layout).sample
      ⟨[],ds⟩ = some (k,tr,last)) :
    k.publicKey.seed = seed := by
  have value := congrArg Prod.fst (ROM.sampled_audit run)
  rw [audit_read] at value
  simp only [Oracle.generateKey,read_bind] at value
  exact (congrArg (fun k : StatefulSecretKey => k.publicKey.seed) value).symm

/-- A stateful authentication path is read entirely from the completed
    keygen cache on both sides of a seed-resampling pair. Its returned path
    value is identical even when its raw replay inputs differ. -/
theorem depth8_seed_opening_cached_pair
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    (depth : layout.depth = 8)
    {ds : List Digest} (length : bxKeygenDraws ≤ ds.length)
    {k₁ k₂ : StatefulSecretKey} {tr₁ tr₂ : Trace} {t₁ t₂ later₁ later₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂))
    (preserve₁ : ∀ a d, t₁.answers.lookup a = some d →
      later₁.answers.lookup a = some d)
    (preserve₂ : ∀ a d, t₂.answers.lookup a = some d →
      later₂.answers.lookup a = some d)
    (target : Location) :
    ∃ value trace₁ trace₂,
      (fxOpening (query .signing) k₁ target Fxmss.root layout.depth).sample later₁ =
        some (value,trace₁,later₁) ∧
      (fxOpening (query .signing) k₂ target Fxmss.root layout.depth).sample later₂ =
        some (value,trace₂,later₂) := by
  let H₁ := (ROM.world t₁).digest
  let H₂ := (ROM.world t₂).digest
  let p₁ := fxOpening (query .signing) k₁ target Fxmss.root layout.depth
  let p₂ := fxOpening (query .signing) k₂ target Fxmss.root layout.depth
  obtain ⟨skField₁,_,layout₁⟩ := generated_secret_fields sk₁ prf₁ seed layout run₁
  obtain ⟨skField₂,_,layout₂⟩ := generated_secret_fields sk₂ prf₂ seed layout run₂
  have seed₁ := sampled_keygen_public_seed sk₁ prf₁ seed layout run₁
  have seed₂ := sampled_keygen_public_seed sk₂ prf₂ seed layout run₂
  have subset₁ : Replay.inputs H₁ p₁ ⊆
      Replay.inputs H₁ (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout) := by
    apply List.Subset.trans
      (opening_reuses_tree H₁ .signing .keygen k₁ target Fxmss.root layout.depth)
    exact fxValue_inputs_subset_generateKey H₁ sk₁ prf₁ seed layout k₁
      skField₁ layout₁ seed₁
  have subset₂ : Replay.inputs H₂ p₂ ⊆
      Replay.inputs H₂ (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout) := by
    apply List.Subset.trans
      (opening_reuses_tree H₂ .signing .keygen k₂ target Fxmss.root layout.depth)
    exact fxValue_inputs_subset_generateKey H₂ sk₂ prf₂ seed layout k₂
      skField₂ layout₂ seed₂
  have distinct₁ := depth8_keygen_address_unique sk₁ prf₁ seed layout
    depth run₁
  have distinct₂ := depth8_keygen_address_unique sk₂ prf₂ seed layout
    depth run₂
  have addressCache := depth8_seed_addressCache_same
    sk₁ sk₂ prf₁ prf₂ seed layout depth length run₁ run₂
  have read₁ := replay_read_by_address run₁ distinct₁ subset₁
  have read₂ := replay_read_by_address run₂ distinct₂ subset₂
  have addressRead := fxOpening_read_seed_pair addressCache .signing k₁ k₂
    (layout₁.trans layout₂.symm) target Fxmss.root layout.depth
  have reads : p₁.read H₁ = p₂.read H₂ := read₁.trans
    (addressRead.trans read₂.symm)
  have replay₁ := replay_from_keygen run₁ preserve₁ subset₁
  have replay₂ := replay_from_keygen run₂ preserve₂ subset₂
  refine ⟨p₁.read H₁,(p₁.audit H₁).2,(p₂.audit H₂).2,?_,?_⟩
  · simpa only [audit_read] using replay₁
  · rw [reads]
    simpa only [audit_read] using replay₂

/-- The first UXMSS leaf's shortened WOTS+C chains replay from the keygen
    cache on both sides and return the same list under seed resampling. -/
theorem ux_seed_first_chains_cached_pair
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    (shape : layout.shape = .ux) (depth : layout.depth = 8)
    {ds : List Digest} (length : bxKeygenDraws ≤ ds.length)
    {k₁ k₂ : StatefulSecretKey} {tr₁ tr₂ : Trace} {t₁ t₂ later₁ later₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂))
    (preserve₁ : ∀ a d, t₁.answers.lookup a = some d →
      later₁.answers.lookup a = some d)
    (preserve₂ : ∀ a d, t₂.answers.lookup a = some d →
      later₂.answers.lookup a = some d)
    (digits : List Nat) (width : digits.length = 32)
    (bounds : ∀ d ∈ digits, d ≤ 15) :
    let loc := Fxmss.child Fxmss.root 1
    ∃ value trace₁ trace₂,
      (chains (sfSecret (query .signing) k₁ loc.position)
        (sfStep (query .signing) k₁.publicKey.seed loc.position) 0 digits).sample later₁ =
        some (value,trace₁,later₁) ∧
      (chains (sfSecret (query .signing) k₂ loc.position)
        (sfStep (query .signing) k₂.publicKey.seed loc.position) 0 digits).sample later₂ =
        some (value,trace₂,later₂) := by
  intro loc
  let H₁ := (ROM.world t₁).digest
  let H₂ := (ROM.world t₂).digest
  let p₁ := chains (sfSecret (query .signing) k₁ loc.position)
    (sfStep (query .signing) k₁.publicKey.seed loc.position) 0 digits
  let p₂ := chains (sfSecret (query .signing) k₂ loc.position)
    (sfStep (query .signing) k₂.publicKey.seed loc.position) 0 digits
  obtain ⟨skField₁,_,layout₁⟩ := generated_secret_fields sk₁ prf₁ seed layout run₁
  obtain ⟨skField₂,_,layout₂⟩ := generated_secret_fields sk₂ prf₂ seed layout run₂
  have seed₁ := sampled_keygen_public_seed sk₁ prf₁ seed layout run₁
  have seed₂ := sampled_keygen_public_seed sk₂ prf₂ seed layout run₂
  have shape₁ : k₁.layout.shape = .ux := by rw [layout₁,shape]
  have shape₂ : k₂.layout.shape = .ux := by rw [layout₂,shape]
  have subset₁ : Replay.inputs H₁ p₁ ⊆
      Replay.inputs H₁ (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout) := by
    apply List.Subset.trans
      (ux_first_chains_reuse_tree H₁ .signing .keygen k₁ shape₁
        digits width bounds)
    simpa only [depth] using fxValue_inputs_subset_generateKey H₁
      sk₁ prf₁ seed layout k₁ skField₁ layout₁ seed₁
  have subset₂ : Replay.inputs H₂ p₂ ⊆
      Replay.inputs H₂ (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout) := by
    apply List.Subset.trans
      (ux_first_chains_reuse_tree H₂ .signing .keygen k₂ shape₂
        digits width bounds)
    simpa only [depth] using fxValue_inputs_subset_generateKey H₂
      sk₂ prf₂ seed layout k₂ skField₂ layout₂ seed₂
  have distinct₁ := depth8_keygen_address_unique sk₁ prf₁ seed layout
    depth run₁
  have distinct₂ := depth8_keygen_address_unique sk₂ prf₂ seed layout
    depth run₂
  have addressCache := depth8_seed_addressCache_same
    sk₁ sk₂ prf₁ prf₂ seed layout depth length run₁ run₂
  have read₁ := replay_read_by_address run₁ distinct₁ subset₁
  have read₂ := replay_read_by_address run₂ distinct₂ subset₂
  have addressRead := chains_read_seed_pair addressCache .signing k₁ k₂
    (layout₁.trans layout₂.symm) loc.position 0 digits
  have reads : p₁.read H₁ = p₂.read H₂ := read₁.trans
    (addressRead.trans read₂.symm)
  have replay₁ := replay_from_keygen run₁ preserve₁ subset₁
  have replay₂ := replay_from_keygen run₂ preserve₂ subset₂
  refine ⟨p₁.read H₁,(p₁.audit H₁).2,(p₂.audit H₂).2,?_,?_⟩
  · simpa only [audit_read] using replay₁
  · rw [reads]
    simpa only [audit_read] using replay₂

/-- Every reserved BXMSS leaf's shortened WOTS+C chains replay from both
    seed-resampled keygen caches and return the same value list. -/
theorem bx_seed_selected_chains_cached_pair
    (sk₁ sk₂ prf₁ prf₂ seed : Node) (layout : Layout)
    (shape : layout.shape = .bx) (depth : layout.depth = 8)
    {ds : List Digest} (length : bxKeygenDraws ≤ ds.length)
    {k₁ k₂ : StatefulSecretKey} {tr₁ tr₂ : Trace} {t₁ t₂ later₁ later₂ : Table}
    (run₁ : (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout).sample
      ⟨[],ds⟩ = some (k₁,tr₁,t₁))
    (run₂ : (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout).sample
      ⟨[],ds⟩ = some (k₂,tr₂,t₂))
    (preserve₁ : ∀ a d, t₁.answers.lookup a = some d →
      later₁.answers.lookup a = some d)
    (preserve₂ : ∀ a d, t₂.answers.lookup a = some d →
      later₂.answers.lookup a = some d)
    (counter : Nat) (loc : Location)
    (selected : layout.select counter = some loc)
    (digits : List Nat) (width : digits.length = 32)
    (bounds : ∀ d ∈ digits, d ≤ 15) :
    ∃ value trace₁ trace₂,
      (chains (sfSecret (query .signing) k₁ loc.position)
        (sfStep (query .signing) k₁.publicKey.seed loc.position) 0 digits).sample later₁ =
        some (value,trace₁,later₁) ∧
      (chains (sfSecret (query .signing) k₂ loc.position)
        (sfStep (query .signing) k₂.publicKey.seed loc.position) 0 digits).sample later₂ =
        some (value,trace₂,later₂) := by
  let H₁ := (ROM.world t₁).digest
  let H₂ := (ROM.world t₂).digest
  let p₁ := chains (sfSecret (query .signing) k₁ loc.position)
    (sfStep (query .signing) k₁.publicKey.seed loc.position) 0 digits
  let p₂ := chains (sfSecret (query .signing) k₂ loc.position)
    (sfStep (query .signing) k₂.publicKey.seed loc.position) 0 digits
  obtain ⟨skField₁,_,layout₁⟩ := generated_secret_fields sk₁ prf₁ seed layout run₁
  obtain ⟨skField₂,_,layout₂⟩ := generated_secret_fields sk₂ prf₂ seed layout run₂
  have seed₁ := sampled_keygen_public_seed sk₁ prf₁ seed layout run₁
  have seed₂ := sampled_keygen_public_seed sk₂ prf₂ seed layout run₂
  have shape₁ : k₁.layout.shape = .bx := by rw [layout₁,shape]
  have shape₂ : k₂.layout.shape = .bx := by rw [layout₂,shape]
  have selected₁ : k₁.layout.select counter = some loc := by rw [layout₁]; exact selected
  have selected₂ : k₂.layout.select counter = some loc := by rw [layout₂]; exact selected
  have subset₁ : Replay.inputs H₁ p₁ ⊆
      Replay.inputs H₁ (Oracle.generateKey (query .keygen) sk₁ prf₁ seed layout) := by
    apply List.Subset.trans
      (bx_selected_chains_reuse_tree H₁ .signing .keygen k₁ shape₁
        counter loc selected₁ digits width bounds)
    simpa only [layout₁] using fxValue_inputs_subset_generateKey H₁
      sk₁ prf₁ seed layout k₁ skField₁ layout₁ seed₁
  have subset₂ : Replay.inputs H₂ p₂ ⊆
      Replay.inputs H₂ (Oracle.generateKey (query .keygen) sk₂ prf₂ seed layout) := by
    apply List.Subset.trans
      (bx_selected_chains_reuse_tree H₂ .signing .keygen k₂ shape₂
        counter loc selected₂ digits width bounds)
    simpa only [layout₂] using fxValue_inputs_subset_generateKey H₂
      sk₂ prf₂ seed layout k₂ skField₂ layout₂ seed₂
  have distinct₁ := depth8_keygen_address_unique sk₁ prf₁ seed layout
    depth run₁
  have distinct₂ := depth8_keygen_address_unique sk₂ prf₂ seed layout
    depth run₂
  have addressCache := depth8_seed_addressCache_same
    sk₁ sk₂ prf₁ prf₂ seed layout depth length run₁ run₂
  have read₁ := replay_read_by_address run₁ distinct₁ subset₁
  have read₂ := replay_read_by_address run₂ distinct₂ subset₂
  have addressRead := chains_read_seed_pair addressCache .signing k₁ k₂
    (layout₁.trans layout₂.symm) loc.position 0 digits
  have reads : p₁.read H₁ = p₂.read H₂ := read₁.trans
    (addressRead.trans read₂.symm)
  have replay₁ := replay_from_keygen run₁ preserve₁ subset₁
  have replay₂ := replay_from_keygen run₂ preserve₂ subset₂
  refine ⟨p₁.read H₁,(p₁.audit H₁).2,(p₂.audit H₂).2,?_,?_⟩
  · simpa only [audit_read] using replay₁
  · rw [reads]
    simpa only [audit_read] using replay₂

end Shrincs.Security.ROM.FirstHidden
