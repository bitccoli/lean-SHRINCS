import Scheme.BalancedMerkle
import Scheme.StatefulSign

namespace Shrincs.Stateless

variable [HashSemantics]

def th (seed : Node) (p : Position) (role : StatelessRole) (payload : Bytes) : Node :=
  truncate16 (evalHash (paddedSeed seed ++ statelessAddressBytes p role ++ payload))

/-- Extract a fixed number of big-endian base-2^b digits from a right-aligned integer. -/
def digits (x bits count : Nat) : List Nat :=
  (List.range count).reverse.map fun i => (x >>> (bits*i)) % 2^bits

def twDigits (message : Node) : List Nat :=
  let msg := digits (fromBytes message.val) 4 32
  msg ++ digits (480 - msg.sum) 4 3

structure Site where
  position : Position
  keypair : Nat

def chainStep (seed : Node) (site : Site) (c s : Nat) (v : Node) : Id Node :=
  th seed site.position (.chain site.keypair.toUInt32 c.toUInt32 s.toUInt32) v.val

def chainSecret (seed sk : Node) (site : Site) (c : Nat) :=
  th seed site.position (.wotsPrf site.keypair.toUInt32 c.toUInt32) sk.val

def twValues (seed sk : Node) (site : Site) (c : Nat) : List Nat → List Node
  | [] => []
  | d :: ds => WotsC.walk (chainStep seed site c) 0 (chainSecret seed sk site c) d ::
    twValues seed sk site (c+1) ds

def compressTips (seed : Node) (site : Site) (tips : List Node) :=
  th seed site.position (.wotsPk site.keypair.toUInt32) (tips.flatMap Subtype.val)

def twPublic (seed sk : Node) (site : Site) :=
  compressTips seed site ((List.range 35).map fun c =>
    Id.run (WotsC.walk (chainStep seed site c) 0 (chainSecret seed sk site c) 15))

def twRecover (seed : Node) (site : Site) (msg : Node) (vs : List Node) :=
  compressTips seed site (WotsC.endpoints (chainStep seed site) 0 (twDigits msg) vs)

def xmssLeaf (seed sk : Node) (p : Position) (i : Nat) := twPublic seed sk ⟨p, i⟩
def xmssBranch (seed : Node) (p : Position) : Merkle.Branch := fun h i l r =>
  th seed p (.xmss h.toUInt32 i.toUInt32) (l.val ++ r.val)

def xmssRoot (seed sk : Node) (p : Position) :=
  Merkle.value (xmssLeaf seed sk p) (xmssBranch seed p) Params.xmssHeight 0

def xmssSign (seed sk : Node) (site : Site) (msg : Node) : List Node :=
  twValues seed sk site 0 (twDigits msg) ++
    Merkle.path (xmssLeaf seed sk site.position) (xmssBranch seed site.position)
      0 site.keypair Params.xmssHeight

def xmssRecover (seed : Node) (site : Site) (msg : Node) (sig : List Node) :=
  Merkle.climb (xmssBranch seed site.position) 0 site.keypair
    (twRecover seed site msg (sig.take 35)) (sig.drop 35)

def forsSecret (seed sk : Node) (site : Site) (i : Nat) :=
  th seed site.position (.forsPrf site.keypair.toUInt32 i.toUInt32) sk.val

def forsLeafHash (seed : Node) (site : Site) (i : Nat) (secret : Node) :=
  th seed site.position (.forsTree site.keypair.toUInt32 0 i.toUInt32) secret.val

def forsBranch (seed : Node) (site : Site) : Merkle.Branch := fun h i l r =>
  th seed site.position (.forsTree site.keypair.toUInt32 h.toUInt32 i.toUInt32) (l.val ++ r.val)

def forsOpen (seed sk : Node) (site : Site) (i : Nat) :=
  forsSecret seed sk site i :: Merkle.path
    (fun j => forsLeafHash seed site j (forsSecret seed sk site j))
    (forsBranch seed site) 0 i Params.forsHeight

def forsRoots (seed : Node) (site : Site) : List Nat → List Node → List Node
  | i :: indices, secret :: rest =>
    Merkle.climb (forsBranch seed site) 0 i (forsLeafHash seed site i secret)
      (rest.take Params.forsHeight) :: forsRoots seed site indices (rest.drop Params.forsHeight)
  | _, _ => []

def forsRecover (seed : Node) (site : Site) (indices : List Nat) (sig : List Node) :=
  th seed site.position (.forsRoots site.keypair.toUInt32)
    ((forsRoots seed site indices sig).flatMap Subtype.val)

/-- Lower layers sign the preceding root. The final layer uses tree zero. -/
def layerSite (tree leaf layer : Nat) : Site :=
  ⟨⟨layer.toUInt8, (tree / 512^layer).toUInt64⟩,
    (if layer = 0 then leaf else tree / 512^(layer-1)) % 512⟩

def signLayers (seed sk : Node) (msg : Node) : List Site → List Node
  | [] => []
  | site :: rest =>
    let sig := xmssSign seed sk site msg
    sig ++ signLayers seed sk (xmssRecover seed site msg sig) rest

def recoverLayers (seed msg : Node) (sig : List Node) : List Site → Node
  | [] => msg
  | site :: rest =>
    recoverLayers seed (xmssRecover seed site msg (sig.take 44)) (sig.drop 44) rest

def randomizer (skPrf optRand : Node) (framed : Bytes) : Node :=
  let key := skPrf.val ++ List.replicate 48 (0 : UInt8)
  let inner := evalHash (key.map (· ^^^ 0x36) ++ optRand.val ++ framed)
  truncate16 (evalHash (key.map (· ^^^ 0x5c) ++ inner.val))

structure Selection where
  indices : List Nat
  tree : Nat
  leaf : Nat

def selectDigest (digest : Digest) : Selection :=
  let d := digest.val
  -- The first 130 of 136 bits in the FORS slice select the ten leaves.
  let localIndices := digits (fromBytes (d.take 17) >>> 6) 13 10
  ⟨localIndices.mapIdx (fun j i => j * 8192 + i),
    fromBytes ((d.drop 17).take 5) % 2^36, fromBytes ((d.drop 22).take 2) % 512⟩

def select (pk : StatefulPublicKey) (r : Node) (framed : Bytes) : Selection :=
  let prefixBytes := r.val ++ pk.seed.val
  let inner := evalHash (prefixBytes ++ pk.slRoot.val ++ framed)
  selectDigest (evalHash (prefixBytes ++ inner.val ++ [0, 0, 0, 0]))

def Selection.bottom (sel : Selection) : Site := ⟨⟨0, sel.tree.toUInt64⟩, sel.leaf⟩
def Selection.sites (sel : Selection) := (List.range Params.layers).map (layerSite sel.tree sel.leaf)

abbrev SizedNodes (n : Nat) := {xs : List Node // xs.length = n}

structure Signature where
  r : Node
  fors : SizedNodes 140
  ht : SizedNodes 220

omit [HashSemantics] in
@[simp] theorem digits_length (x b n) : (digits x b n).length = n := by simp [digits]
omit [HashSemantics] in
@[simp] theorem twDigits_length (msg) : (twDigits msg).length = 35 := by simp [twDigits]
@[simp] theorem twValues_length (seed sk site c ds) : (twValues seed sk site c ds).length = ds.length := by
  induction ds generalizing c <;> simp [twValues, *]
@[simp] theorem xmssSign_length (seed sk site msg) : (xmssSign seed sk site msg).length = 44 := by
  simp [xmssSign, Params.xmssHeight]
@[simp] theorem signLayers_length (seed sk msg sites) :
    (signLayers seed sk msg sites).length = sites.length * 44 := by
  induction sites generalizing msg <;> simp [signLayers, *] <;> omega

def sign (k : StatefulSecretKey) (framed : Bytes) (rand : Option Node) : Signature :=
  let pk := k.publicKey
  let r := randomizer k.skPrf (rand.getD pk.seed) framed
  let sel := select pk r framed
  let openings := sel.indices.flatMap (forsOpen pk.seed k.skSeed sel.bottom)
  let fpk := forsRecover pk.seed sel.bottom sel.indices openings
  let layers := signLayers pk.seed k.skSeed fpk sel.sites
  ⟨r, ⟨openings, by simp [openings, List.length_flatMap, forsOpen, Params.forsHeight,
      List.map_const', sel, select, selectDigest]⟩,
    ⟨layers, by simp [layers, Selection.sites, Params.layers]⟩⟩

def verify (pk : StatefulPublicKey) (framed : Bytes) (s : Signature) : Bool :=
  let sel := select pk s.r framed
  let fpk := forsRecover pk.seed sel.bottom sel.indices s.fors.val
  (recoverLayers pk.seed fpk s.ht.val sel.sites).val == pk.slRoot.val

end Shrincs.Stateless
