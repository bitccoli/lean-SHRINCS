import Scheme.Hybrid

/-! Black-box interpretation of the pinned byte algorithms. The caller supplies the
same byte-string hash interface to all nested operations, including HMAC and PRFs. -/
namespace Shrincs.Oracle
open Stateless
variable {m : Type → Type} [Monad m]

def tree (leaf : Nat → m Node) (parent : Nat → Nat → Node → Node → m Node) : Nat → Nat → m Node
  | 0, i => leaf i
  | h+1, i => do parent (h+1) i (← tree leaf parent h (2*i)) (← tree leaf parent h (2*i+1))

def path (leaf : Nat → m Node) (parent : Nat → Nat → Node → Node → m Node) (level i : Nat) :
    Nat → m (List Node)
  | 0 => pure []
  | n+1 => do
    let v ← tree leaf parent level (if i%2 = 0 then i+1 else i-1)
    return v :: (← path leaf parent (level+1) (i/2) n)

def climb (parent : Nat → Nat → Node → Node → m Node) (h i : Nat) (v : Node) : List Node → m Node
  | [] => pure v
  | x :: xs => do
    let next ← if i%2 = 0 then parent (h+1) (i/2) v x else parent (h+1) (i/2) x v
    climb parent (h+1) (i/2) next xs

def hmac (hash : Hash m) (key input : Bytes) : m Node := do
  let inner ← hash (key.map (· ^^^ 0x36) ++ input)
  truncate16 <$> hash (key.map (· ^^^ 0x5c) ++ inner.val)

def sfSecret (hash : Hash m) (k : StatefulSecretKey) (p : Position) (c : Nat) :=
  truncate16 <$> hash (paddedSeed k.publicKey.seed ++
    addressBytes p (.prf k.layout.shape.tag k.layout.depth.toUInt8 c.toUInt32) ++ k.skSeed.val)

def chains (secret : Nat → m Node) (step : Nat → Nat → Node → m Node) (c : Nat) : List Nat → m (List Node)
  | [] => pure []
  | d :: ds => do
    let v ← WotsC.walk (step c) 0 (← secret c) d
    return v :: (← chains secret step (c+1) ds)

def sfStep (hash : Hash m) (seed : Node) (p : Position) (c j : Nat) :=
  chainHash hash seed p c.toUInt32 j.toUInt32

def sfLeaf (hash : Hash m) (k : StatefulSecretKey) (loc : Location) : m Node := do
  let p := loc.position
  let tips ← (List.range 32).mapM fun c =>
    return ← WotsC.walk (sfStep hash k.publicKey.seed p c) 0 (← sfSecret hash k p c) 15
  truncate16 <$> hash (paddedSeed k.publicKey.seed ++ addressBytes p .wotsPk ++ tips.flatMap Subtype.val)

def fxValue (hash : Hash m) (k : StatefulSecretKey) (p : Location) : Nat → m Node
  | 0 => sfLeaf hash k p
  | n+1 => do
    if k.layout.shape = .ux ∧ p.index = 1 then return ← sfLeaf hash k p
    parentHash hash k.publicKey.seed p.position (← fxValue hash k (Fxmss.child p 0) n)
      (← fxValue hash k (Fxmss.child p 1) n)

def fxOpening (hash : Hash m) (k : StatefulSecretKey) (target p : Location) : Nat → m (Option (List Node))
  | 0 => pure (if p = target then some [] else none)
  | n+1 => do
    if k.layout.shape = .ux ∧ p.index = 1 then return (if p = target then some [] else none)
    let bit := target.index.testBit (target.depth - (p.depth+1))
    let some tail ← fxOpening hash k target (Fxmss.child p bit.toNat) n | return none
    return some (tail ++ [← fxValue hash k (Fxmss.child p (!bit).toNat) n])

def grind (test : UInt16 → m (Option (List Nat))) (start : Nat) : Nat → m (Option (UInt16 × List Nat))
  | 0 => pure none
  | n+1 => do
    match ← test start.toUInt16 with
    | some ds => return some (start.toUInt16,ds)
    | none => grind test (start+1) n

def sfSign (hash : Hash m) (k : StatefulSecretKey) (loc : Location) (f : Bytes) : m (Except Error Bytes) := do
  let p := loc.position
  let pk := k.publicKey
  let r ← hmac hash (k.skPrf.val ++ List.replicate 48 255) (pk.seed.val ++ p.bytes ++ f)
  let msg ← messageHash hash r pk.seed pk.sfRoot p f
  let some (c,ds) ← grind (fun j => wotsDigits <$> grindHash hash pk.seed p msg j) 0 65536
    | return .error .wotsCGrindExhausted
  let some auth ← fxOpening hash k loc Fxmss.root k.layout.depth | return .error .invalidFxmssStructure
  let vs ← chains (sfSecret hash k p) (sfStep hash pk.seed p) 0 ds
  return .ok (StatefulSignature.mk p r c vs auth).bytes

def tweak (hash : Hash m) (seed : Node) (p : Position) (role : StatelessRole) (payload : Bytes) :=
  truncate16 <$> hash (paddedSeed seed ++ statelessAddressBytes p role ++ payload)

def slStep (hash : Hash m) (seed : Node) (s : Site) (c j : Nat) (v : Node) :=
  tweak hash seed s.position (.chain s.keypair.toUInt32 c.toUInt32 j.toUInt32) v.val

def slSecret (hash : Hash m) (seed sk : Node) (s : Site) (c : Nat) :=
  tweak hash seed s.position (.wotsPrf s.keypair.toUInt32 c.toUInt32) sk.val

def slLeaf (hash : Hash m) (seed sk : Node) (p : Position) (i : Nat) : m Node := do
  let s : Site := ⟨p,i⟩
  let tips ← (List.range 35).mapM fun c =>
    return ← WotsC.walk (slStep hash seed s c) 0 (← slSecret hash seed sk s c) 15
  tweak hash seed p (.wotsPk i.toUInt32) (tips.flatMap Subtype.val)

def slParent (hash : Hash m) (seed : Node) (p : Position) (h j : Nat) (l r : Node) :=
  tweak hash seed p (.xmss h.toUInt32 j.toUInt32) (l.val ++ r.val)

def xmss (hash : Hash m) (seed : Node) (s : Site) (msg : Node) (sig : List Node) : m Node := do
  let tips ← WotsC.endpoints (slStep hash seed s) 0 (twDigits msg) (sig.take 35)
  let leaf ← tweak hash seed s.position (.wotsPk s.keypair.toUInt32) (tips.flatMap Subtype.val)
  climb (slParent hash seed s.position) 0 s.keypair leaf (sig.drop 35)

def forsHash (hash : Hash m) (seed : Node) (s : Site) (h i : Nat) :=
  tweak hash seed s.position (.forsTree s.keypair.toUInt32 h.toUInt32 i.toUInt32)

def forsParent (hash : Hash m) (seed : Node) (s : Site) (h i : Nat) (l r : Node) :=
  forsHash hash seed s h i (l.val ++ r.val)

def forsOpen (hash : Hash m) (seed sk : Node) (s : Site) (i : Nat) : m (List Node) := do
  let secret := fun j : Nat => tweak hash seed s.position (.forsPrf s.keypair.toUInt32 j.toUInt32) sk.val
  let v ← secret i
  let auth ← path (fun j => do forsHash hash seed s 0 j (← secret j).val)
    (forsParent hash seed s) 0 i Params.forsHeight
  return v :: auth

def forest (hash : Hash m) (seed : Node) (s : Site) : List Nat → List Node → m (List Node)
  | i::is, v::vs => do
    let leaf ← forsHash hash seed s 0 i v.val
    let root ← climb (forsParent hash seed s) 0 i leaf (vs.take Params.forsHeight)
    return root :: (← forest hash seed s is (vs.drop Params.forsHeight))
  | _, _ => pure []

def recoverForest (hash : Hash m) (seed : Node) (sel : Selection) (sig : List Node) : m Node := do
  let roots ← forest hash seed sel.bottom sel.indices sig
  tweak hash seed sel.bottom.position (.forsRoots sel.bottom.keypair.toUInt32) (roots.flatMap Subtype.val)

def selection (hash : Hash m) (pk : StatefulPublicKey) (r : Node) (framed : Bytes) : m Selection := do
  let pre := r.val ++ pk.seed.val
  let inner ← hash (pre ++ pk.slRoot.val ++ framed)
  selectDigest <$> hash (pre ++ inner.val ++ [0,0,0,0])

def layers (hash : Hash m) (seed msg : Node) (sig : List Node) : List Site → m Node
  | [] => pure msg
  | s::ss => do layers hash seed (← xmss hash seed s msg (sig.take 44)) (sig.drop 44) ss

def signLayers (hash : Hash m) (seed sk msg : Node) : List Site → m (List Node)
  | [] => pure []
  | s::ss => do
    let vs ← chains (slSecret hash seed sk s) (slStep hash seed s) 0 (twDigits msg)
    let auth ← path (slLeaf hash seed sk s.position) (slParent hash seed s.position) 0 s.keypair Params.xmssHeight
    let sig := vs ++ auth
    let root ← xmss hash seed s msg sig
    return sig ++ (← signLayers hash seed sk root ss)

def slSign (hash : Hash m) (k : StatefulSecretKey) (f : Bytes) (rand : Option Node) : m Bytes := do
  let pk := k.publicKey
  let r ← hmac hash (k.skPrf.val ++ List.replicate 48 0) ((rand.getD pk.seed).val ++ f)
  let sel ← selection hash pk r f
  let fs ← sel.indices.mapM (forsOpen hash pk.seed k.skSeed sel.bottom)
  let root ← recoverForest hash pk.seed sel fs.flatten
  let ht ← signLayers hash pk.seed k.skSeed root sel.sites
  return 255 :: (r.val ++ ((fs.flatten.flatMap Subtype.val) ++ ht.flatMap Subtype.val))

def generateKey (hash : Hash m) (sk prf seed : Node) (layout : Layout) : m StatefulSecretKey := do
  let sl ← tree (slLeaf hash seed sk ⟨4,0⟩) (slParent hash seed ⟨4,0⟩) Params.xmssHeight 0
  let base : StatefulSecretKey := ⟨sk,prf,layout,⟨seed,sl,seed⟩⟩
  let sf ← fxValue hash base Fxmss.root layout.depth
  return {base with publicKey := ⟨seed,sl,sf⟩}

def sign (hash : Hash m) (msg ctx : Bytes) (k : StatefulSecretKey) (counter : Option UInt64)
    (rand : Option Node) : m (Except Error Bytes) := do
  if ctx.length > 255 then return .error .contextTooLong
  match counter.bind (fun q => k.layout.select q.toNat) with
  | some loc =>
    match boundMessage ctx k.publicKey.slRoot msg with
    | .error e => return .error e
    | .ok f => sfSign hash k loc f
  | none =>
    match boundMessage ctx k.publicKey.sfRoot msg with
    | .error e => return .error e
    | .ok f => return .ok (← slSign hash k f rand)

def verify (hash : Hash m) (msg sig ctx pk : Bytes) : m Bool := do
  match sig with
  | 255 :: body =>
    let some key := StatefulPublicKey.parse pk | return false
    let .ok f := boundMessage ctx key.sfRoot msg | return false
    let some s := parseStatelessBody body | return false
    let sel ← selection hash key s.r f
    let root ← recoverForest hash key.seed sel s.fors.val
    return (← layers hash key.seed root s.ht.val sel.sites).val == key.slRoot.val
  | _ => verifyStatefulWith hash msg sig ctx pk

end Shrincs.Oracle
