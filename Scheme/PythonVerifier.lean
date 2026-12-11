import Scheme.Hybrid

namespace Shrincs.PythonVerifier

/-- Byte slicing used by the pinned shrincs_verify, with nonnegative endpoints. -/
def slice (bytes : Bytes) (start stop : Nat) :=
  (bytes.drop start).take (stop-start)

/-- Translation of the stateful branch of shrincs_verify at 7bfbd44.
    Node parsing and the two cryptographic verification kernels are shared
    with the executable specification. -/
def stateful (indicator : UInt8) (body : Bytes) : Option StatefulSignature := do
  guard (indicator != 255)
  guard (548 ≤ body.length + 1 && body.length + 1 ≤ 4619)
  let depth := 255 - indicator.toNat
  let width := (min depth 64 + 7) / 8
  let index := fromBytes (slice body 16 (16+width))
  guard (!(depth < 64 && index ≥ 2^depth))
  let fxmss := body.drop (16+width)
  guard (fxmss.length == 2 + 512 + depth*16)
  let r ← (sized 16 (body.take 16)).toOption
  let c := fromBytes (fxmss.take 2)
  let chains ← readNodes (slice fxmss 2 514) 32
  let path ← readNodes (fxmss.drop 514) depth
  return ⟨⟨indicator,index.toUInt64⟩,r,c.toUInt16,chains,path⟩

/-- The Python FXMSS loop derives each ancestor from the original index and
    the loop level. Use an unbounded natural shift, including levels above 64. -/
def climb [HashSemantics] (seed : Node) (leaf : Position) :
    Nat → Node → List Node → Node
  | _, node, [] => node
  | level, node, sibling::rest =>
    let i := leaf.index.toNat >>> level
    let parent : Position := ⟨(leaf.height.toNat + level + 1).toUInt8,(i >>> 1).toUInt64⟩
    let next := if i%2 = 0 then parentHash evalHash seed parent node sibling
                else parentHash evalHash seed parent sibling node
    climb seed leaf (level+1) next rest

def statefulMessage [HashSemantics] (r seed root : Node) (p : Position) (msg : Bytes) : Digest :=
  let pos := beBytes 1 p.height.toNat ++ beBytes 8 p.index.toNat
  evalHash (r.val ++ seed.val ++ (evalHash
    (r.val ++ seed.val ++ root.val ++ pos ++ msg)).val ++ pos)

def statefulGrind [HashSemantics] (seed : Node) (leaf : Position) (m : Digest) (c : UInt16) : Node :=
  truncate16 (evalHash (seed.val ++ List.replicate 48 0 ++ (addressBytes leaf .grind).take 10 ++
    m.val ++ List.replicate 8 0 ++ beBytes 2 c.toNat))

def chainToEnd [HashSemantics] (seed : Node) (p : Position) (i start : Nat) (v : Node) : Node :=
  (List.range' start (15-start)).foldl (fun node step =>
    truncate16 (evalHash (seed.val ++ List.replicate 48 0 ++
      addressBytes p (.chain i.toUInt32 step.toUInt32) ++ node.val))) v

def tips [HashSemantics] (seed : Node) (p : Position) (start : Nat)
    (digits : List Nat) (values : List Node) :=
  ((digits.zip values).zipIdx start).map fun ((digit,value),i) => chainToEnd seed p i digit value

/-- WOTS+C recovery as a fixed-width digest map followed by the Python
    range loop for each signature chain. The wire parser supplied the 32 values. -/
def recoverWots [HashSemantics] (seed : Node) (p : Position) (m : Digest)
    (counter : UInt16) (values : List Node) : Option Node :=
  let word := statefulGrind seed p m counter
  let indices := word.val.flatMap fun byte => [byte.toNat / 16, byte.toNat % 16]
  if indices.sum ≠ 240 then none
  else some (truncate16 (evalHash (seed.val ++ List.replicate 48 0 ++
    addressBytes p .wotsPk ++ (tips seed p 0 indices values).flatMap Subtype.val)))

/-- Read the same consecutive big-endian windows as base_2b. The SHRINCS
    verifier uses slices with enough bits for every requested window. -/
def baseWindows (bytes : Bytes) (bits count : Nat) : List Nat :=
  (List.range count).map fun i => (fromBytes bytes >>> (8*bytes.length-(i+1)*bits)) % 2^bits

/-- The pinned H_msg_sl and slh_dsa_digest_message slices, including the
    six unused bits after the ten FORS indices. -/
def statelessSelection [HashSemantics] (pk : StatefulPublicKey) (r : Node) (msg : Bytes) :
    Stateless.Selection :=
  let inner := evalHash (r.val ++ pk.seed.val ++ pk.slRoot.val ++ msg)
  let d := (evalHash (r.val ++ pk.seed.val ++ inner.val ++ List.replicate 4 0)).val
  let localIndices := baseWindows (slice d 0 17) 13 10
  ⟨localIndices.mapIdx (fun j i => j*8192+i),
    fromBytes (slice d 17 22) % 2^36,
    fromBytes (slice d 22 24) % 512⟩

def slHash [HashSemantics] (seed : Node) (p : Position) (r : StatelessRole) (msg : Bytes) :=
  truncate16 (evalHash (seed.val ++ List.replicate 48 0 ++ statelessAddressBytes p r ++ msg))

/-- The Python FORS and XMSS loops shift the original index at each level. -/
def climbIndexed (branch : Merkle.Branch) (index : Nat) :
    Nat → Node → List Node → Node
  | _,node,[] => node
  | j,node,sibling::rest =>
    let parent := branch (j+1) (index >>> (j+1))
    let next := if (index >>> j) % 2 = 1 then parent sibling node else parent node sibling
    climbIndexed branch index (j+1) next rest

def climbFors [HashSemantics] (seed : Node) (site : Stateless.Site) (index : Nat) :=
  climbIndexed (fun h i l r =>
    slHash seed site.position (.forsTree site.keypair.toUInt32 h.toUInt32 i.toUInt32) (l.val ++ r.val)) index

def pythonForsRoots [HashSemantics] (seed : Node) (site : Stateless.Site) :
    List Nat → List Node → List Node
  | i::indices,secret::rest =>
    let leaf := slHash seed site.position (.forsTree site.keypair.toUInt32 0 i.toUInt32) secret.val
    climbFors seed site i 0 leaf (rest.take 13) :: pythonForsRoots seed site indices (rest.drop 13)
  | _,_ => []

def recoverFors [HashSemantics] (seed : Node) (site : Stateless.Site) (indices : List Nat) (sig : List Node) :=
  slHash seed site.position (.forsRoots site.keypair.toUInt32) ((pythonForsRoots seed site indices sig).flatMap Subtype.val)

def twIndices (message : Node) :=
  let indices := baseWindows message.val 4 32
  let checksum := 480 - indices.sum
  indices ++ [(checksum >>> 8)%16,(checksum >>> 4)%16,checksum%16]

def twChain [HashSemantics] (seed : Node) (site : Stateless.Site) (i start : Nat) (v : Node) :=
  (List.range' start (15-start)).foldl (fun node step => slHash seed site.position
    (.chain site.keypair.toUInt32 i.toUInt32 step.toUInt32) node.val) v

def recoverTW [HashSemantics] (seed : Node) (site : Stateless.Site) (msg : Node) (sig : List Node) :=
  let tips := ((twIndices msg).zip sig).zipIdx.map fun ((digit,value),i) => twChain seed site i digit value
  slHash seed site.position (.wotsPk site.keypair.toUInt32) (tips.flatMap Subtype.val)

def recoverXmss [HashSemantics] (seed : Node) (site : Stateless.Site) (msg : Node) (sig : List Node) :=
  let node := recoverTW seed site msg (sig.take 35)
  climbIndexed (fun h i l r => slHash seed site.position (.xmss h.toUInt32 i.toUInt32) (l.val ++ r.val))
    site.keypair 0 node (sig.drop 35)

/-- The Python hypertree loop updates the current tree and leaf index after
    each XMSS recovery. -/
def hypertree [HashSemantics] (seed : Node) :
    Nat → Nat → Nat → Nat → Node → List Node → Node
  | 0,_,_,_,msg,_ => msg
  | n+1,layer,tree,leaf,msg,sig =>
    let site : Stateless.Site := ⟨⟨layer.toUInt8,tree.toUInt64⟩,leaf⟩
    let next := recoverXmss seed site msg (sig.take 44)
    hypertree seed n (layer+1) (tree >>> 9) (tree % 512) next (sig.drop 44)

def verifyStateless [HashSemantics] (key : StatefulPublicKey) (msg : Bytes) (s : Stateless.Signature) :=
  let selected := statelessSelection key s.r msg
  let root := recoverFors key.seed selected.bottom selected.indices s.fors.val
  (hypertree key.seed 5 0 selected.tree selected.leaf root s.ht.val).val == key.slRoot.val

def statelessFields (body : Bytes) : Option Stateless.Signature := do
  guard (body.length == 5776)
  let r ← (sized 16 (body.take 16)).toOption
  let fors ← readFixedNodes ((body.drop 16).take 2240) 140
  let ht ← readFixedNodes (((body.drop 16).drop 2240).take 3520) 220
  return ⟨r,fors,ht⟩

/-- Translation of the top-level public byte verifier and its framing.
    Successful decode calls the existing structural recovery implementations. -/
def verify [HashSemantics] (msg sig ctx pk : Bytes) : Bool := Id.run do
  if ctx.length > 255 then return false
  if pk.length != 48 then return false
  let some key := StatefulPublicKey.parse pk | return false
  let indicator :: body := sig | return false
  if indicator == 255 then
    let some s := statelessFields body | return false
    return verifyStateless key ([0,ctx.length.toUInt8] ++ ctx ++ key.sfRoot.val ++ msg) s
  let some s := stateful indicator body | return false
  let f := [0,ctx.length.toUInt8] ++ ctx ++ key.slRoot.val ++ msg
  let digest := statefulMessage s.randomizer key.seed key.sfRoot s.position f
  let some leaf := recoverWots key.seed s.position digest s.counter s.chains | return false
  return (climb key.seed s.position 0 leaf s.path).val == key.sfRoot.val

end Shrincs.PythonVerifier
