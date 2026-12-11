import Scheme.SignatureCodec

namespace Shrincs

variable [HashSemantics]

def Stateless.root (seed sk : Node) := Stateless.xmssRoot seed sk ⟨4, 0⟩

def StatefulSecretKey.bytes (k : StatefulSecretKey) : Bytes :=
  k.skSeed.val ++ k.skPrf.val ++ k.publicKey.seed.val ++ k.publicKey.slRoot.val ++
    [k.layout.shape.tag, k.layout.depth.toUInt8] ++ k.publicKey.sfRoot.val

/-- Both roots are derived from the same secret and public seeds. -/
def generateKey (sk prf seed : Node) (layout : Layout) : StatefulSecretKey :=
  let slRoot := Stateless.root seed sk
  let base : StatefulSecretKey := ⟨sk, prf, layout, ⟨seed, slRoot, seed⟩⟩
  { base with publicKey := ⟨seed, slRoot, base.treeRoot⟩ }

def keygen (entropy structureBytes : Bytes) : Except Error (Bytes × Bytes) := do
  let _ ← sized 48 entropy
  let [shape, depth] := structureBytes | throw .invalidFxmssStructure
  let some l := Layout.parse shape depth | throw .invalidFxmssStructure
  let k := generateKey (← sized 16 (entropy.take 16)) (← sized 16 ((entropy.drop 16).take 16))
    (← sized 16 (entropy.drop 32)) l
  return (k.bytes, k.publicKey.bytes)

/-- Import is the expensive one-time root validation step. Signing consumes
    a key created by keygen or already checked at this boundary. -/
def importKey (wire : Bytes) : Except Error StatefulSecretKey := do
  let k ← StatefulSecretKey.parse wire
  if k.treeRoot.val != k.publicKey.sfRoot.val ||
      (Stateless.root k.publicKey.seed k.skSeed).val != k.publicKey.slRoot.val then
    throw .inconsistentRoots
  return k

def sign (message ctx secretKey : Bytes) (counter : Option UInt64) (optRand : Option Node) :
    Except Error Bytes := do
  if ctx.length > 255 then throw .contextTooLong
  let k ← StatefulSecretKey.parse secretKey
  match counter.filter (fun q => (k.layout.select q.toNat).isSome) with
  | some q => signStateful message ctx k q
  | none =>
    let framed ← boundMessage ctx k.publicKey.sfRoot message
    return (Stateless.sign k framed optRand).bytes

def verify (message signature ctx publicKey : Bytes) : Bool :=
  match signature with
  | 255 :: body => Id.run do
    let some pk := StatefulPublicKey.parse publicKey | return false
    let .ok framed := boundMessage ctx pk.sfRoot message | return false
    let some sig := parseStatelessBody body | return false
    return Stateless.verify pk framed sig
  | _ => verifyStateful message signature ctx publicKey

end Shrincs
