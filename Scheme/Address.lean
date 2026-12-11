import Scheme.Types
import ThirdParty.LeanSVM.Sha256

namespace Shrincs

def Position.bytes (p : Position) : Bytes := p.height :: LeanSVM.Sha256.u64ToBeBytes p.index

inductive StatefulRole where
  | chain (chainIndex step : UInt32)
  | wotsPk
  | tree
  | prf (shape depth : UInt8) (chainIndex : UInt32)
  | grind
  deriving Repr

inductive StatelessRole where
  | chain (keypair chainIndex step : UInt32)
  | wotsPk (keypair : UInt32)
  | xmss (height index : UInt32)
  | forsTree (keypair height index : UInt32)
  | forsRoots (keypair : UInt32)
  | wotsPrf (keypair chainIndex : UInt32)
  | forsPrf (keypair index : UInt32)
  deriving Repr

structure AddressFields where
  tag : UInt8
  w1 : UInt32 := 0
  w2 : UInt32 := 0
  w3 : UInt32 := 0

def StatefulRole.fields : StatefulRole → AddressFields
  | .chain c s => { tag := 16, w2 := c, w3 := s }
  | .wotsPk => { tag := 17 }
  | .tree => { tag := 18 }
  | .prf shape depth c => { tag := 21, w1 := (shape.toNat * 2^24 + depth.toNat * 2^16).toUInt32, w2 := c }
  | .grind => { tag := 22 }

def StatelessRole.fields : StatelessRole → AddressFields
  | .chain k c s => ⟨0, k, c, s⟩
  | .wotsPk k => { tag := 1, w1 := k }
  | .xmss h i => { tag := 2, w2 := h, w3 := i }
  | .forsTree k h i => ⟨3, k, h, i⟩
  | .forsRoots k => { tag := 4, w1 := k }
  | .wotsPrf k c => { tag := 5, w1 := k, w2 := c }
  | .forsPrf k i => { tag := 6, w1 := k, w3 := i }

def packAddress (p : Position) (f : AddressFields) : Bytes :=
  p.bytes ++ [f.tag] ++ LeanSVM.Sha256.u32ToBeBytes f.w1 ++
    LeanSVM.Sha256.u32ToBeBytes f.w2 ++ LeanSVM.Sha256.u32ToBeBytes f.w3

def addressBytes (p : Position) (role : StatefulRole) := packAddress p role.fields

/-- On this path the position holds the hypertree layer and tree address. -/
def statelessAddressBytes (p : Position) (role : StatelessRole) := packAddress p role.fields

end Shrincs
