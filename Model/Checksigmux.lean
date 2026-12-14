import Statements.VerificationCost
import Statements.Binding

namespace Shrincs.Checksigmux

/-- Tapscript leaf version defined by CHECKSIGMUX. -/
def leafVersion : UInt8 := 0xc2

/-- Legacy BIP 342 tapscript leaf version. -/
def legacyLeafVersion : UInt8 := 0xc0

/-- Raised stack element byte cap under leaf version `0xc2` (vs. 520 under `0xc0`). -/
def maxStackElementSize : Nat := 6000

/-- Legacy BIP 342 stack element byte cap. -/
def legacyMaxStackElementSize : Nat := 520

/-- Unchanged BIP 342 stack item count limit. -/
def maxStackItems : Nat := 1000

/-- Per-input initial sigops budget under `0xc0` and `0xc2`: `50 + len(witness)`. -/
def initialSigopsBudget (witnessBytes : Nat) : Int := 50 + witnessBytes

/-- Parse `flag || pubkey_data`. Fails on empty public keys. -/
def parsePubkey (pk : Bytes) : Option (UInt8 × Bytes) :=
  match pk with
  | [] => none
  | flag :: rest => some (flag, rest)

/-- BIP 341 hash types valid in `0xc2`, excluding `SIGHASH_DEFAULT (0x00)`. -/
def validHashType (b : UInt8) : Bool :=
  b == 0x01 || b == 0x02 || b == 0x03 || b == 0x81 || b == 0x82 || b == 0x83

/-- Parse non-empty `signature_data || hash_type`, rejecting invalid `hash_type` bytes. -/
def parseSignature (sig : Bytes) : Option (Bytes × UInt8) :=
  match sig.getLast? with
  | none => none
  | some ht => if validHashType ht then some (sig.dropLast, ht) else none

/-- Pure scheme verifier and deterministic strictly positive sigops cost function
    required by CHECKSIGMUX ("Digital Signature Scheme BIP Requirements"). -/
structure SchemeHandler where
  verify : (pkData sigData sighash : Bytes) → Bool
  cost : (pkData sigData sighash : Bytes) → Nat
  cost_pos : ∀ pkData sigData sighash, 0 < cost pkData sigData sighash

/-- Scheme registry keyed by the 1-byte public key flag. `none` denotes a reserved
    auto-success flag per `leaf-version-0xc2.mediawiki`. -/
abbrev Registry := UInt8 → Option SchemeHandler

/-- Minimal CScriptNum decode/encode on up to 4-byte little-endian signed magnitudes
    used by `OP_CHECKSIGADD` (`0xc2` step 4 / step 11). -/
def decodeCScriptNum4 (bs : Bytes) : Option Int :=
  if bs.length > 4 then none
  else
    let rec go : Nat → Bytes → Nat
      | _, [] => 0
      | shift, b :: rest =>
        let mag := if rest.isEmpty then (b.toNat &&& 0x7f) else b.toNat
        (mag <<< shift) + go (shift + 8) rest
    let neg := match bs.getLast? with
      | some b => (b.toNat &&& 0x80) != 0
      | none => false
    let mag : Int := go 0 bs
    some (if neg then -mag else mag)

def encodeCScriptNum (n : Int) : Bytes :=
  if n == 0 then []
  else
    let neg := n < 0
    let absN : Nat := n.natAbs
    let rec push (x : Nat) : Bytes :=
      if h0 : x == 0 then []
      else
        let byte := (x % 256).toUInt8
        let next := x / 256
        if next == 0 then
          if (byte.toNat &&& 0x80) != 0 then
            [byte, if neg then 0x80 else 0x00]
          else
            [if neg then (byte.toNat ||| 0x80).toUInt8 else byte]
        else byte :: push next
    termination_by x
    decreasing_by
      have hpos : 0 < x := by
        cases x with
        | zero => simp at h0
        | succ _ => exact Nat.succ_pos _
      omega
    push absN

structure ExecState where
  stack : List Bytes
  budget : Int
  deriving Repr, DecidableEq

/-- Execute `OP_CHECKSIG` under CHECKSIGMUX (`0xc2`) rules.
    `sighashFn flag hashType` supplies the `TapSighash` message where `key_version = flag`. -/
def execChecksig (reg : Registry) (sighashFn : UInt8 → UInt8 → Bytes)
    (st : ExecState) : Option ExecState := do
  let pk :: sig :: rest := st.stack | none
  if pk.isEmpty then none
  if sig.isEmpty then
    return { st with stack := [] :: rest }
  let (flag, pkData) ← parsePubkey pk
  match reg flag with
  | none =>
    -- Reserved flag: succeeds unconditionally on non-empty signature with zero sigops debit.
    return { st with stack := [0x01] :: rest }
  | some handler =>
    let (sigData, ht) ← parseSignature sig
    let sighash := sighashFn flag ht
    let ok := handler.verify pkData sigData sighash
    let sc : Int := handler.cost pkData sigData sighash
    let budget' := st.budget - sc
    if budget' < 0 then none
    else if !ok then none
    else return { stack := [0x01] :: rest, budget := budget' }

/-- Execute `OP_CHECKSIGVERIFY` under CHECKSIGMUX (`0xc2`) rules. -/
def execChecksigVerify (reg : Registry) (sighashFn : UInt8 → UInt8 → Bytes)
    (st : ExecState) : Option ExecState := do
  let st' ← execChecksig reg sighashFn st
  let res :: rest := st'.stack | none
  if res.isEmpty then none
  else return { st' with stack := rest }

/-- Execute `OP_CHECKSIGADD` under CHECKSIGMUX (`0xc2`) rules. -/
def execChecksigAdd (reg : Registry) (sighashFn : UInt8 → UInt8 → Bytes)
    (st : ExecState) : Option ExecState := do
  let pk :: nBytes :: sig :: rest := st.stack | none
  if pk.isEmpty then none
  let n ← decodeCScriptNum4 nBytes
  if sig.isEmpty then
    return { st with stack := nBytes :: rest }
  let (flag, pkData) ← parsePubkey pk
  match reg flag with
  | none =>
    return { st with stack := encodeCScriptNum (n + 1) :: rest }
  | some handler =>
    let (sigData, ht) ← parseSignature sig
    let sighash := sighashFn flag ht
    let ok := handler.verify pkData sigData sighash
    let sc : Int := handler.cost pkData sigData sighash
    let budget' := st.budget - sc
    if budget' < 0 then none
    else if !ok then none
    else return { stack := encodeCScriptNum (n + 1) :: rest, budget := budget' }

/-- Instantiate a CHECKSIGMUX handler for SHRINCS given a fixed normative `ctx`
    (highlighting `FND-000005`: `0xc2` supplies only `(pubkey, sig, message)` without `ctx`). -/
def shrincsHandler (ctx : Bytes) (mode : Cost.SeedMode := .cold) (costPerUnit : Nat := 1) :
    SchemeHandler where
  verify pkData sigData sighash := Shrincs.verify sighash sigData ctx pkData
  cost pkData sigData sighash :=
    max 1 ((Cost.verify mode sighash sigData ctx pkData).2 / costPerUnit)
  cost_pos pkData sigData sighash :=
    Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left 1 _)

end Shrincs.Checksigmux
