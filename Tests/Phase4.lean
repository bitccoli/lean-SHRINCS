import Tests.StatelessVectors
import Proofs.Hybrid

namespace Shrincs.Tests.Phase4
open StatelessVectors

#guard verify message stateful context publicKey
#guard verify message deterministic context publicKey
#guard verify message randomized context publicKey

private def wireChecks (sig : Bytes) : Bool :=
  (decodeSignature sig).map Signature.bytes == some sig &&
  [sig.dropLast, sig ++ [0]].all fun malformed =>
    (decodeSignature malformed).isNone && !verify message malformed context publicKey

#guard [stateful, deterministic, randomized].all wireChecks
#guard !verify message [] context publicKey
#guard !verify message (deterministic.set 0 254) context publicKey
#guard !verify message (stateful.set 0 255) context publicKey

-- First bytes of R, FORS, and the hypertree, plus the last authentication node.
#guard [1, 17, 2257, 5776].all fun i =>
  !verify message (deterministic.modify i (· ^^^ 1)) context publicKey

private def bindingChecks (sig : Bytes) (oppositeRoot : Nat) : Bool :=
  !verify (0 :: message) sig context publicKey &&
  !verify message sig (0 :: context) publicKey &&
  !verify message sig context (publicKey.modify oppositeRoot (· ^^^ 1)) &&
  !verify message sig context (publicKey.drop 1) &&
  !verify message sig context (0 :: publicKey) &&
  !verify message sig (List.replicate 256 0) publicKey

#guard bindingChecks stateful 16
#guard bindingChecks deterministic 32

#guard (sign message (List.replicate 256 0) secretKey none none).isOk == false
#guard (sign message context (secretKey.drop 1) none none).isOk == false
#guard (keygen (List.replicate 47 0) [0, 2]).isOk == false
#guard (keygen (List.replicate 48 0) [1, 65]).isOk == false

end Shrincs.Tests.Phase4
