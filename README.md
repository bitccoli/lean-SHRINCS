# Lean 4 formalization plan for BIP SHRINCS

The executable specification covers both signing paths of the pinned Bitcoin BIP. Lean proves that both signing paths verify under the keypair returned by key generation and that the signature codec round-trips in both directions. The stateful proofs also establish the 240 WOTS+C verification steps and distinct physical leaf reservations in the wallet model. The counted verifier recovers both SHA-256 ranges published in the pinned BIP. Lean also extracts concrete hash collision or preimage witnesses from conflicting openings. The mixed-path SUF-CMA reduction now traces the five structural alternatives to three raw SHA-256 events. Its numerical forgery bound has explicit primitive assumptions and a separate term for exceeding the work budget. In a separate fresh-output experiment, Lean proves the BIP’s WOTS+C grinding-failure estimate.

**Conformance target.** Pin the BIP draft and its normative Python algorithms at `7bfbd44`. The draft lists comprehensive test vectors as future work. Generate reproducible fixtures from the pinned Python code and record their provenance. The original paper provides design background. [BIP PR #2407](https://github.com/bitcoin/bips/pull/2407) · [Pinned draft][bip] · [Normative Python][python] · [SHRINCS paper](https://eprint.iacr.org/2025/2203)

## Build and reproduce the implementation

Run `lake build` in this directory with the pinned Lean 4.36.0 toolchain. The default target checks the SHA-256 known answers and the Phase 1 fixtures. These cover the verifier’s stateful hash wrappers, the exact grinding input, accepted and rejected WOTS+C digit maps, context framing, a one-level FXMSS Merkle opening, and cold SHA-256 compression counts. [Hash wrappers](Scheme/StatefulHash.lean) · [Lean checks](Tests/Phase1.lean)

Call `Shrincs.verifyStateful message signature context publicKey` for the stateful wire API. The combined verifier dispatches indicator 255 to SLH-DSA. The default build checks signatures produced by the pinned Python signer for UXMSS and BXMSS, byte edits, parsing at depths 1, 8, 9, 63, 64, 65 and 255, and a synthetic 255-level path. [Verifier](Scheme/StatefulVerify.lean) · [Differential checks](Tests/Phase2.lean)

`Shrincs.WotsC.endpoint_calls_eq_240` counts one invocation per chain step in the traversal used by public-key recovery. The decoder accepts 32 base-16 digits summing to 240, so the remaining steps sum to `32 × 15 − 240 = 240`. This count covers the WOTS+C chains alone. The build also checks chain composition, the equal-sum antichain lemma, address injectivity and cross-path address disjointness. [WOTS+C proofs](Proofs/WotsC.lean) · [Address proofs](Proofs/Address.lean)

Call `Shrincs.signStatefulBytes message context secretKey (some counter)` to sign with a serialized 82-byte key. For both shapes the signer derives the HMAC randomizer, searches the 16-bit grinding counters in ascending order, generates WOTS+C chain values and serializes the authentication path. Missing or exhausted state returns `.statefulUnavailable` so the caller can select the stateless path. BXMSS subtree generation grows exponentially with tree depth. [Signer](Scheme/StatefulSign.lean) · [Tree and leaf selection](Scheme/Fxmss.lean)

`signStatefulBytes_verifies` concludes that the existing byte verifier returns true. It assumes successful key parsing, successful signing, and equality of the stored stateful root with the root computed from the seeds and layout. The proof derives WOTS+C recovery, existence and correctness of the selected opening, and signature parsing from their executable definitions. The default build reproduces four complete Python signatures byte for byte, including the last slot of each fixture key. [Wire correctness theorem](Proofs/StatefulCorrectness.lean) · [Opening existence](Proofs/Opening.lean) · [Signing checks](Tests/Phase3.lean)

`Wallet.attempt` takes a per-key transaction supplied by the storage backend. It obtains a committed reservation before invoking the signer. The model assumes transactions are serialized, restarts recover the latest committed state and loss of trustworthy state disables stateful signing. Under those assumptions, `Wallet.reserved_leaves_nodup` proves no two reservations in a trace share a physical leaf address. Failed signing consumes its reservation. The last slot seals the wallet, including counter `2^64 − 1` for BXMSS depth 64. [Wallet interface](Model/Wallet.lean) · [Freshness proof](Proofs/Wallet.lean) · [BIP storage guidance][state]

### Combined wire API

Call `Shrincs.keygen entropy structureBytes` with 48 bytes of entropy and a two-byte FXMSS layout. It returns an 82-byte secret key and a 48-byte public key. Call `Shrincs.sign message context secretKey counter optRand` to sign and `Shrincs.verify message signature context publicKey` to verify. A usable counter selects FXMSS and propagates grinding failure. A missing or exhausted counter selects SLH-DSA. Pass `none` for deterministic stateless signing or `some` 16-byte node for caller-supplied randomness. The pure signer relies on the caller to reserve usable counters. [Public API](Scheme/Hybrid.lean) · [Stateless implementation](Scheme/Stateless.lean)

`keygen_sign_verifies` takes two hypotheses, successful byte-level key generation and successful byte-level signing, and proves that verification returns true with the returned public key. For serialized keys from storage, `importKey` recomputes both roots once and `sign_imported_verifies` gives the same guarantee after successful import. The framing proof identifies the opposite root in each signed message. The stateless component proofs cover WOTS-TW chain recovery, forest-wide FORS openings and the five-layer XMSS hypertree. [Wire correctness and framing](Proofs/Hybrid.lean) · [Stateless proofs](Proofs/Stateless.lean)

`decode_encode` recovers every well-formed signature value. On the stateful branch this requires positive depth, an in-range index, 32 chains and a path of the indicated depth. The stateless type fixes the FORS and hypertree lengths. In the other direction, `encode_decode` proves that any successful decode yields a well-formed value whose encoding is exactly the input, including leading zero bytes in fixed-width fields. [Signature codec](Scheme/SignatureCodec.lean) · [Round-trip theorems](Proofs/SignatureCodec.lean)

### Reproducing conformance checks

To reproduce the fixtures, supply local Git checkouts containing the pinned commits. The generator reads their committed blobs by object ID and replays all 37 original libshrincs inputs against the BIP Python. On those inputs, 23 results agree with the old fixture and 14 differ. It also creates and verifies a small FXMSS signature in Python, then exports the leaf, sibling and root for Lean. [Generator](scripts/generate_vectors.py) · [Generated fixtures](Tests/Vectors.lean)

```sh
python3 scripts/generate_vectors.py --bips /path/to/bips --libshrincs /path/to/libshrincs --check
python3 scripts/generate_stateful_vectors.py --bips /path/to/bips --check
```

Omit `--check` in either command to regenerate its fixtures. The default Lake build uses the checked-in fixtures and has no Python or sibling-repository dependency.

For Phase 4 the native interop check generates a depth-two UXMSS keypair in each language. Under the same public key it compares a 548-byte stateful signature, a deterministic 5,777-byte stateless signature with no counter and a randomized 5,777-byte stateless signature after exhaustion. It verifies in both directions. The default build also checks tampered fields, cross-path binding, malformed lengths and the codec on these fixtures. [Interop driver](scripts/check_stateless.py) · [Lean checks](Tests/Phase4.lean)

```sh
python3 scripts/check_stateless.py --bips /path/to/bips --interop
```

Use `--regenerate` to update the Phase 4 fixture from the pinned Python.

## Verification costs

`Shrincs.Cost.verify mode message signature context publicKey` returns the ordinary verification verdict and the number of SHA-256 compressions charged. `verify_cost` classifies every byte input, including rejected ones. `erase_cost` proves the verdict equals `Shrincs.verify`. The cold count uses the block count passed to the vendored SHA-256 compression loop. Cached accounting starts with the midstate for the key’s 64-byte padded public seed already available. Computing that midstate once costs one compression. `resume_seed` proves that continuing the concrete SHA-256 loop from it gives the same digest. The interpreter computes reference digests in both modes. [Wire cost theorems](Statements/VerificationCost.lean) · [Counter](Scheme/VerifyCost.lean) · [Midstate proof](Proofs/SeedMidstate.lean)

For the BIP’s 32-byte message and empty context, the bounds for full verification are:

| Path | Cached seed | Cold SHA-256 |
|---|---:|---:|
| Stateful FXMSS | 255–509 | 498–1,006 |
| Stateless SLH-DSA | 467–2,792 | 883–5,533 |

For a caller message of `m` bytes and context of `c` bytes, write `L = 18 + c + m` for the framed length and `B(x) = ⌊(x + 72)/64⌋` for SHA-256 padding. On the stateful path the two message hashes cost `M = B(57 + L) + 2`. A completed opening at depth `d` costs `M + 250 + d` cached or `M + 492 + 2d` cold. A rejected grinding word costs `M + 1` cached or `M + 2` cold. Structural rejections on either path cost zero. A root mismatch pays for the full opening. [Stateful derivation](Proofs/StatefulCost.lean)

On the stateless path the message hashes cost `M = B(48 + L) + 2`. FORS uses 10 leaf hashes, 130 parent hashes and one root-list compression costing three cached blocks. Each of the five XMSS layers adds nine parent hashes, ten cached blocks to compress 35 WOTS-TW tips, and the chain steps for its recovered message. If `S` is the sum of those steps, the exact totals are `M + 238 + S` cached and `M + 429 + 2S` cold. The checksum bounds each layer to 45–510 steps. All-zero and all-one layer messages attain the individual endpoints. The overall interval bounds the five actual recovered messages. [Stateless derivation](Proofs/StatelessCost.lean) · [Endpoint checks](Tests/Phase5.lean)

Run the comparison with the pinned Python and the four constants in the pinned BIP table. The test counts each call made by the reference verifier. It exercises depth 1 and depth 255, a stateless signature, truncation, a final-root mismatch and a rejected grinding counter. [Reference check](scripts/check_costs.py) · [BIP verification table][performance]

```sh
python3 scripts/check_costs.py --bips /path/to/bips
```

## Binding at the hash inputs

At a fixed position, two different leaves with equal-depth paths to the same root yield two distinct serialized child-pair inputs with the same 16-byte parent hash at one address. The proofs cover FXMSS, XMSS and FORS, allow the sibling paths to differ, and include the padded seed and actual ADRS bytes in the witness. The public statements also recover the verified openings from wire bytes and prove that successful message framing uniquely determines the context, opposite root and caller message. [Merkle proof](Proofs/MerkleBinding.lean) · [Wire statements](Statements/Binding.lean)

For two accepted WOTS+C openings at the same seed, position and leaf, `wots_binding` distinguishes the following cases. Equal digit vectors from distinct digest/counter inputs give a collision in the BIP’s truncated grinding hash. Different vectors have a coordinate where the second opening starts earlier. If the tips differ, their compression collides. If the tips agree, the earlier walk either merges through a chain-hash collision or supplies a one-step preimage of the first opening’s value at that coordinate. `same_input_binding` covers changed chain values at the same digest and counter. Phase 6 uses the wire encodings and both verification paths to define a probabilistic game. [WOTS+C proof](Proofs/WotsBinding.lean)

## Mixed-path strong unforgeability

### Game and query budgets

The challenger samples 384 uniform key bits for the pinned key generator and uses one public key for the entire experiment. A classical adaptive adversary receives the public key, chooses contexts, messages and optional signing randomness, and sees signatures or errors. A win requires the combined byte verifier to accept a context, message and signature triple absent from the successful replies. A new signature on an already signed message qualifies. Event probabilities use the same uniform key tape and an independent, nonempty finite set of private adversary tapes. [Game](Model/SufCma.lean) · [Wire checks](Tests/Phase6.lean)

| Budget | What the game charges |
|---|---|
| `qSF` | Each stateful signing attempt. The oracle reserves a leaf before signing. Errors burn the leaf and consume one attempt. |
| `qSL` | Each explicit stateless attempt and each fallback after stateful reservations run out. |
| `qH` | SHA-256 compressions for direct hash queries, including padding, plus the cold Phase 5 cost of final verification. Over-budget runs lose. |

Key generation and signing are challenger work. The reduction reconstructs hash calls from public replies. Its transcript contains at most 256 calls per stateful opening and 191 per stateless opening, counting one WOTS tip vector as one call at this level. `qH` charges the underlying chain and compression work in final verification. Lean meters the explicit hash-oracle interface. Applying a concrete estimate to an implementation also requires charging any SHA computation performed inside an adversary callback. [Transcript budget](Proofs/GameBudget.lean) · [SHA accounting](Statements/VerificationCost.lean)

### WOTS+C grinding failure

Exactly 5,181,241,160,064,611,531,897,369,560,287,267,312 of the $2^{128}$ words have 32 base-16 digits summing to 240. Call that count $A$. For a fixed seed, leaf and digest, the 65,536 counters produce distinct BIP hash inputs. If their truncated outputs are fresh, independent and uniform, the probability of exhausting the search is $(1-A/2^{128})^{65536} < 2^{-1450}$. Lean checks the digit packing, the coefficient count, the all-rejected interpretation of the actual counter loop and the final integer inequality. This estimate assumes all counter outputs in the search are fresh. [Grinding proof](Proofs/GrindingFailure.lean) · [Pinned BIP][fallibility]

For a partially observed search, let $r=1-A/2^{128}$ and let $k$ be the number of distinct counters whose outputs are known for the chosen seed, leaf and digest. If a known word is accepted, exhaustion has probability zero. If all known words are rejected, exhaustion has probability $r^{65536-k}$, conditional on the remaining outputs being independent and uniform given the entire prior history. The proof allows the exposed counters to occur anywhere in the BIP loop. [Conditional count and counter partition](Proofs/AdaptiveGrinding.lean)

Across $s$ searches with at most $k$ exposed counters per search, Lean bounds the probability of any exhaustion by $1-(1-r^{65536-k})^s$, and hence by $s\,r^{65536-k}$. Later searches may depend on everything observed earlier. The exposure count includes outputs learned in earlier searches for the same hash inputs. For at most 1,024 exposed counters per search and at most $2^{32}$ searches, the bound is strictly below $2^{-1396}$. These estimates concern signing availability under the conditional fresh-output model. The mixed-path forgery theorem has its own hash assumptions. [Adaptive bounds](Proofs/AdaptiveGrinding.lean) · [Regression checks](Tests/Phase6.lean)

### Forgery bound and hash assumptions

For budget $b=(q_{SF},q_{SL},q_H)$, let each $ε_i(b)$ bound the probability of its event in the same adaptive signing experiment. All events inspect a candidate opening before checking its final root. A logged call comes from verifying a previously issued signature. Each comparison uses the actual padded seed, 22-byte address and fixed-width node serialization. [Hash games](Model/HashGames.lean) · [Hash inputs](Model/HashTranscript.lean)

| Event | Hash assumption that needs an advantage estimate |
|---|---|
| Target | A fresh addressed hash input hits either public root or a node used as an input to a logged call. |
| Collision | Distinct candidate and logged SHA inputs give the same truncated 16-byte output. |
| Chains | Two different word and chain-value vectors at the same WOTS key reconstruct the same ordered tips. This is an endpoint-binding assumption for the BIP’s WOTS+C and WOTS-TW addressed chains. |
| Stateful digest | A new context, message or stateful header yields a previously logged grinding word at the same position through `H_msg_sf` and `H_grind`. The header includes the position, randomizer and counter. |
| Forest coverage | A new context, message or stateless randomizer makes `H_msg_sl` select ten FORS leaf addresses all present in the log. Earlier signatures may contribute different addresses. |

`mixed_reduction` proves that every winning tape lies in the union of these five events. For an already signed context, message and header, equal roots and aligned calls force the same wire signature. For a new descriptor, following the hash calls back from the public root yields a target hit, a conflicting call, or a covered digest. `mixed_forgery_bound` therefore gives $P[\mathrm{forge}] \leq ε_{target}+ε_{collision}+ε_{chains}+ε_{sf}+ε_{fors}$. No independence between the events or the two paths is required. [Extraction proof](Proofs/Forgery.lean) · [Probability theorem](Proofs/ForgeryBound.lean)

A second theorem allows bounds for **one fixed candidate call** or **one fixed candidate/logged pair**. With those per-index advantages $δ$ and the same whole-digest advantages, `indexed_forgery_bound` gives

$$
P[\mathrm{forge}] \leq 256δ_{target} +
65536(q_{SF}+q_{SL})(δ_{collision}+δ_{chains}) + ε_{sf}+ε_{fors}.
$$

Every advantage is parameterized by the three budgets and includes the leakage from real shared-seed signing. Setting either signing quota to zero gives the single-signing-path game while still permitting a forgery on either verification path. Numerical forgery security for SHA-256 requires external estimates for these hash games. Grinding exhaustion already appears as an oracle error in the real game and contributes no extra summand. [Indexed theorem](Proofs/IndexedHashGames.lean) · [Public imports](Statements/Security.lean)

### Bitcoin profile bounds

The checked profiles use depth-eight UXMSS or BXMSS, one key and a budget of 65,536 cold SHA-256 compression calls shared by direct requests and final verification. A direct request costs at least one compression, including on a cache hit. The larger number $Q$ bounds fresh draws in the shared ideal oracle over the entire admitted game, including key generation, signing and public replay. Signing quotas count attempts, including errors. The closed adversary has limits of 4,096 advice bytes, 65,536 instructions and 8,192 bytes per register. [Accounting and profile statements](Statements/BitcoinProfiles.lean) · [Work bound](Proofs/GameWork.lean) · [Tape sufficiency](Proofs/TapeBudget.lean)

| Stateful attempts | Stateless attempts | UXMSS $Q$ | UXMSS $b$ | BXMSS $Q$ | BXMSS $b$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 697,659 | 89 | 951,575 | 88 |
| 0 | 1 | 2,317,302 | 85 | 2,444,260 | 85 |
| 1 | 1 | 2,522,398 | 85 | 2,776,314 | 85 |
| 1 | 2 | 4,347,137 | 57 | 4,601,053 | 57 |
| 1 | 3 | 6,171,876 | 43 | 6,425,792 | 43 |
| 1 | 4 | 7,996,615 | 31 | 8,250,531 | 31 |
| 1 | 9 | 17,120,310 | 16 | 17,374,226 | 16 |

For each row, Lean checks that the explicit ideal terms sum to less than $2^{-b}$. For a positive number of private tapes, the concrete forgery probability under the stated hypotheses is bounded by that ideal contribution plus $L/2^{128}+S/2^{256}$. Here $L$ sums the excess allowed by the disclosure-conditioned keyed-input prediction hypothesis, and $S$ is the whole-game distinguishing allowance for concrete SHA-256. Neither allowance has a numerical estimate in these profiles. A forgery can reuse a signed message if the verified context, message and signature triple is fresh. [Definition of the two allowances](Proofs/Phase8Bound.lean) · [Wire game](Model/SufCma.lean) · [Default regression and axiom checks](Tests/Phase8.lean)

**First hidden query.** Direct prequeries remain public. Each successful signature releases the inputs that its verifier can reconstruct. A stateful signature also reveals every rejected WOTS+C grinding input preceding its winning counter. Lean proves agreement of the shared and hidden-table executions up to the first query to an unreleased row. Two finite counts bound the probability of that event on completed samples. The first recursively counts digest branches and charges each unused suffix once. The second uses the actual release schedule and groups public queries by the bytes asked. Within each group it counts how often each possible operand occurs in the still-hidden sets and charges the largest count. This second bound allows correlations between keys, signatures and guesses. [Disclosure schedule](Proofs/DisclosureSchedule.lean) · [Branch count](Proofs/HiddenMass.lean) · [Exposure and mixed-game bounds](Proofs/HiddenExposure.lean)

For fixed key and coin tapes, divide the smaller upper count by $(2^{256})^Q$. For a collection of joint key, coin and digest tapes, divide the exposure bound by the size of the collection. If each group's peak is at most a fraction $T/2^{128}$ of its query opportunities, the total hit probability is at most $T/2^{128}$ times the mean number of opportunities. For winning, budget-admitted runs, the profile draw cap $Q$ bounds that number of opportunities. Lean substitutes $QT/2^{128}$ for this part of the mixed-path forgery probability. Establishing a small peak for the Bitcoin profiles and bounding eligible operand matches that occur without a first hit remain open. The numerical profile table retains its keyed-prediction and SHA-256 hypotheses. [Counting theorems](Proofs/HiddenExposure.lean) · [Bitcoin budget theorem](Statements/HiddenBudget.lean) · [Profile hypotheses](Proofs/Phase8Bound.lean)

For depth-eight UXMSS with one stateful signing attempt and no stateless requests, the stopped-prefix certificate groups queries from the full completed tape ensemble, including losing runs. It uses $Q=697659$ and proves a $2^{-89}$ upper bound for a first hit on any budget-admitted completed run given concentration allowance $T=2^{19}$. The same number holds in the independent-operand benchmark without that premise. The ideal tape's 128-bit prefix collision probability is separately at most $2^{-89}$. If the concentration premise is established only on collision-free tapes, the combined bound is $2^{-88}$. Proving the premise for the pinned scheme's adaptive disclosures remains open. [UXMSS certificates](Statements/UxFirstHidden.lean)

The key entropy proof identifies the exact bijection between the uniform key tape and three 128-bit words. A second proof connects private calls to independent digest labels whenever their serialized inputs are distinct. The trace proof characterizes precisely when an operand has already been released at its first public use. In a no-hit operand match, the first public use is either a fresh query or a query of a previously released input. The classical composition charges those residual matches separately. For the UXMSS stateful-only profile, it proves a bound of $2^{-87}+(\rho+S)/2^{256}$ for concrete SHA-256, assuming the collision-free concentration premise, residual allowance $\rho$, and SHA comparison allowance $S$. The entropy bijection concerns the raw seed. Proving the concentration bound after exposure of the computed roots and the signing response remains open. [Key entropy](Proofs/KeyEntropy.lean) · [Fresh private draws](Proofs/PrivateDraws.lean) · [No-hit operands](Proofs/NoHitOperand.lean) · [Classical bound](Statements/StoppedClassical.lean)

For depth-eight UXMSS, the actual ideal key generator has 292,368 distinct serialized inputs, including those for the stateless root. Lean proves that its public roots are the truncations of digest draws 287,742 and 292,367 using zero-based indices. Keeping those draws and the public seed fixed gives the same initial public key for any secret seed words. A fixed batch of $q$ queries chosen from that initial key matches a key-generation seed-bearing PRF input with probability at most $q/2^{128}$. This bound covers initial PRF queries before hash answers or signatures. The hidden chain and Merkle operands and adaptive signing disclosure still require the full concentration proof. Lean proves that the first UXMSS signing chains and the authentication-path calculation use inputs already hashed during key generation. A WOTS+C opening's public chain suffix cannot reveal its own immediately preceding step. Another stateful opening can reveal that predecessor only with a strictly lower digit on the same chain. [Key generation and fixed public view](Proofs/KeygenAddresses.lean) · [Initial PRF batch bound](Statements/UxKeygenSecrecy.lean) · [Signing cache reuse](Proofs/SignCache.lean) · [WOTS+C release conditions](Proofs/UnreleasedPredecessor.lean)

For the actual memoized UXMSS key generator, replacing any single nonroot digest draw leaves its initial public key unchanged, even though later hash inputs may change. Holding all other draws fixed, a batch of $q$ guesses selected from that public key hits the replaced draw's 128-bit prefix on at most $q2^{128}$ of the $2^{256}$ possible replacement digests. This is a marginal bound for one draw before signing. It does not establish the concentration premise for all still-hidden operands after adaptive disclosures. [Nonroot draw privacy](Proofs/UxDrawPrivacy.lean)

The stopped classical reduction has also been instantiated for all fourteen depth-eight Bitcoin profiles with their exact draw caps. Each theorem names its concentration bound, no-hit residual allowance and whole-game SHA comparison allowance. In a no-hit match, Lean identifies the earlier successful signing response and the verifier or grinding input that released the operand. A budget-admitted, one-attempt UXMSS transcript has at most one checked signed opening. Numerical residual allowances and the adaptive concentration proof are still open. [Conditional profile theorem](Statements/ProfileStopped.lean) · [Release witness and opening count](Proofs/NoHitRelease.lean)

**Adaptive FORS coverage.** There are ten selected leaves at one 45-bit site. If at most $s$ donor signatures cover them, at least one donor supplies $\lceil 10/s\rceil$ rows. Lean counts the digest completions for each possible mask of supplied rows, including unused digest bits. Repeated donors and prequeries are included. Distinct descriptors that reuse an outer hash input are charged to the separate collision event. [Donor and mask proofs](Proofs/TwoDonor.lean) · [Sampled reduction](Proofs/SampledReduction.lean) · [Probability bound](Proofs/ROMBound.lean)

| Stateless signing quota | FORS contribution to the classical ideal bound |
|---:|---:|
| 0 | 0 |
| 1 | $Q^2/2^{175}$ |
| 2 | $Q^2/2^{102}$ |
| 3 | $Q^2/2^{89}$ |
| 4 | $Q^2/2^{77}$ |
| 5–9 | $Q^2/2^{65}$ |
| 10 or more | $Q^2/2^{58}$ from the shared site and first leaf |

### Bitcoin verifier and stateful wallet integration

The pinned BIP supplies a Python verifier and wallet state requirements. The native `bitcoinShrincs verify MSG SIG CTX PK` command accepts binary files and returns status 0 for acceptance and 1 for rejection. Its byte-level verdict is definitionally equal to the proved combined verifier. The stateful signer takes the same message and context and a key validated at import. A successful signature verifies under that key. The caller supplies the Bitcoin message to sign and its context. Consensus script execution and transaction sighash construction are outside this interface. [Normative Python][python] · [BIP state requirements][state] · [Native entry point](Integration/Bitcoin.lean) · [Refinement proofs](Proofs/BitcoinWallet.lean)

The wallet adapter reads an initialized TPM NV counter, increments it, reads again, and signs with the earlier value only when the reads differ by exactly one. For a usable ticket, Lean proves the selected leaf agrees with the durable wallet reservation and the signer returns the same result as the combined API. Each invocation requires a fresh increment. A lost acknowledgement, overlap, crash, or signing failure can consume a leaf. The no-reuse proof assumes an immutable key-to-device-and-index binding, a counter that survives rollback without reset or cloning, trusted reads, and one use per acknowledged increment. Provisioning must account for the counter's starting value and the key's layout capacity. The adapter stops at the hardware maximum and therefore leaves counter $2^{64}-1$ unused even for a full-depth layout. The internal `sign-committed` command assumes its caller enforced those conditions. Differential tests exercise both layouts, both signature paths, corrupted wires and wallet failures. A separate test provisions a temporary software TPM and restarts it between reservations. Hardware provisioning, the external Python process and deployed Bitcoin node or wallet code remain outside the Lean proof. [Wallet adapter](Integration/tpm_wallet.py) · [Wire and failure tests](scripts/check_bitcoin_wallet.py) · [Software TPM test](scripts/check_tpm_wallet.py)

`bitcoinShrincs sign-stateless MSG CTX SK [RAND]` writes a raw 5,777-byte signature to standard output. It accepts the 82-byte secret key from key generation or trusted storage. Omitting `RAND` uses BIP deterministic signing. To supply randomness, pass a file containing exactly 16 bytes. The command invokes the combined Lean signer with no counter. The differential check compares signatures byte for byte in both modes, for UXMSS and BXMSS. [Command](Integration/Bitcoin.lean) · [Pinned Python][python]

The native key commands use binary input and output. `keygen ENTROPY LAYOUT` takes 48 bytes of caller-supplied entropy and the BIP's two layout bytes. It emits the 82-byte secret key. `import-key SK` recomputes and validates both roots before emitting the 48-byte public key. Lean proves that importing a generated key yields the accompanying public key. The reference check compares both outputs with the pinned Python and checks corrupt keys and malformed generation inputs. [Key workflow](Integration/Bitcoin.lean) · [Round-trip proof](Proofs/Hybrid.lean)

Lean checks that the pinned Python verifier's Lean translation gives the same verdict on every input in its declared message domain. The translation includes wire parsing, message framing, WOTS+C and WOTS-TW chain recovery, FORS, FXMSS, XMSS and hypertree loops. The refinement uses a shared hash interpretation and canonical address serialization. A separate source-shaped Lean interpreter follows the pinned Python `base_2b` refill loop. Lean proves universal equality for all verifier digit calls: full-byte 4-bit WOTS message extraction, the three-digit WOTS-TW checksum from two bytes, and the ten 13-bit FORS windows from 17 bytes. The 13-bit proof tracks the accumulator and shows the ten outputs encode the leading 130 bits. A further theorem substitutes that source-shaped loop into the stateless selection calculation. A source-pin check compares the exact pinned Python loop with Lean on representative inputs, including zero padding. Connecting the hand-translated Python operations to CPython execution, and source-shaped proofs for parsing and hash framing, remain open. Both verifier models accept checked-in signatures from the pinned Python. [Verifier translation](Scheme/PythonVerifier.lean) · [Byte refinement and source-loop equality](Proofs/PythonVerifier.lean) · [Source-shaped loop](Scheme/PythonBase2b.lean) · [Source check](scripts/check_python_base2b_source.py)

```sh
lake build bitcoinShrincs
lake exe bitcoinShrincs keygen entropy.bin layout.bin > sk.bin
lake exe bitcoinShrincs import-key sk.bin > pk.bin
python3 scripts/check_bitcoin_wallet.py --bips /path/to/bips
# On a host with swtpm and tpm2-tools
python3 scripts/check_tpm_wallet.py
```

### Multiple keys and quantum queries

The classical game exposes every public key, assigns each key an independent 384-bit entropy tape and signing ledger, and shares one SHA function and direct compression budget. The adversary may switch signing keys and choose its target after observing responses. Targeted freshness is checked against the selected key's ledger. Lean proves that directing every operation to one key recovers the original wire game and that joint wins equal the sum of marked-key wins. Each marked experiment still gives the adversary the other keys and their signing oracles. [Classical game and refinements](Model/MultiKeyClassical.lean)

The quantum game allows a bounded register of real amplitudes with a common power-of-two normalization, additive norm-preserving gates up to that normalization, intermediate measurements, classical signing calls, and a global budget of coherent hash queries. Each query XORs the shared 256-bit hash into its answer register. The classical verifier and all signers use that same hash. The query budget counts full coherent oracle calls. The verifier has its own compression budget. The comparison experiment measures the address at each oracle call and retains the remaining quantum state. For address width $a$ and at most $q$ coherent queries, Lean proves

$$
P_{\rm coherent}(\text{any key}) \le 2^{a q} \sum_i P_{\rm measured}(\text{key }i).
$$

The bound holds for each world and for finite mixtures, including uniform key tapes and a random function on a declared finite input support. Lean checks the Born numerator against its common denominator and a one-query example where interference doubles the probability for a chosen target. The factor can exceed the reciprocal of the measured probability. A useful multi-user post-quantum security level for SHRINCS needs a scheme-specific reduction, bounds on the marked experiments with the auxiliary keys available, and a quantum SHA comparison. The classical profile exponents above apply only to their stated single-key game. [Coherent SHA oracle](Model/QuantumOracle.lean) · [Joint experiment](Model/MultiKey.lean) · [Measurement inequality](Proofs/QuantumMeasurement.lean) · [Multi-key theorems](Statements/MultiKey.lean) · [Independent key and oracle tapes](Statements/QuantumTapes.lean) · [Regression and axiom checks](Tests/Phase9.lean)

A separate quantum hybrid theorem bounds the squared change in amplitudes when the shared XOR oracle is patched on a rare set of addresses. The loss is quadratic in coherent queries and independent of the address width. With eight independent 128-bit hidden tapes, at most $2^{19}$ matching labels per key and address, and 65,536 coherent queries, the probability of outputting a marked address is at most $2^{-70}$ under the patch-incidence bound. The theorem conditions on a common comparison circuit and addresses quantum hidden-input search. Transferring it to adaptive SHRINCS signing and strong unforgeability still requires a scheme-specific hybrid. [Quantum hybrid](Proofs/QuantumHybrid.lean) · [Eight-key certificate](Statements/QuantumHiddenSearch.lean)

The actual key-generation snapshots can now initialize one shared oracle for the quantum game. Lean proves that every key-generation input starts with the corresponding public seed, so the tables of keys with distinct public seeds are disjoint. In the eight-key independent-seed experiment the probability of a repeated seed is at most $2^{-122}$. The comparison still needs an address-incidence proof through adaptive signing to instantiate the hidden-input bound for a forgery experiment. [Joint oracle initialization](Proofs/QuantumKeygen.lean)

For a measured query, Lean proves that the two outcomes preserve total squared comparison distance. The next query may use a different address encoding on each branch, with a $4K$ one-query loss under a per-branch incidence cap $K$. The full adaptive quantum bound still needs a scheme-specific incidence cap and a coupling for signing responses between oracle worlds. [Adaptive measurement step](Proofs/QuantumAdaptive.lean)

For eight independent public-seed tapes, Lean bounds the incidence of a fixed raw address among actual key-generation inputs, even when the private words and hash function depend on all tapes. This yields a $2^{-89}$ coherent key-generation address-search certificate for a common circuit independent of those seeds. Bitcoin public keys reveal the seeds, so this certificate does not apply directly to the public-key-aware adversary. Lean also proves that two hash functions agreeing on every input used by a signing execution yield the same signature and the same multi-key wallet and ledger transition. A numerical bound on disagreement at those inputs after public keys, signing responses and measured branches is still needed for the full quantum forgery theorem. [Key-generation incidence](Proofs/QuantumSeedIncidence.lean) · [Signing coupling](Proofs/QuantumSigningCoupling.lean)

For one nonroot digest draw in the actual depth-eight UXMSS key generator, Lean also proves a public-key-aware coherent search bound of $2^{-92}$ for its 128-bit prefix under 65,536 queries. Replacing that draw leaves the public key fixed, so the comparison circuit can depend on the public key. This result still needs a proof that a particular unreleased raw SHA input carries that draw, followed by a joint analysis across draws, keys and signing disclosures. [One-draw quantum bound](Proofs/QuantumUxDraw.lean)

## Scheme and proof targets

| Component | What the Lean specification must capture |
|---|---|
| Public key and cross-path binding | The 48-byte key is `pk_seed ‖ sl_root ‖ sf_root`, three 16-byte fields. Stateful verification hashes a framed message containing `sl_root` and compares the reconstructed root with `sf_root`. Stateless verification passes `sf_root ‖ message` and the context to SLH-DSA and checks against `sl_root`. |
| Stateful path | FXMSS uses WOTS+C. UXMSS and BXMSS are the two specified signer shapes. Both use the same verifier, which receives a leaf height and index. For leaf depth `d = 255 − height`, the signature occupies `1 + 16 + ⌈min(d, 64)/8⌉ + 2 + 512 + 16d` bytes, from 548 to 4,619. |
| Stateless path | Indicator 255 selects a 5,777-byte signature. The body uses FORS, a five-layer XMSS hypertree and WOTS-TW checksum chains. A caller can choose this path even with valid state. Missing or exhausted state also selects it. |
| Correctness and failure | For valid inputs and keys from key generation, prove that every successful signing result verifies. Stateful WOTS+C searches up to 65,536 counters and can return a grinding error. Bounding that event requires a probability model. Stateless WOTS-TW uses a deterministic checksum. |

Sources for the encodings, dispatch rules and failure cases are the [key format][keys], [verifier][verify], [FXMSS definition][fxmss] and [signing fallibility section][fallibility].

## Existing SHRINCS proofs in Rocq

`libshrincs` at `e33b4a6` is the closest prior work for the stateful WOTS+C leaf. Its Rocq theorem connects successful signing to public-key recovery, VST contracts for the three public C leaf operations, and an SSProve known-message one-time security bound. The adversary fixes its digest before key generation and wins on a different digest. Six reductions bound its advantage in terms of hash games. A separate theorem covers the C SHA-256 implementation. The full FXMSS tree, stateless path, wallet transitions and mixed-path SUF-CMA game are covered by the Lean development. [Public theorems][rocq-theorem] · [Game definitions][rocq-games]

**Revision difference.** The Rocq specification follows Python revision `86cfca6`. Its `H_grind` hashes four zero bytes between the 32-byte digest and the 16-bit counter. The BIP pinned here uses eight. In the upstream height-zero, index-zero, counter-zero test, the Rocq project’s expected digest is `f23352bd9f70779e1564de4498cdd4f8`. The pinned BIP produces `8108e493e6ef084859646bfa7e6b1167` on the same input. Both successful WOTS+C recovery examples in the upstream fixture return `None` when replayed verbatim against the pinned BIP. [Rocq hash input][rocq-spec] · [BIP hash input][bip-grind] · [Upstream known-answer cases][rocq-kat]

Use the Rocq contracts and game definitions as references when stating the corresponding Lean lemmas. Preserve the provenance of old vectors, regenerate expected outputs from the BIP pin and check which intermediate bytes agree. Applying a Rocq security result to the Lean scheme would require relating the concrete hash inputs and the two security games.

### How the six Rocq reductions relate to the Lean witnesses

The pinned Rocq game commits to one digest before key generation. A successful forgery must use a different digest. Its public-seed games register bounded targets at distinct tweaks before seed revelation. In the SMUD, SMTCR and SMPRE games the separate evaluation oracle permits calls outside the target address class. The following restrictions matter when turning a Lean witness into a game adversary. [Rocq games][rocq-games] · [Instantiated bound][rocq-theorem]

| Reduction | Assumption and oracle budget | Connection to the BIP |
|---|---|---|
| PRF for chain starts | Up to 32 distinct inputs under one hidden secret seed, compared with independent random outputs. The key stays secret. | The input identifies the public seed and chain-specific PRF address, including the FXMSS layout. |
| SMUD for chain hybrids | Up to 32 distinct chain tweaks per hybrid experiment. Each challenge returns the hash of a hidden random input or an independent random output. | The addressed `F` call has a 16-byte payload. This hybrid supplies the target distribution used by the chain games. |
| STCRP for grinding | One target, first valid result in a search of up to 65,536 counters. The check requires a different base digest. There is no evaluation oracle. | The Lean witness uses the exact eight-zero-byte BIP frame. A counter change alone can give a collision witness in Lean. The Rocq game also requires the digest change. |
| SMTCR for tip compression | One chosen target tip vector before revelation. Win with a different vector at its recorded address. | `tipsInput` contains the padded seed, WOTS+C public-key ADRS and 512 bytes of chain tips. |
| SMTCR for chain merging | Up to `32 + 32 × 16 = 544` chosen targets at distinct chain tweaks. Win with a second input at a recorded tweak. | A merge gives distinct 16-byte values at the same chain and step. |
| SMPRE for chain inversion | Up to 32 distinct target tweaks. Each returns the hash of a hidden random input. The check accepts any preimage at that tweak. | The descending-coordinate witness hashes to a particular value in the first opening, one step before its disclosed digit. |

## What to reuse from leanSPHINCS

The upstream revision inspected was `28e21de`. These are candidates for selective ports. In particular, several short proofs live in modules that import Ethereum-specific parameters or cryptographic models.

| Candidate | Reuse in SHRINCS |
|---|---|
| `encoding_antichain`, `verification_chain_steps` | Extract the equal-sum argument over finite digit vectors. Instantiate it at 32 chains, radix 16, sum 240. Distinct valid encodings force a smaller coordinate. Distinct digest/counter inputs yielding the same encoding require a separate argument. [Code.lean][code] |
| `chainWalk_add`, `eval_treeFold_path`, `eval_forsRecover` | Reuse chain composition and the induction that reconstructs a parent from an authenticated child. Supply SHRINCS’s addresses, sibling order and tree coordinates. The balanced-tree lemmas are especially relevant to the stateless path. [Recovery.lean][recovery] |
| `bytesBE_injective`, `fieldBytes_injective` | Reuse fixed-width big-endian field proofs for the 22-byte ADRS. Introduce SHRINCS’s payload types, reserved bytes and role tags. Prove injectivity over valid typed addresses and disjointness of the two paths’ address images. [Bytes.lean][bytes] · [BIP ADRS][adrs] |
| Hash-parameterized verifier and cost interpreter | Write the verifier once. Interpret its hash operations with concrete SHA-256 for execution and with values plus compression counts for cost proofs. Tie the counts to the same byte framing, padding and truncation as the executable spec. [Twin.lean][twin] · [Counted.lean][counted] |
| Reviewable statements and build checks | Keep algorithms in `Scheme/`, security assumptions and games in `Model/`, headline theorem types in `Statements/`, derivations in `Proofs/`, and conformance fixtures in `Tests/`. Check theorem types and axiom dependencies in the default build. [Upstream review and build guide][formal] |

The concrete interpreter uses the byte-list SHA-256 module from LeanSVM revision `d27a8bfacfc44fbea9cdfab2d3d5dbf17523763a`. The source is included verbatim with its Apache-2.0 license, digest-length proof and three known-answer proofs, including a two-block padding case. [Vendored SHA-256](ThirdParty/LeanSVM/Sha256.lean) · [License](ThirdParty/LeanSVM/LICENSE)

The upstream 143-bit SUF-CMA result depends on a Keccak random-permutation game, signing limits, and a budget that charges direct oracle queries and final verification. SHRINCS needs a SHA-256 model, a stateful signing oracle and new bounds. The transferable practice is to expose those choices in the theorem statement. [Upstream security theorems][security]

## Phase-by-phase implementation plan

### Phase 1 — Establish an executable baseline

1. Initialize the Lake project, pin Lean and record the BIP, libshrincs and leanSPHINCS revisions. Define the public byte types, parameter constants, structured errors and bounded integer conversions.
2. Define a hash interface that supports concrete and counted execution. Wire in SHA-256 and implement the BIP wrappers needed by stateful verification, including seed padding, framed inputs and 16-byte truncation where specified.
3. Write a fixture generator against the pinned Python. Replay the libshrincs WOTS+C cases and include the eight-zero-byte grinding input as a regression test. Add ADRS bytes, WOTS+C digit maps and an FXMSS opening. Keep inputs, expected outputs, source revision and generation command together.

**Completion check.** A clean build runs the SHA-256 known answers, and Lean reproduces the checked-in Python component outputs byte for byte.

### Phase 2 — Deliver the stateful verifier

4. Implement typed stateful and stateless ADRS serializers. Port the fixed-width injectivity argument and prove that the type byte separates the two paths.
5. Implement WOTS+C digit validation, chain iteration and public-key recovery. Port chain composition and the antichain lemma. Prove that a valid encoding leaves exactly `32 × 15 − 240 = 240` chain steps, counting each application of the chain function once.
6. Parse stateful signatures and implement the shape-independent FXMSS fold. Use the indicator to determine the index width and authentication path length. Reject out-of-range indexes and trailing bytes. Bind the context and stateless root exactly as the BIP verifier does.

**Completion check.** The verifier agrees with Python on valid openings from both shapes and on malformed inputs. Include depths 1, 8, 9, 63, 64, 65 and 255 in parser tests. Use synthetic paths for deep cases so testing the wire format never requires generating an enormous balanced tree. The 240-step theorem builds.

### Phase 3 — Prove stateful signing correctness and leaf freshness

7. Implement leaf selection, node generation and authentication paths for UXMSS and BXMSS. Prove that distinct usable counters for a fixed key select distinct `(height, index)` pairs. Cover the two deepest UXMSS leaves and BXMSS depth 64, where the last counter fits in 64 bits and the leaf count requires 65.
8. Implement stateful signing with the smallest valid 16-bit grinding counter and explicit exhaustion. Prove that whenever signing succeeds, WOTS+C recovers the generated leaf and the FXMSS fold reconstructs the stateful root.
9. Model the wallet separately from the pure signer, which accepts a caller-supplied counter. Model serialized, durable reservation before signing, the final reservation that records exhaustion, and recovery with unavailable state. Prove freshness across allowed crash/restart transitions under explicit rollback-resistance assumptions. [BIP state-management guide][state]

**Completion check.** Both shapes satisfy successful-signature correctness. A failed or interrupted signing attempt after reservation may consume a leaf, and no allowed wallet trace can issue that leaf twice.

### Phase 4 — Complete the stateless path and public API (complete)

10. Implement WOTS-TW digit and checksum encoding, FORS opening and recovery, and hypertree signing and verification. Reuse the balanced Merkle recovery argument with the BIP’s forest-wide indexes and layer addresses.
11. Implement key generation, key import validation and top-level dispatch. Prove the exact cross-path framing equations for both branches and successful sign/verify correctness for the public byte API, including deterministic and randomized stateless signing.
12. Prove both codec directions over well-formed signature values: decoding an encoding recovers its value, and re-encoding any successfully decoded byte string recovers the original bytes. Exercise both branches with deterministic Python fixtures, wrong-length keys, invalid context lengths, truncation and trailing bytes.

**Completed.** Lean and the pinned Python each accepted the other’s signatures under the same 48-byte key on both paths. The sign/verify theorem uses the combined wire API, and the codec proofs use the parsers called by that verifier.

### Phase 5 — Prove verification costs and structural security lemmas (complete)

13. Run the verifier with a SHA-256 compression counter. Prove erasing counts preserves the result. State bounds for accepted and rejected inputs with message length, context length, leaf depth and cached seed-midstate treatment explicit. Reconcile the 32-byte-message, empty-context specialization with the draft’s published ranges of 255–509 stateful and 467–2,792 stateless compressions. [BIP performance table][performance]
14. Prove Merkle binding at a fixed leaf position by extracting a pair of distinct node inputs with equal hash output when different leaf values reach the same root. For WOTS+C, compare the six libshrincs reductions with the pinned BIP’s hash inputs. Handle distinct valid encodings and equal encodings of distinct inputs as separate cases. State each reduction’s hash assumption and oracle restrictions.
15. Connect the typed reductions to the byte-level ADRS and message framing used in both branches. Add default-build checks for the public theorem types and their axiom dependencies.

**Completed.** The cached bounds agree with all four constants in the pinned BIP. The default build checks the proofs and their axiom dependencies, and the independent Python comparison exercises cold and cached counts on both paths.

### Phase 6 — Establish probabilistic security bounds (complete)

16. Specify the SHA-256 idealization and adversary access. Define a strong-unforgeability game over the shared public key that records signed context/message/signature triples, models fresh stateful reservations, and allows stateless queries. State exactly which queries and verification work count toward each budget.
17. Bound stateful grinding failure for the bounded search under the chosen model. Keep that probability separate from the deterministic successful-signature theorem and from the forgery bound.
18. Combine the component reductions into a mixed-path SUF-CMA bound. Derive stateful-only, stateless-only and mixed-use statements with explicit signing and hash-query budgets. Record the adversary model before interpreting any result as bits of security.

**Completed.** The default build checks the mixed and single-signing-path bounds, the fixed-index reduction, the grinding estimate and the headline theorems’ axiom dependencies. The hash advantages in the forgery bound remain explicit parameters.

### Follow-up — Adaptive grinding failure (complete)

19. Extend the one-search exhaustion estimate to partially exposed counters and repeated, adaptively selected searches. Tie the counter partition to the BIP loop, prove the exact conditional count and the multi-search bound, and check a numerical budget in Lean. [Proof](Proofs/AdaptiveGrinding.lean)

### Follow-up — Shared SHA-256 oracle and concrete query bounds

20. **Meter all four roles.** Key generation, signing, direct queries and final verification share one byte-indexed SHA oracle. HMAC, PRF calls, grinding counters and tree construction go through that interface. The sampler spends one independent 256-bit draw per distinct input. The ledger charges every invocation, including cache hits. Instantiating the oracle with SHA-256 recovers the original game’s transcript, final candidate and verification result. The verifier’s ledger charge equals the Phase 5 cold count on every byte input. For a concrete adversary with no host callbacks, the closed instruction machine bounds public advice, instructions and register width, and sends every SHA instruction to the shared oracle. [Oracle algorithms](Scheme/Oracle.lean) · [Closed machine](Model/BudgetedAdversary.lean) · [Game refinement](Proofs/AuditedGame.lean) · [Cost identity](Proofs/AuditCost.lean)
21. **Count targets and collisions.** For at most $Q$ fresh draws, hitting one of $T$ targets announced before a draw costs at most $QT/2^{128}$ in the ideal experiment. A pair of distinct inputs with equal 128-bit prefixes costs at most $Q^2/2^{128}$. The latter applies in either query order. The verifier exposes at most $T=2+9216(q_{SF}+q_{SL})$ target occurrences, including the two public roots. [Fresh-target game](Proofs/FreshTargets.lean) · [Sampled collision game](Proofs/SampledOracle.lean) · [Target count](Proofs/OpeningSources.lean)
22. **Reduce both kinds of WOTS endpoints.** For changed presentations at one WOTS key, equal ordered endpoints give an addressed step collision or an input to the step immediately preceding a logged chain value. WOTS+C uses its equal-sum digits. WOTS-TW uses the three checksum nibbles from the Python encoding. The reduction locates the relevant raw input in the recorded walks. [Endpoint alternatives](Proofs/EndpointSecurity.lean) · [Queried inputs](Proofs/ChainQueries.lean)
23. **Reduce stateful digest reuse.** A different context, message, randomizer or counter that produces a logged word at the same position yields two distinct serialized inputs with equal SHA prefixes. Lean locates these inputs among the two descriptors’ inner message hash, outer message hash and grinding calls. This argument includes words selected by a successful grinding loop. [Byte-level proof](Proofs/DigestReuse.lean) · [Logged-word provenance](Proofs/OpeningSources.lean)
24. **Count stateless FORS coverage.** At a fixed history, let $c_{s,j}$ count distinct local indices disclosed for tree $j$ at site $s$. A fresh uniform digest selects ten covered leaves with probability $2^{-175}\sum_s\prod_{j=0}^{9} c_{s,j}$. Lean proves this count over all 32-byte digests, including the 81 discarded bits. For adaptive queries, full coverage entails a match on the site and first leaf, or an inner SHA collision if the same outer input was reused. The site and first leaf select 58 bits, giving a conservative $Q^2/2^{58}$ comparison that includes prequeries. [Coverage witnesses](Proofs/ForestCoverage.lean) · [Digest counts](Proofs/DigestSpace.lean)
25. **Compose the mixed bound.** Every successful fresh forgery either exceeds a declared work cap or supplies a queried SHA prefix collision, a queried FORS projection collision, or an eligible preimage of a public target. The preimage alternative covers the input immediately before a logged WOTS disclosure and a previously unlogged verifier gate input. Lean checks the reduction, the query counts and a numerical budget. [Raw-input reduction](Proofs/PrimitiveReduction.lean) · [Conditional bound and example](Proofs/ConcreteBound.lean) · [Default-build checks](Tests/Phase7.lean)

#### Reading the numerical result

Write $K$ and $S$ for the challenger’s key-generation and signing compression caps. The adversarial cap $q_H$ includes direct calls and final verification. The public reduction can replay the candidate and all issued openings in at most $134659(1+q_{SF}+q_{SL})$ additional raw queries. A conservative total is $Q=q_H+K+S+134659(1+q_{SF}+q_{SL})$. On admitted runs the proof bounds every raw input occurrence in the archive by this total, so it also covers the number of distinct queries. [Budget proof](Proofs/ConcreteBound.lean)

For positive sample count, dividing `Concrete.mixed_bound` by its denominator gives

$$
\Pr[\mathrm{forge}] \le \Pr[\mathrm{overflow}]
 + \frac{QT+Q^2}{2^{128}} + \frac{Q^2}{2^{58}}
 + \frac{e_{\rm pre}+e_{128}+e_{58}}{2^{128}}.
$$

The two collision excesses compare events on the real, adaptively selected SHA inputs with the corresponding events on an independent digest tape. The preimage excess prices recovery of the unique observed input producing an exposed target. Such an input may already have been hashed privately during key generation or signing. Independent hidden operands with equality-only guesses satisfy the $QT/2^{128}$ benchmark. Applying it to the BIP’s correlated secret chain values and its signing disclosures requires the explicit preimage assumption. A computational interpretation of these excesses also requires accounting for SHA computations performed inside arbitrary adversary callbacks. [Primitive assumptions](Proofs/ConcreteBound.lean) · [Hidden-operand benchmark](Proofs/HiddenGuesses.lean)

With one signing attempt per path, $q_H=2^{16}$, $K=2^{21}$ and $S=2^{23}$, Lean obtains $Q=10{,}955{,}273$ and $T=18{,}434$. The three ideal terms total about $0.0004164$, strictly below $2^{-11}$. The FORS birthday estimate dominates this example. Overflow and the three real-world excesses remain additive. The example gives no measured security level for concrete SHA-256. [Checked example](Proofs/ConcreteBound.lean)

### Phase 9 — Hidden queries, adaptive FORS and Bitcoin integration

26. Bound the first hidden query on joint samples, account for the actual disclosure schedule and charge admitted opportunities against each Bitcoin profile's work cap. [Budget theorem](Statements/HiddenBudget.lean)
27. Count multi-donor FORS masks for adaptive stateless quotas and check fourteen depth-eight layout and usage combinations. [Bitcoin profile certificates](Statements/BitcoinProfiles.lean)
28. Connect the proved byte verdict and stateful signing result to the native executable. Check counter reservations across overlapping clients, lost acknowledgements, signer failure and software TPM restart. [Wallet proofs](Proofs/BitcoinWallet.lean) · [Counter integration](Integration/tpm_wallet.py)
29. Model multiple signing keys with a shared hash, extend the adversary to coherent queries, and bound the joint probability by marked-key experiments with measured query addresses. [Classical refinement](Model/MultiKeyClassical.lean) · [Quantum finite-tape theorem](Statements/QuantumTapes.lean)


[bip]: https://github.com/SHRINCS/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md
[python]: https://github.com/SHRINCS/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX/impl/shrincs.py
[keys]: https://github.com/SHRINCS/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md#shrincs-keys
[verify]: https://github.com/SHRINCS/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md#shrincs_verify
[fxmss]: https://github.com/SHRINCS/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md#fxmss
[fallibility]: https://github.com/SHRINCS/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md#on-signing-fallibility
[adrs]: https://github.com/SHRINCS/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md#adrs
[performance]: https://github.com/SHRINCS/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md#performance
[state]: https://github.com/SHRINCS/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX/docs/state.md
[formal]: https://github.com/ethereum/lean-sphincs/blob/28e21de4740a7028094fc8ceb29faa6fbd8fcdd3/formal/README.md
[code]: https://github.com/ethereum/lean-sphincs/blob/28e21de4740a7028094fc8ceb29faa6fbd8fcdd3/formal/Proof/Scheme/Code.lean
[recovery]: https://github.com/ethereum/lean-sphincs/blob/28e21de4740a7028094fc8ceb29faa6fbd8fcdd3/formal/Proof/Scheme/Recovery.lean
[bytes]: https://github.com/ethereum/lean-sphincs/blob/28e21de4740a7028094fc8ceb29faa6fbd8fcdd3/formal/Proof/Scheme/Bytes.lean
[twin]: https://github.com/ethereum/lean-sphincs/blob/28e21de4740a7028094fc8ceb29faa6fbd8fcdd3/formal/Proof/Spec/Twin.lean
[counted]: https://github.com/ethereum/lean-sphincs/blob/28e21de4740a7028094fc8ceb29faa6fbd8fcdd3/formal/Proof/Spec/Counted.lean
[security]: https://github.com/ethereum/lean-sphincs/blob/28e21de4740a7028094fc8ceb29faa6fbd8fcdd3/formal/Statements/Security.lean
[rocq-theorem]: https://github.com/SHRINCS/libshrincs/blob/e33b4a62a686330f68b043e1c75ff70deeb8db71/proof/theorem.v#L32-L87
[rocq-games]: https://github.com/SHRINCS/libshrincs/blob/e33b4a62a686330f68b043e1c75ff70deeb8db71/proof/games.v
[rocq-spec]: https://github.com/SHRINCS/libshrincs/blob/e33b4a62a686330f68b043e1c75ff70deeb8db71/proof/spec.v#L168-L171
[rocq-kat]: https://github.com/SHRINCS/libshrincs/blob/e33b4a62a686330f68b043e1c75ff70deeb8db71/test/spec/vectors/wots_c.kat
[bip-grind]: https://github.com/SHRINCS/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md#h_grind
