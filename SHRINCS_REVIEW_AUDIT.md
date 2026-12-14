# Audit Cross-Reference: `shrincs.review` Findings vs. `lean-SHRINCS`

Offline read-only cross-audit of submitted findings from [`shrincsnet/shrincs.review`](https://github.com/shrincsnet/shrincs.review) (`1,383` total merged findings snapshot as of `2026-12-14`: `0` critical, `2` high, `322` medium, `604` low, `455` informational) against `bitccoli/lean-SHRINCS` (Lean `4.36.0`, `404` modules, `90,905` LOC, `3,387` theorems/lemmas, `0` `sorry`, `0` custom axioms, `807` Lake jobs including `Tests/Phase13.lean`).

**Target coverage of this report:**
- **All `2` `high` findings** in `shrincs.review` (`FND-003585`, `FND-018344`).
- **All `54` `medium` findings** targeting the BIP specification (`PIN-R*-bip*`), the Security Analysis PDF (`PIN-R*-sa`), the upstream Lean 4 formalizations (`PIN-R*-sa-lean-1`, `PIN-R*-sa-lean-2`), or Rocq/C (`PIN-R*-libshrincs`). *(The remaining `268` medium findings target third-party C/Rust/MPC/Bitcoin-node/wallet/Simplicity codebases.)*
- **3 notable `low`/`informational` findings** (`FND-000004`, `FND-000853`, `FND-002809`) that directly intersect `lean-SHRINCS` proofs and assumptions.

---

## Executive Takeaways

1. **`lean-SHRINCS` avoids the formalization defects reported against `PIN-R1-sa-lean-1` and `PIN-R1-sa-lean-2`:**
   - `FND-004661`, `FND-005118`, `FND-005994`, `FND-018244`, and `FND-023166` document shortcuts in `sa-lean-1` (patched `H_grind` oracle without uniform-tape reduction, abstract-tuple `H_msg^sf`, `encL` collisions above `MB`, static per-stage query splits, and cost-0 `liftProb` hiding `269,823` keygen calls). `FND-004271`, `FND-005123`, and `FND-006720` document unlinked layers and missing framing hypotheses in `sa-lean-2`.
   - `lean-SHRINCS` evaluates SHA-256 over serialized `Bytes` on a single uniform ideal tape, checks exact SHA-256 block budgets (`within`, `b.hash <= 65536`), and couples the adaptive game without `patchG` or static-stage forger splits (`Statements/ProfileFinal.lean`).

2. **`lean-SHRINCS` does not inherit the normative/math discrepancies flagged in `SHRINCS-Security-Analysis.pdf` (`PIN-R1-sa`):**
   - `FND-017745` (`0^4` 112-byte `H_grind` vs. R1 `zeros(8)` 116-byte), `FND-022787` (unbounded anchors / missing `depth <= 64` / `ctr` overflow), and `FND-024378` (WOTS chain index stuck at `0`) are all verified correctly in `lean-SHRINCS` (`Scheme/StatefulHash.lean`, `Scheme/Fxmss.lean`, `Model/Wallet.lean`, `Proofs/Address.lean`).
   - Classical random-oracle bounds in `lean-SHRINCS` count actual SHA-256 calls and tape fibers directly (`bitcoin_profile_rom_closed`), bypassing the PDF's classical/reprogramming gaps (`FND-017742`, `FND-022785`, `FND-022786`, `FND-023387`, `FND-023390`, `FND-024148`, `FND-024376`).

3. **Independent confirmation of edge cases & implementation bugs:**
   - `FND-000853` (`zeros(16)` public-seed overlap with padded-seed prefixes) matches `lean-SHRINCS`'s independent exclusion of `badSeedNodes` (`5 * 2^128` in `Proofs/BadSeedMass.lean`).
   - `FND-005913` (`log2(N)`-bit counter lacking an exhaustion sentinel), `FND-005955` (sign-then-store race), `FND-004272` (`base_2b` zero-padding), `FND-013263` (`0xFF` 5,777 B stateless indicator), `FND-020176` (`0xFF`-padded 64 B HMAC key), and `FND-002809` (WOTS+C skipped `sum == 240` check) are directly confirmed by `lean-SHRINCS`'s wallet, codec, and binding invariants.

4. **Explicit scope boundaries surfaced by `shrincs.review`:**
   - **SUF-CMA vs. Malicious-Key BUFF (`FND-000020`, `FND-002215`):** `bitcoin_profile_rom_closed` and `bitcoin_multikey_rom_closed` prove unforgeability under honest `generateKey`; they do **not** claim malicious-signer message-bound signatures (BUFF). `Proofs/RogueMbs.lean` and `Statements/Binding.lean` now formalize both explicit rogue-signer equivocation witnesses and the exact `< 1/64` WOTS+C constant-sum density behind `~2^64` (stateless) / `~2^67` (stateful) MBS cost.
   - **Manual `sf_root = zeros(16)` (`FND-000853`), hypertree pruning (`FND-000443`), and cross-key seed reuse (`FND-000004`, `FND-000018`):** `Statements/StatelessZeroSfRoot.lean` and `Proofs/ZeroSfKeyOnly.lean` now formalize `sf_root = 0^16` (`zeroSf_zero_query_rom_closed` unconditionally for `0` signing queries; `zeroSf_statelessOnly_of_stateless_branch` for `1` stateless signature parameterized by `statelessBound`), and `Statements/MultiKeyProfile.lean` lifts honest independent-key security to `users` keys (`bitcoin_multikey_rom_closed`). Pruned `sl_root` surrogates and deterministic cross-key `pk_seed` reuse sit outside the current model.
   - **Full QROM (`FND-000014`, `FND-017735`, `FND-022745`, `FND-022919`) and surrounding runtime/consensus layers (`MPC`, hardware faults, C/Rust/CompCert, Taproot scripts beyond `0xc2` `CHECKSIGMUX` rules):** Explicitly outside the classical ROM theorem (`Model/Checksigmux.lean` and `Proofs/Checksigmux.lean` now cover the `0xc2` `CHECKSIGMUX` opcode rules directly).

---

## Complete Mapping Table (`FND-*` ↔ `lean-SHRINCS`)

### A. Formal Verification Pins (`PIN-R1-sa-lean-1`, `PIN-R1-sa-lean-2`, `PIN-R1-libshrincs`)

| Finding | Sev / Type | Reviews | Claim Summary | `lean-SHRINCS` Status | Module / Theorem |
|---|---|---|---|---|---|
| `FND-004661` | med / `discrepancy` | 4 `valid-narrower` | `sa-lean-1` `gameA` patches `H_grind`, abstracts `H_msg^sf` tuples, collides `>MB` | **Avoided** (raw `Bytes` + unpatched tape + `boundMessage`) | `Model/OracleGame.lean`, `Statements/Binding.lean` (`frame_injective`, `message_binding`), `Proofs/AdaptiveGrinding.lean` |
| `FND-005118` | med / `discrepancy` | 2 `valid-narrower`, 3 `invalid` | `sa-lean-1` `Undetectability` fixes static `(q1, q2)` splits, adds `AddGroup M` | **Avoided** (adaptive query budget `within`, no static stage split) | `Statements/ProfileFinal.lean` (`bitcoin_profile_rom_closed`) |
| `FND-005994` | med / `discrepancy` | 2 `valid`, 2 `valid-narrower` | `sa-lean-1` quantum reprogramming fixes static stage counts, unlinked to Table 5 | **Out of Scope** (classical ROM closed; only component QROM search in Lean) | `Statements/QuantumHiddenSearch.lean`, `Proofs/QuantumUxDraw.lean` |
| `FND-018244` | med / `math` | 1 `valid`, 1 `valid-narrower` | `sa-lean-1` `liftProb` runs `slKeygen` at cost `0`, dropping `269,823` calls | **Avoided** (`Oracle.generateKey` executed with explicit `bxKeygenDraws` & tape) | `Proofs/KeygenAddresses.lean`, `Statements/ProfileFinal.lean` |
| `FND-023166` | med / `discrepancy` | 1 `valid`, 2 `valid-narrower` | `sa-lean-1` `IdealForgerA`/`G` enforce static worst-case query splits | **Avoided** (single adaptive machine `Machine.adversary` bounded by `b.hash`) | `Statements/ProfileFinal.lean` |
| `FND-004271` | med / `discrepancy` | 2 `valid`, 2 `valid-narrower`, 2 `dup` | Reprogramming note Cor. 5 `\|X_2\| >= st` error masked by missing Lean layer | **Avoided** (direct coordinate resampling & fiber counting, not Reprogramming Note Cor. 5) | `Proofs/PriorDrawFiber.lean`, `Proofs/PriorDrawGoodFiber.lean` |
| `FND-005123` | med / `discrepancy` | 4 `invalid` | `sa-lean-2` signature reductions claimed to omit `pad != m` | **N/A** (uses concrete `boundMessage` / raw framing instead) | `Scheme/StatefulHash.lean` (`boundMessage`) |
| `FND-006720` | med / `discrepancy` | 3 `valid-narrower` | `sa-lean-2` `LAdv`/`Fact 1`/`Sets` diverge from Reprogramming Note PDF | **Avoided** (independent concrete-trace coupling via `SeedInteractCoupling`) | `Proofs/SeedInteractCoupling.lean`, `Proofs/PriorDrawChunk.lean` |
| `FND-008302` | med / `discrepancy` | 1 `valid`, 2 `valid-narrower` | `libshrincs` default `dune` builds `lib/gcc` instead of CompCert `lib/ccomp` | **Out of Scope** (C/CompCert refinement not claimed; targets BIP Python spec) | `README.md` (explicit scope boundary) |
| `FND-009288` | med / `discrepancy` | 2 `valid`, 1 `valid-narrower`, 1 `dup`, 1 `no-rep` | `libshrincs` `-O2` compiles `shrincs_memset` to `libc memset` | **Out of Scope** (C implementation / side-channel zeroing) | `README.md` (explicit scope boundary) |

---

### B. Security Analysis PDF (`PIN-R*-sa`) vs. BIP (`PIN-R*-bip`)

| Finding | Sev / Type | Reviews | Claim Summary | `lean-SHRINCS` Status | Module / Theorem |
|---|---|---|---|---|---|
| `FND-000014` | med / `discrepancy` | 1 `valid`, 3 `valid-narrower` | `SHRINCS.md` claims 64-bit QROM security vs. pinned `~58`-bit / `2^-44` bounds | **Scope Clarified** (classical ROM proved; full multi-key QROM outside scope) | `Statements/ProfileFinal.lean`, `Statements/QuantumHiddenSearch.lean` |
| `FND-000020` | med / `sec` | open | Stateful MBS only `~2^67` against malicious signer; no BUFF proof | **Formalized Rogue Cost & Scope** (proves rogue equivocation + `< 1/64` WOTS+C density; honest SUF-CMA only) | `Proofs/RogueMbs.lean` (`rogue_stateful_mbs_of_grind_equal`, `wotsValidNodeCount_exact`, `domain_wotsValid_density`), `Statements/ProfileFinal.lean` |
| `FND-002215` | med / `sec` | 3 `valid`, 1 `valid-narrower` | Malicious signer breaks stateless MBS with `2^64` (128-bit) layer-3 collision | **Formalized Rogue Witness** (`rogue_stateless_mbs_of_layer3_collision` + layer-3 collision witness) | `Proofs/RogueMbs.lean`, `Statements/Binding.lean` (`stateless_opening`, `xmss_binding`, `StatelessFork`) |
| `FND-000853` | **low** / `math` | reviewed | `sf_root = zeros(16)` breaks `eps_ds` via `paddedSeed` overlap; outside Thm 4.1 | **Formalized (`0`-query closed; `1`-sig conditional)** (`> 91`-bit `0`-query closure; `1`-sig `statelessBound` parameterized) | `Statements/StatelessZeroSfRoot.lean` (`zeroSf_zero_query_rom_closed`, `zeroSf_statelessOnly_of_stateless_branch`), `Proofs/ZeroSfKeyOnly.lean`, `Proofs/BadSeedMass.lean` |
| `FND-017745` | med / `discrepancy` | 2 `valid` | SA PDF defines 112-byte `H_grind` (`0^4`) vs. R1 116-byte `zeros(8)` | **Verified R1 Semantics** (`grindInput` uses `List.replicate 8 0`) | `Scheme/StatefulHash.lean` (`grindInput`) |
| `FND-022787` | med / `discrepancy` | 1 `valid`, 2 `valid-narrower` | SA PDF FXMSS allows `>2^64` anchors, omits `depth <= 64`, overflows `ctr` | **Verified R1 Semantics** (`depth <= 64`, checked `advance`, `|ctx| <= 255`) | `Scheme/Fxmss.lean` (`Layout`), `Model/Wallet.lean` (`advance`), `Scheme/StatefulHash.lean` (`boundMessage`) |
| `FND-024378` | med / `discrepancy` | 2 `valid-narrower` | SA PDF WOTS algorithms leave `chain` address = `0` on `i >= 1` | **Verified R1 Semantics** (`chainHash` encodes `chain` into `addressBytes`) | `Scheme/StatefulHash.lean` (`chainHash`), `Proofs/Address.lean` (`statefulAddress_injective`), `Statements/Binding.lean` (`chainInput_injective`) |
| `FND-017743` | med / `math` | 1 `valid` | SA PDF Remark 4.2 underestimates `+1` domain-separation coincidence | **Avoided** (uses explicit byte-domain disjointness proofs) | `Statements/Binding.lean` (`addressed_domains_disjoint`), `Proofs/StatefulPhaseASeparation.lean` |
| `FND-017742` | med / `math` | open | SA PDF PRF reductions omit `2^61` simulation cost; `t_sim` fails | **Avoided** (ideal-ROM concrete block counting; no PRF simulation hop) | `Statements/ProfileFinal.lean` |
| `FND-023387` | med / `math` | 1 `valid`, 2 `valid-narrower` | SA PDF Claim 4.11 repeats `17,920` top-tree PRF calls per sig | **Avoided** (keygen cache / actual execution semantics coupled directly) | `Proofs/SeedKeygenPairs.lean`, `Proofs/SeedSignInvariant.lean` |
| `FND-023390` | med / `math` | 3 `valid-narrower` | SA PDF Defs 4.15–4.16 break Remark 4.6 wrapper equivalence | **Avoided** (single concrete `Game` semantics) | `Proofs/GameJointCoupling.lean` |
| `FND-024148` | med / `math` | 2 `valid-narrower` | SA PDF Alg. 6 runs `FXMSS.sign` in Stage 2 (`240*L`), breaking Table 5 | **Avoided** (no Stage-1/Stage-2 artificial reduction split) | `Statements/ProfileFinal.lean` |
| `FND-024376` | med / `math` | open | SA PDF Thms 4.2–4.3 leave `(q_h, L, I)` unbound after `max_A` | **Avoided** (fixed `Profiles.limits` / `b.hash <= 65536` quantified upfront) | `Statements/BitcoinProfiles.lean`, `Statements/ProfileFinal.lean` |
| `FND-022785` | med / `math` | 1 `valid`, 2 `valid-narrower` | SA PDF `sm-tcr-excl` rejects cross-tweak collisions; Thm E.1 misstates `p` | **Avoided** (proof does not depend on `sm-tcr-excl`) | `Proofs/JointStopReduction.lean` |
| `FND-022786` | med / `math` | 3 `valid` | SA PDF Thms F.2–F.3 leave `B_1` undefined at `p = 0` / ambiguous `H~` | **Avoided** (explicit finite-tape counting, no undefined `p=0` oracle) | `Proofs/GrindingFailure.lean`, `Proofs/AdaptiveGrinding.lean` |
| `FND-017735` | med / `math` | open | SA PDF Lemma 4.1(ii) leaves QROM `xi_1` unbound after `max_A` | **Out of Scope** (full adaptive QROM outside scope) | `README.md` |
| `FND-022745` | med / `math` | 1 `valid`, 2 `invalid` | SA PDF Claim 6.3 drops factor 2 on `Sigma_sl` in QROM bound | **Out of Scope** (full adaptive QROM outside scope) | `README.md` |
| `FND-022919` | med / `math` | 1 `valid`, 2 `valid-narrower` | SA PDF Lemma C.9 omits stage-2 `q_2` bound on `Th'` in QROM | **Out of Scope** (full adaptive QROM outside scope) | `README.md` |

---

### C. Spec State Management, Key Generation, Grinding & Faults (`PIN-R*-bip*`)

| Finding | Sev / Type | Reviews | Claim Summary | `lean-SHRINCS` Status | Module / Theorem |
|---|---|---|---|---|---|
| `FND-000010` | med / `discrepancy` | 2 `valid` | `docs/state.md` suggests replicated counters that `SHRINCS.md` forbids | **Confirmed Constraint** (model enforces monotonic `.ready` → `.sealed`, no restore) | `Model/Wallet.lean`, `Proofs/Wallet.lean` (`sealed_reservations`, `trace_invariant`) |
| `FND-005913` | med / `sec` | 4 `valid` | `docs/state.md` recommends `log2(N)`-bit counter lacking exhaustion sentinel | **Confirmed Constraint** (`Durable` adds explicit `.sealed` sentinel, requires `N+1` states) | `Model/Wallet.lean` (`Durable`, `advance`) |
| `FND-005955` | med / `discrepancy` | open | `SHRINCS.md` L2992 allows sign-then-store, contradicting L2993 & `docs/state.md` | **Confirmed Constraint** (`Wallet.attempt` strictly commits `reserve` before `signStateful`) | `Model/Wallet.lean` (`attempt`) |
| `FND-003257` | med / `docs` | 2 `valid` | `docs/state.md` lacks rules for PSBT multi-round retries burning counters | **Confirmed Property** (`Wallet` explicitly burns slot on abandoned/failed attempts) | `Model/Wallet.lean` (`attempt`), `Proofs/AttemptedWallet.lean` |
| `FND-000004` | **info** / `docs` | reviewed | One seed under two `sf_structure` shapes shares `sl_root`, `2^40` budget & 32B pk prefix | **Scope Note** (independent multi-key lift assumes fresh 384-bit entropy per key) | `Statements/MultiKeyProfile.lean` (`bitcoin_multikey_rom_closed`) |
| `FND-000018` | med / `ambiguity` | open | No deterministic multi-key backup derivation or `pk_seed` uniqueness rule | **Scope Note** (`bitcoin_multikey_rom_closed` covers independent keys; deterministic backup outside model) | `Statements/MultiKeyProfile.lean`, `Model/Wallet.lean` |
| `FND-000443` | med / `ambiguity` | open | R1 recommends hypertree pruning with no surrogate derivation rule | **Scope Note** (models unpruned full hypertree `sl_root` only) | `Proofs/Stateless.lean` |
| `FND-001619` | med / `sec` | open | Double-computing XMSS roots misses three single-fault stateless grafting paths | **Out of Scope** (hardware computation faults during execution) | `README.md` |
| `FND-002809` | **low** / `sec` | reviewed | Transient fault skipping `sum == 240` check allows WOTS+C forgery | **Confirmed** (`WotsC.recover` enforces `targetSum = 240`; smaller-sum leakage forges) | `Scheme/StatefulHash.lean` (`wotsDigits`), `Statements/VerificationCost.lean` |
| `FND-005942` | med / `sec` | open | `docs/state.md` Offloading omits key-to-leaf binding, domain sep & fixed height | **Out of Scope** (TPM adapter uses monotonic counter, not host offloading) | `Proofs/BitcoinWallet.lean` |
| `FND-005956` | med / `sec` | open | `docs/state.md` authenticated `n`-redundancy omits key binding | **Out of Scope** (beyond `Model/Wallet.lean` monotonic storage model) | `Model/Wallet.lean` |
| `FND-010854` | med / `ambiguity` | open | `docs/state.md` remote-state HMAC fails to bind the SHRINCS key | **Out of Scope** (external persistence protocol) | `Model/Wallet.lean` |
| `FND-013443` | med / `sec` | 4 `valid`, 1 `invalid` | Single-UTXO post-confirmation reuse ignores unsolicited deposits | **Out of Scope** (Bitcoin UTXO/economic layer; wallet model forbids reuse altogether) | `Proofs/Wallet.lean` |

---

### D. Cross-Implementation Divergences & Bitcoin Layer (`PIN-R*-bip*` + External Pins)

| Finding | Sev / Type | Reviews | Claim Summary | `lean-SHRINCS` Status | Module / Theorem |
|---|---|---|---|---|---|
| `FND-004272` | med / `discrepancy` | open | `shrincs-bench` omits `base_2b` zero-padding, rejecting `sf-w32` / `sf-w64` | **Confirmed Spec Rule** (`refill` zero-pads beyond input bytes per Python ref) | `Scheme/PythonBase2b.lean` (`refill`, `readPrefix_full`) |
| `FND-013263` | med / `discrepancy` | 3 `valid` | `flockroot` omits `0xFF` stateless tag (`5,776` vs `5,777 B`) | **Confirmed Spec Rule** (`verify` routes on `255 :: body`, `5,777 B`) | `Proofs/SignatureCodec.lean` (`parse_stateless_written`), `Statements/Binding.lean` (`stateless_opening`) |
| `FND-020176` | med / `sec` | 1 `valid`, 2 `valid-narrower` | `AppliedPQC` `slh_dsa` concats `&[&[u8]]` unframed & 64B `sk_prf` drops `0xFF` | **Confirmed Spec Rule** (`sk_prf` fixed 16B + 48×`0xFF`, `boundMessage` length-framed) | `Scheme/StatefulHash.lean` (`boundMessage`), `Proofs/SeedSwap.lean` |
| `FND-005212` | med / `discrepancy` | 1 `valid`, 1 `valid-narrower` | `shrincs-bench` scripts call removed R1 symbols/paths | **Differential Ref** (tested against `7bfbd44` == `R1` `4a01ad5`) | `scripts/generate_vectors.py`, `Tests/Vectors.lean` |
| `FND-005421` | med / `discrepancy` | 2 `valid-narrower` | `flockroot` `generate_vectors.py` fails on R1 `fxmss_node` args | **Differential Ref** (`7bfbd44` == `R1` `4a01ad5` python ref) | `Tests/StatefulVectors.lean`, `Tests/StatelessVectors.lean` |
| `FND-005764` | med / `discrepancy` | 3 `valid`, 1 `valid-narrower` | `AppliedPQC` KAT script fails on relocated R1 vectors | **Differential Ref** (pinned vectors tested in `Tests/`) | `Tests/Vectors.lean`, `Tests/StatefulVectors.lean` |
| `FND-000005` | med / `ambiguity` | 2 `valid` | No normative `ctx` fixed for `0xc2` CHECKSIGMUX leaf | **Formalized `0xc2` Rule** (`shrincs_ctx_separation` verifies arbitrary `ctx <= 255 B` param) | `Proofs/Checksigmux.lean` (`shrincs_ctx_separation`), `Statements/Binding.lean` (`frame_injective`) |
| `FND-000006` | med / `sec` | 3 `valid` | `0xc2` low sigops cost allows unchecked repeated SHRINCS verification work | **Formalized Cost & Budget** (`shrincs_0xc2_cold_cost`, exact SHA-256 bounds `498–1,006` / `883–5,533`) | `Proofs/Checksigmux.lean`, `Statements/VerificationCost.lean` (`Outcome`) |
| `FND-000009` | med / `docs` | 1 `valid` | `0xc2` under P2TR remains spendable via `secp256k1` key path | **Out of Scope** (Bitcoin Taproot Script layer) | `README.md` |
| `FND-000021` | med / `docs` | open | Sibling `0xc0` Schnorr leaf in script tree allows ECDLP spend | **Out of Scope** (Bitcoin Script layer) | `README.md` |
| `FND-000187` | med / `sec` | 2 `valid` | Node `0xc2` leaf hashes 6,000B elements uncharged | **Out of Scope** (node consensus validation weight) | `README.md` |
| `FND-000801` | med / `impl-bug` | 4 `valid` | SHRINCSNET MCP `wallet_send` fails without reporting spent counters | **Out of Scope** (MCP JS wrapper; matches `Wallet.attempt` slot-burn model) | `Model/Wallet.lean` |
| `FND-001105` | med / `sec` | open | `bdk-dev` P-521 hybrid key signs with zero aux & no fault check | **Out of Scope** (P-521 / ECDSA hybrid wrapper) | `README.md` |
| `FND-002860` | med / `sec` | 2 `valid`, 1 `valid-narrower` | `flockroot` Ligerito profiles reach only ~100-bit classical soundness | **Out of Scope** (Ligerito SNARK prover) | `README.md` |
| `FND-004483` | med / `sec` | open | `SHRINCS-MPC` parties choose chain openings alone; fault leaks 2nd msg | **Out of Scope** (MPC threshold signing protocol) | `README.md` |
| `FND-004694` | med / `sec` | 3 `valid` | `SHRINCS-MPC` sends WOTS+C shares before agreeing on indexes | **Out of Scope** (MPC protocol; `WotsBinding` shows index mismatch allows forgery) | `Proofs/WotsBinding.lean` |
| `FND-003585` | **high** / `impl-bug` | reviewed | `shrincs-rs`/`shrincs-cpp` `wots_grind` thread race lets WOTS+C sign twice | **Out of Scope** (Family B C++/Rust code; confirms multi-sig leaf reuse hazard) | `Proofs/WotsBinding.lean` |
| `FND-018344` | **high** / `sec` | reviewed | `CHECKSIGMUX` reserved flag `0x01` accepts any non-empty sig | **Formalized `0xc2` Rules** (`reserved_flag_checks_succeed`, `defined_flag_requires_verify_and_budget`, `sighash_default_rejected`, `shrincs_fits_0xc2_not_0xc0`) | `Model/Checksigmux.lean`, `Proofs/Checksigmux.lean` |
