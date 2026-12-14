# lean-shrincs

Formal verification of **BIP SHRINCS** (hybrid stateful/stateless hash-based signatures for Bitcoin) in **Lean 4**, pinned to the BIP draft and normative Python reference at `7bfbd44` ([BIP PR #2407](https://github.com/bitcoin/bips/pull/2407) · [SHRINCS paper](https://eprint.iacr.org/2025/2203)).

## Overview Stats

| Metric | Value |
|---|---|
| Toolchain | Lean `4.36.0` (core Lean 4, zero Mathlib dependency) |
| Lean source files | `395` `.lean` modules |
| Lines of Lean code | `~86,400` LOC |
| Proved theorems & lemmas | `3,220+` |
| Proof hygiene | `0` `sorry` · `0` custom `axiom` (audited against `{propext, Quot.sound, Classical.choice}`) |
| Checked Bitcoin profile arithmetic | `14` depth-8 UXMSS & BXMSS usage profiles |
| Build & audit | `789` Lake jobs (`warningAsError = true` on `Checks`) |

---

## Formally Verified

- **Complete byte-level specification & hybrid correctness** — Executable Lean 4 spec covering key generation (`keygen`), key validation (`importKey`), stateful FXMSS (UXMSS & BXMSS) with WOTS+C, stateless SLH-DSA (FORS + 5-layer XMSS with WOTS-TW), cross-path root framing, and combined dispatch (`sign` / `verify`). Every successful signature from a generated or imported key verifies ([Proofs/Hybrid.lean](Proofs/Hybrid.lean), [Proofs/StatefulCorrectness.lean](Proofs/StatefulCorrectness.lean), [Proofs/Stateless.lean](Proofs/Stateless.lean)).
- **Bidirectional signature codec** — Exact round-trip proofs (`decode_encode`, `encode_decode`) for both stateful (548–4,619 B) and stateless (5,777 B) wire formats, including leading-zero fixed-width fields and malformed-input rejection ([Proofs/SignatureCodec.lean](Proofs/SignatureCodec.lean)).
- **Stateful wallet & TPM adapter model** — Proves strictly distinct physical leaf reservations across crash, restart, and state-loss events (`Wallet.reserved_leaves_nodup`), including boundary counter sealing, plus refinement for the monotonic-counter TPM wallet adapter ([Proofs/Wallet.lean](Proofs/Wallet.lean), [Proofs/BitcoinWallet.lean](Proofs/BitcoinWallet.lean)).
- **Exact verification cost bounds & seed midstate** — Counted verifier matches the byte verifier (`erase_cost`) and proves the BIP's exact cached and cold SHA-256 compression ranges (stateful: 255–509 cached / 498–1,006 cold; stateless: 467–2,792 cached / 883–5,533 cold for 32-byte messages), exact 240 WOTS+C chain steps, zero-cost structural rejection, and SHA-256 seed-midstate resumption ([Statements/VerificationCost.lean](Statements/VerificationCost.lean), [Proofs/WotsC.lean](Proofs/WotsC.lean), [Proofs/SeedMidstate.lean](Proofs/SeedMidstate.lean)).
- **Hash-input binding & address domain separation** — Concrete collision/preimage witness extraction for FXMSS, XMSS, FORS, and WOTS+C/WOTS-TW openings, plus address injectivity and cross-path disjointness ([Statements/Binding.lean](Statements/Binding.lean), [Proofs/Address.lean](Proofs/Address.lean), [Proofs/WotsBinding.lean](Proofs/WotsBinding.lean)).
- **WOTS+C grinding failure bounds** — Proves exact valid-word count and fresh-output exhaustion probability `< 2^-1450`, plus adaptive multi-search failure `< 2^-1396` under up to `1,024` exposed counters per search and `2^32` searches ([Proofs/GrindingFailure.lean](Proofs/GrindingFailure.lean), [Proofs/AdaptiveGrinding.lean](Proofs/AdaptiveGrinding.lean)).
- **Actual-run provenance, disclosure DAG & alias classification** — Byte-level provenance for keygen (292,368 UXMSS / 419,326 BXMSS distinct raw calls) and all adaptive signing segments, acyclic byte DAG, 16-byte source injection, exact stateless replay vs. alias classification, and disclosure schedule monotonicity ([Tests/Phase10.lean](Tests/Phase10.lean), [Proofs/StatelessAliasClassification.lean](Proofs/StatelessAliasClassification.lean), [Proofs/CausalDisclosure.lean](Proofs/CausalDisclosure.lean)).
- **Classical random-oracle (ROM) reduction and 14 profile certificates (Phases 11–12 closed)** — Proves the unconditional ideal-oracle adaptive mixed-path SUF-CMA bound `bitcoin_profile_rom_closed` across all 14 depth-8 UXMSS & BXMSS Bitcoin profiles (`jointProfileBits_valid`: 87/87/85/85/84/84/57/57/43/43/31/31/16/16 bits), discharging `rhoReleased`, `rhoFresh`, `PriorPrivateDrawPrefix`, `PriorHitContained`, and stateless/stateful publication exclusion ([Statements/ProfileFinal.lean](Statements/ProfileFinal.lean), [Proofs/PriorHitMass.lean](Proofs/PriorHitMass.lean), [Proofs/PriorHitNotReleasedAll.lean](Proofs/PriorHitNotReleasedAll.lean), [Tests/Phase11.lean](Tests/Phase11.lean), [Tests/Phase12.lean](Tests/Phase12.lean)), modulo only the explicit `SHAComparison` assumption.
- **Python verifier refinement & native CLI interop** — Universal equivalence of the source-shaped Python `base_2b` loop and hand-translated Python verifier with the Lean spec, backed by differential CLI checks against the pinned BIP Python reference ([Proofs/PythonVerifier.lean](Proofs/PythonVerifier.lean), [Scheme/PythonBase2b.lean](Scheme/PythonBase2b.lean), [Integration/Bitcoin.lean](Integration/Bitcoin.lean)).
- **Quantum search components** — Coherent shared-oracle hybrid lemmas, `2^-70` eight-key hidden-input search certificate, and `2^-92` public-key-aware single-draw UXMSS search bound ([Statements/QuantumHiddenSearch.lean](Statements/QuantumHiddenSearch.lean), [Proofs/QuantumUxDraw.lean](Proofs/QuantumUxDraw.lean)).

---

## Out of Scope / Explicit Trust Boundaries

- **Concrete SHA-256 cryptographic assumption (`SHAComparison`)** — The classical security theorems are completely closed in the ideal random-oracle model (`bitcoin_profile_rom_closed`); transferring from the ideal random oracle to concrete SHA-256 remains an explicit distinguishing assumption.
- **Full adaptive multi-key QROM forgery reduction** — Quantum proofs cover component search bounds (`2^-70` / `2^-92`), not a full adaptive multi-key post-quantum forgery theorem.
- **Formal CPython execution semantics** — Verifier refinement covers the hand-translated verifier and source-shaped `base_2b` loop plus differential tests, not a formal semantics of CPython itself.
- **Production C/Rust & SHA-256 implementation refinement** — Vendored Lean SHA-256 is checked against known-answer tests, not FIPS-level C/assembly verification (unlike `libshrincs`'s narrower VST proof for a single WOTS+C leaf).
- **Hardware, OS, and Bitcoin consensus layer** — TPM hardware provisioning, rollback/cloning resistance, OS/runtime, side channels, Bitcoin Script execution, and transaction sighash construction lie outside the Lean model.
- **Deeper layouts & larger budgets** — Numerical profile certificates cover depth-8 UXMSS/BXMSS at the 65,536 cold-compression budget; deeper trees or higher budgets require additional profile certificates.

---

## Build & Reproduce

```sh
# Full verification build and axiom audit (Lean 4.36.0)
lake build

# Native CLI binary
lake build bitcoinShrincs
lake exe bitcoinShrincs keygen entropy.bin layout.bin > sk.bin
lake exe bitcoinShrincs import-key sk.bin > pk.bin

# Optional differential checks against a local checkout of the pinned BIP repo
python3 scripts/check_bitcoin_wallet.py --bips /path/to/bips
python3 scripts/check_costs.py --bips /path/to/bips
```

See [COVERAGE_TRACKER.md](COVERAGE_TRACKER.md) for detailed module-by-module proof status, [lakefile.toml](lakefile.toml) for audited check targets, and [LICENSE](LICENSE) (MIT).

The pinned `SHRINCS/bips` PR #2407 commit `7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de` has `bip-XXXX/impl/shrincs.py` and `bip-XXXX/docs/state.md` byte-identical to `SHRINCS/shrincs-bip` at `4a01ad55578d83931ffa4b29f6a8931691725a12` (`shrincs.review` `baseline/R1`).

The [E-SHRINCS reuse note](ETHEREUM_REUSE.md) maps the Ethereum rolling-key proposal to the Bitcoin proof work and lists the additional account-lifecycle obligations for a separate Ethereum formalization.
