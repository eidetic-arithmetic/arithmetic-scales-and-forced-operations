> **Correction (27 December):** [Normalized operational theorem and new exact Lean source](operational-correction/README.md). Historical 34/65 totals are selected axiom queries, not certification of all operational prose. Merely nonzero separation probability is insufficient to identify fractional cost; use the corrected confidence-normalized statement.

# Eidetic bridge theorems A–D · Lean source edition

Jason Gray and Nick Etz · 27 December 2026 · Formal proof engineering assisted by Gemini.

This dated supplement publishes all six original Lean source files for the four general-purpose mathematical bridge theorems, including the umbrella and axiom audit. No broader private treatise or research infrastructure is exported.

- **A:** minimal defeating-family cardinality, attaining simplex, exact Fano plane integral and fractional covers.
- **B:** the four-site gauge kernel, its exact orthogonal complement and ordered/unordered Parseval-Schur identity for symmetric, zero-diagonal matrices over any strictly ordered field and every n ≥ 4; the exact n=4 factor and coupled Schur-complement instability.
- **C:** agreement variance collapse and equality on the support; exact five-cycle tensor-square cover of eight under the stated cover definition, not the Shannon-capacity theorem for arbitrary graphs.
- **D:** asymmetric Grassmannian handover triangle inequality for arbitrary unequal dimensions, loop cost, and explicit strict-loop example.

The original 27 December report attests a complete Lean 4.36.0 / Mathlib v4.36.0 build and independent leanchecker replay, zero sorry, zero warnings, and 34 standard-axiom reports. The exact axiom-check file contains 34 `#print axioms` commands. This export checks exact source identity and closed imports (Mathlib and local files); it does not itself repeat that kernel build. It does not certify the downstream Stahl, gravity, Langlands, or Shannon applications, nor make a historical-priority claim.

## Reproduce

Install Lean via elan, then in this directory run:

```bash
lake update
lake exe cache get
bash verify.sh
```

The toolchain is pinned to Lean v4.36.0, Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The script is a standalone adaptation of the source's shared-workspace verification recipe; the original files remain unchanged. No fresh build was attempted in this environment, which lacks Lean.

## Source provenance

Math main snapshot `b71a940e35119edcd0ad578a45dc7c83e4923d1b`; original formalization checkpoint `e17a39ac8d2af05ab2dbef89682275dc1873fec7`. Source README blob `2eadd3f24c0cf97eb8d81325131f1c9dc4c5313d`; source shared-workspace verifier blob `62bcd13d44f4eef06f2a2fdea5ff939f4f102b74`. Every published Lean file is an exact copy.

| File | Git blob (source and public) |
| --- | --- |
| AuditAxioms.lean | `6013a7ebd1cb7fd9564356ec56a628a309b21868` |
| BridgeA.lean | `46a49c5ae1ed623c3c008df7396c8df1073af753` |
| BridgeB.lean | `5494af354242eb91c41224c50cc840a32447716b` |
| BridgeC.lean | `97a03965f84d639e0f57189571baba5064359178` |
| BridgeD.lean | `5aacba5984b130f7a5636568c7a57facb2c5e125` |
| BridgeTheorems.lean | `7f0f3120fdca43af64e6b20c6bc362b0cb74e4b2` |


## Wave 2 update (27 December 2026)

[Complete A–E + algebraic-core edition](wave-2/README.md): 65 source-reported axiom-audited declarations. Original edition above is unchanged; see precise hypothesis/verification boundaries in the second edition.

## Expanded formalization (27 December 2026)

[250-declaration source edition with 143 explicit axiom queries](wave-3-formalization/README.md). Includes 101 new declarations; source-reported kernel replay, exact public source identities. Earlier editions preserved.
