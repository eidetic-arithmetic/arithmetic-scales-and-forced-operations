> **Correction (27 December):** [Normalized operational theorem and scope corrections](../operational-correction/README.md). Earlier 65 axiom-query count remains historical; the unnormalized randomized operational interpretation was not proved and is false. The parameterized quartic summand is not F_a−F_0; it vanishes on dh=0, which contains the Hessian kernel.

# Eidetic bridge theorems A–E and Wave-1 algebraic cores · Wave 2
Jason Gray and Nick Etz · 27 December 2026 · Formal proof engineering assisted by Gemini.

The [first edition](../README.md) contains Bridge A–D, 34 source-reported axiom-audited declarations. This second edition contains the complete eight-file Lean import closure with 65 printed axiom reports, including Bridge E and algebraic cores of four additional mathematical directions.

- [Bridge E](BridgeE.lean): exact quartic coefficient planting and vanishing through order three, order-four vanishing on the stated kernel direction, Pell-ray expansion, the two rank-one inequality splits under nonnegative threshold, and general finite-set Chebyshev-radius selector bounds (strict inequalities, not necessarily attainment at equality).
- [Wave-1 mathematics](Wave1Theorems.lean): universal bordered-Hessian determinant and tangent Gram identities for cubic forms; the range/coinvariant identity given the tame relation, unit factorization and units; determinant seam identity for invertible input matrices and nonzero residual if determinants differ; finite real-matrix constrained Schur completion and conditional negative-direction witness.
- [Axiom inventory](AuditAxioms.lean): all 65 explicitly named declarations, including the earlier cover, four-site gauge, variance and Grassmannian results.

**Important scope.** Multiplication by polarization uses three square evaluations; the Lean result does not enforce those evaluations with a single quadratic guard or settle undecidability of arbitrary bare cubics. The ordered scalar rank-one splitting is for a squared linear form versus a nonnegative squared threshold. The cubic algebraic identity does not decide the U3 benchmark or prove integer-point stopping. The finite matrix Schur witness requires the stated reduced negative direction and does not establish its existence in the physical M-theory state. The commutator result assumes the unit/factorization hypotheses, not the full analytic Langlands comparison. The determinant seam identity is not a Furstenberg/SU(3) theorem by itself.

Original research checkpoint `25a3f070aa7c9f5b384978ae4722ac880dd2fc30`, online Math main snapshot `bcfc1de5f90f37d6014ea55b4216c84343925877`. The source verification report attests Lean 4.36.0 / Mathlib v4.36.0 compilation and independent leanchecker replay of seven libraries, zero sorry, zero custom axioms, 65 printed axiom reports. This publication checks exact byte identities, local/Mathlib import closure and explicit audit statements, not a new kernel replay. No historical priority or downstream proof claim.

## Reproduction
Install elan, then run in this directory:

```bash
lake update
lake exe cache get
bash verify.sh
```

Mathlib pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Portable recipe adapted from shared workspace. The previous edition remains available; no private campaign report or finder software is exported.

| File | Exact source Git blob |
| --- | --- |
| BridgeE.lean | `f132bdc11516346d0fe94870ba3279e2290ffa9f` |
| Wave1Theorems.lean | `90cb44c4d8787c13a5ce1f305107ed160dc844b4` |
| BridgeTheorems.lean | `cbb4cbfc957b1f1169d62c97573b742b66fcd2d1` |
| AuditAxioms.lean | `b161ee2be9aa87d516c316c21f01023429acd2c2` |
| BridgeA.lean | `46a49c5ae1ed623c3c008df7396c8df1073af753` |
| BridgeB.lean | `5494af354242eb91c41224c50cc840a32447716b` |
| BridgeC.lean | `97a03965f84d639e0f57189571baba5064359178` |
| BridgeD.lean | `5aacba5984b130f7a5636568c7a57facb2c5e125` |
| Source README (not exported) | `4f06f736023f0765a2a1a52a1e148309fc4842f6` |
| Source shared-workspace verifier (not exported) | `00e7630bf66304924a2f421c4cfb0b5c32945b79` |
