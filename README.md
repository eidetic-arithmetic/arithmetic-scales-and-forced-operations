# Making Scale an Arithmetic Coordinate: Moving Lattices, Radical Savings, and Forced Operations

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.** The 27 December 2026 UTC research-draft collections carry a credit-only publication edition; see each collection’s `ATTRIBUTION-EDITION.tsv` and archived original provenance.


This release packages the monograph *Making Scale an Arithmetic Coordinate: Moving Lattices, Radical Savings, and Forced Operations*, its reproducible Python witness suite (`scripts/check_scales.py`), and its standalone Lean 4.36.0 + Mathlib v4.36.0 formalization (`ArithmeticScales`, 45 audited declarations, zero `sorry`, and zero custom axioms).

## Overview and Headline Results

When an approximation problem carries a scale parameter $T$ that only needs to be chosen up to a factor of two, promoting $T$ to a rational coordinate (such as a power of two or an integer modulus) separates its logarithmic height from its prime support. Applying OpenAI's effective truncated Vojta inequality (Theorem A, December 11, 2026 — cited explicitly as **Hypothesis (V)**) to the scales, moving algebraic coefficients, and Grassmannians of short subspaces yields a unified framework linking moving lattices, prime-overlap inverse problems, nonlinear logarithmic canonical heights, sharp hypersurface radical savings, and forced genus-one operations.

### Unconditional Results (classical mathematics only)

- **Single-linear-equation half-depth congruence check and rational reconstruction (Theorem C(1), Lemma 27.1, and Proposition 30.1):** For any smooth homogeneous form $F \in \mathbb{Z}[X_0, \dots, X_n]$ at prime-power depth $p^r$ ($r \ge 2$, $k = \lceil r/2 \rceil$), once the projective class $a \bmod p^k$ of a liftable zero is fixed, the nonlinear congruence $F(z) \equiv 0 \pmod{p^r}$ on unit-pivot lifts $z \equiv z_i a \pmod{p^k}$ is equivalent to a single linear congruence $t(F(a)/p^k) + \nabla F(a) \cdot w \equiv 0 \pmod{p^{r-k}}$, independent of the lift $A$. In the range $2X^2 < p^k$, rational reconstruction from $a \bmod p^k$ recovers the unique primitive candidate of max-norm at most $X$ before checking the linear syndrome.
- **Projective clock realization of the logarithmic canonical height (Theorem B(3) and Theorem 22.1):** For every smooth projective variety $X/\mathbb{Q}$ and simple normal crossings divisor $D = \sum_{j=1}^k D_j$ with rationally defined smooth components, a single projective embedding and a fixed finite menu of diagonal monomial clocks $M_j$ realize $c_G(P, T_P X) = h_{K_X + D}(P) + O(1)$ with $\sum_j \log M_j \ll h_A(P)$ and $\log \operatorname{rad} \prod_j M_j = N^{(1)}_S(D, P)$.
- **Two-report parameter recovery and forced genus-one arithmetic (Theorem E, Theorems 46.1, 47.1, and 48.1, and Corollaries 47.2 and 48.2):** On the smooth plane quartic $x^4 + y^4 - z^4 = w^4$, one generic report $[x : y : z]$ leaves four geometric choices of the elliptic-pencil parameter $t$, whereas two generic reports determine $t$ rationally by a polynomial $\gcd$ of $G_u(T) = (yT + x - z)^4 - T^4(x^4 + y^4 - z^4)$ and recover each fourth root via $w = y + (x - z)/t$, enabling exact elliptic addition (e.g., $[3 : 1 : -1]$ and $[76 : 1203 : 1176]$ add to $[-2061283 : 1584749 : 2219449]$ with $w = -555617$) and full affine matrix composition $(B, R) \circ (A, Q) = (BA, R + BQ)$. On the smooth plane sextic $x^6 + y^6 - z^6 = w^2$, two generic reports recover the diagonal cubic $2tx^3 + (t^2 - 1)y^3 + (t^2 + 1)z^3 = 0$, whose fibre at $t = 2$ is Selmer's cubic $4x^3 + 3y^3 + 5z^3 = 0$ (having no rational point); consequently the generic fibre has period $3$ and no rational origin, and the exact allowable integer rows for parameter-preserving rational operations are those satisfying $\sum_i a_i \equiv 1 \pmod{3}$.

### Conditional Results (assuming Hypothesis (V): OpenAI's December 11, 2026 effective truncated Vojta inequality, Theorem A)

- **Theorem A (Relative gap theorem, uniform exceptional spaces, prime-support multiplicity, and scale diagram; Theorems 4.1, 8.1, 10.2, 12.1, and 13.1; Corollary 8.2):** Across moving bounded-degree algebraic equations and simultaneous real and finite-place scales, gaps exceeding $N + \epsilon L + C(1 + H)$ force the short planes onto finitely many finite-fibre correspondences over the coefficient codes with Plücker heights $O(1 + H)$. Specializations include an effective multi-place Subspace Theorem and uniform Roth bound (noting the overlap with the companion standalone treatment of effective Subspace and uniform Roth theorems), a uniform bound on primitive directions whose nonzero form values use only primes in an arbitrary prescribed set $\mathcal P$ and whose height satisfies $\max(|x|,|y|)\ge (\prod_{p\in\mathcal P}p)^\theta$ for a fixed $\theta>0$, and a computable piecewise linear scale diagram.
- **Theorem B(1)–(2) (Prime-overlap inverse problem and discontinuity at every rational height ratio; Theorems 18.1 and 19.1; Corollary 20.1):** On a common curve $Y/\mathbb{Q}$ with $Y(\mathbb{Q})$ infinite, the complete prime-overlap spectrum is a 2-unit simplex in genus $0$ and rigid in genus $1$; near-equality is classified by finite étale covers. For two primitive readings of $XY(X - Y)$ with limiting height ratio $r > 0$, the minimum joint log radical $W(r)$ satisfies $W(r) = 1 + r$ at every irrational $r > 0$, $W(n/m) \le 1 + n/m - 1/m$ at reduced positive rationals, $W(n) = n$, and $W(1/n) = 1$, making $W$ continuous at precisely the irrational ratios and **discontinuous at every positive rational ratio**.
- **Theorem C(2)–(3) (Sharp constrained hypersurface savings, branch isolation, and exclusion of independent rational composition; Theorems 29.1, 35.1, and 38.3):** On smooth degree-$d$ hypersurfaces ($d > n + 1$) containing a rational $\mathbb{P}^t$ ($n \ge 2t + 1$), the explicit family $F = \sum_{i=0}^t (X_i^{d-1} Y_i + Y_i^d) + \sum_\nu Z_\nu^d$ achieves the sharp constrained radical-saving spectrum $[0, t + 2]$ under $s_W = o(h)$. A uniform selection gap isolates every generic near-optimal witness in its half-depth branch in every dimension $n \ge 2$, and no dominant rational formula genuinely using $s \ge 2$ independent generic optimal inputs can preserve full saving.
- **Theorem D (Full radical savings on smooth plane quartics and sextics; Theorems 43.2, 44.1, 45.2, and 48.1; Corollary 43.3):** The smooth plane quartic $x^4 + y^4 - z^4$ and smooth plane sextic $x^6 + y^6 - z^6$ attain the full saving of $3$ units along generic primitive sequences ($\log \operatorname{rad}|x^4 + y^4 - z^4| = (1 + o(1))h$ and $\log \operatorname{rad}|x^6 + y^6 - z^6| = (3 + o(1))h$), realizing the two critical entries $(4, 4)$ and $(6, 2)$ of the complete geometric Galois plane classification $(d, m) \in \{(4, 2), (4, 4), (6, 2)\}$.
- **Theorem F (Complete classification of universal rational outputs on the quartic relation and genus-one arity bound; Theorems 50.1 and 51.1):** On the quartic relation $Z_s$ ($s \ge 2$), every universal dominant rational output $g \colon Z_s \dashrightarrow \mathbb{P}^2$—even allowing parameter changes and supplying no fourth root—factors uniquely up to sign through one primitive integer row $\sum_i [a_i] P_i$ followed by a dominant rational map $v \colon S \dashrightarrow \mathbb{P}^2$ satisfying $(\operatorname{Supp} v^* D)_{\mathrm{red}} \sim H_v$ on the quartic surface $S$. For arbitrary smooth genus-one families with infinitely many active fibres and $\operatorname{End}_K J = \mathbb{Z}$, universal dominant maps to $\mathbb{P}^n$ ($d > n + 1$) factor through $r \in \{n - 1, n\}$ saturated rows, with $r = n - 1$ whenever the $j$-invariant varies.

## Literature and scope notice — December 23, 2026

The fixed-form common-prime-support estimate of Theorem 10.2 has a direct antecedent: [*Uniform Bounds for Primitive Representations by Binary Forms Under Vojta's Conjecture*, Theorem 1.3](https://www.alphaxiv.org/abs/2612.primitive-representations-binary-forms-vojta), a draft dated December 9 and listed by alphaXiv as submitted December 10, 2026. Its author is not identified in the linked edition. The earlier proof also uses a product of marked projective lines, a single truncated prime-support charge and interpolation on a Cartesian power. Its form-dependent height factor does not change the fixed-form assertion: apply the earlier theorem with exponent \(\theta/2\) for sufficiently large prime products and use the one-point height bound for the finitely many smaller prime sets. The present proof gives an effective bound under the cited effective Vojta hypothesis and develops a separate moving-scale and relative-gap framework. No priority claim is made for the shared fixed-form estimate. The uniform bound concerns the high-height portion, not unrestricted primitive inputs on a prescribed support.

## Paper, Python Witnesses, and Lean Formalization

- **Paper:** [`papers/arithmetic-scales-and-forced-operations/Arithmetic-Scales-and-Forced-Operations.pdf`](papers/arithmetic-scales-and-forced-operations/Arithmetic-Scales-and-Forced-Operations.pdf) (LaTeX source alongside it)
- **Claim-by-claim proof audit:** [`papers/arithmetic-scales-and-forced-operations/PROOF-AUDIT.md`](papers/arithmetic-scales-and-forced-operations/PROOF-AUDIT.md)
- **Python finite witnesses:** [`scripts/check_scales.py`](scripts/check_scales.py) and exact recorded output [`scripts/scales-checks.txt`](scripts/scales-checks.txt) (standard library only; checks 18 finite witness families across all five parts of the paper)
- **Lean 4.36.0 library:** [`Lean/ArithmeticScales.lean`](Lean/ArithmeticScales.lean) and submodules under [`Lean/ArithmeticScales/`](Lean/ArithmeticScales/):
  - `QuarticAndSextic.lean` (11 declarations): plane Galois root-order classification, critical-root endpoint squeeze, quartic and sextic parametrizations, Weierstrass/short-Weierstrass models, exact $t = 2$ specialization and non-integral double $2P$, Example 46.2 addition, and diagonal-cubic tangent step identities.
  - `TwoReportRecovery.lean` (10 declarations): quartic report polynomial roots, fourth-root factorization, parameter-shift roots, fourth-root recovery, degree-one polynomial $\gcd$ uniqueness, sextic quadratic factorization and two-report recovery, affine fibrewise composition law, mod-$3$ row closure, and general local lost-radical decomposition.
  - `CongruenceAndHypersurfaces.lean` (10 declarations): general multivariate polynomial Taylor congruence mod $q^2$, single-linear-equation half-depth reduction, lift independence, unique rational reconstruction, rank-one minor exclusion, exact budget identity $2A = B + P + P_o$, rank exclusion, osculating-line moment identities, third-block Hessian defect, and positive mixed degree cost.
  - `InverseProblemAndScales.lean` (8 declarations): 2D turning-price lift invariance, six-puncture radical invariance, square-cover odd-radical identity, Mersenne $\gcd$ identity, union degree $22$, exact integer/reciprocal values $W(n) = n$ and $W(1/n) = 1$, **discontinuity of $W$ at every positive rational height ratio**, and projection-height elimination.
  - `Hypotheses.lean` and `MainTheorems.lean` (6 declarations): typed `Prop` record `ArithmeticScalesFramework` (zero custom `axiom`s) and headline theorems `theorem_A`–`theorem_F`.
  - Axiom receipt: [`Lean/AXIOM-AUDIT.txt`](Lean/AXIOM-AUDIT.txt) (45 declarations, depending only on `propext`, `Classical.choice`, and `Quot.sound`).

## Verification

### Reproducing the Python witnesses

```bash
python3 scripts/check_scales.py | diff -u scripts/scales-checks.txt -
```

### Full verification (manifest, Python witnesses, Lean build, and axiom audit)

From a clean clone of this repository:

```bash
bash scripts/verify.sh
```

Inside the parent research repository (reusing the shared Mathlib cache):

```bash
bash scripts/verify.sh --shared-packages ../../tools/lean/.lake/packages
```

To check only `SHA256SUMS` and the Python witness suite without invoking Lean:

```bash
bash scripts/verify.sh --checks-only
```

## Open Work and TODOs

### Open Mathematical Problems

1. **Full radical saving on arbitrary smooth hypersurfaces:** Does every smooth plane quartic—and more generally every smooth hypersurface $D = \{F = 0\} \subset \mathbb{P}^n$ of degree $d > n + 1$—attain the full saving of $n + 1$ units along a generic rational sequence, or is there a geometric obstruction beyond the power-cover criterion of Theorem 44.1 and the two genus-one constructions of Sections 45 and 48?
2. **Exact three-puncture optimum $W(r)$ at general rational ratios:** The power curve $x = u^m, y = u^n$ gives $W(n/m) \le 1 + n/m - 1/m$, and non-power rational curves strictly improve this on a dense set of slopes (such as $m < n < 2m$ with $n$ even). Determine the exact value of $W(r)$ at general rational slopes—for example, at $r = 4/3$.
3. **One-row Jacobian test on the sextic without a supplied lift:** In Section 51, remove the remaining height test over soluble active parameters in the one-row Jacobian case (`J`) of the sextic, and determine whether optimality alone forces a rational lift.
4. **Rational-point profiles and nonnormal covers:** Classify which numerical profiles satisfying the resolved-relation tests (69)–(72) are actually realized by dense rational points on an arbitrary variety, and determine which nonnormal finite covers passing the fixed-sheet branch test of Theorem 43.1 admit dense successful lifts.
5. **Unary rational maps with indeterminacy and general arrangements:** Determine whether any nonlinear one-input rational map with indeterminacy can satisfy the exact reduced-divisor criterion (66) of Corollary 39.1, and determine the raw defect spectrum for arbitrary dependent hyperplane arrangements beyond the projection case of Section 24.
6. **Scale-region trajectories and effective small certificates:** Control the changing shortest vector along straight segments of the successive-minima polygon, classify prescribed paths across scale cones realizable by a fixed set of units or congruence operations, and replace the effective Noetherian exceptional tree by explicit low-degree tests or practical bounds.

### Formalization and Release TODOs

- [ ] Deepen the Lean 4.36.0 formalization to cover additional unconditional algebraic/combinatorial steps from the monograph: greedy prefix-rank matroid maximization (Section 13), zero-table recovery of bilinear pairings over finite fields (Proposition 31.2), and Smith-normal-form surjectivity on elliptic powers (Corollary 47.2).
- [ ] Run a clean-clone standalone `bash scripts/verify.sh` dry run in an isolated directory outside the parent repository before tagging `v1.0`.
- [ ] Confirm final author-line convention prior to public push and Zenodo DOI deposit.

## Credit and AI Acknowledgement

Assisted by OpenAI Astra and Anthropic Claude.

---

Part of the `eidetic-arithmetic` release series.

## Related research draft — December 2026

[The Galois Theory of Forced Operations](research-drafts/forced-operations/README.md): original working manuscript and exact example-check artifacts, preserved separately for review. See the draft guide for scope, arithmetic assumptions, and verification boundaries.

[Successive dimensions of a field intersection](research-drafts/field-intersection-alternation/README.md): exact two-direction rank-profile classification, integral polynomial realizations, sharp degree budgets, quadratic criteria and cubic obstructions, with the revised original manuscript and finite checks. The sequel gives sharp dependence-retention capacities and a three-field rank test when two pairs are modular; five previously unresolved characteristic-two small incidence profiles are settled. Further sequels give a characteristic-zero four-step compatibility criterion for a prescribed one-direction loss and a degree-free sharp rectangular-difference bound, with SymPy and exact finite checks. Research drafts; full proof audit remains separate.

- [Forced operations and arithmetic scales, December 26 continuation](research-drafts/forced-operations/continuation-2026-12-26/README.md): comparison groups from switching, sharp finite descent bounds and conditional effective weighted tangent constraints; both exact updated manuscripts and fresh finite replays.

## Additional dated drafts — 26 December 2026

- [Arithmetic scales at half speed](research-drafts/forced-operations/half-speed-2026-12-26/README.md): dated research manuscript, exact source and checker material with explicit verification scope.

- [Five requests, recoverable choices and incidence measurements](research-drafts/necessary-methods/five-requests-2026-12-26/README.md): dated coherent draft bundle, with fixed fractional slack, quasipolynomial measurement dimension via division-algebra compression, and a separate superpolynomial two-cut lower bound. Exact original proof dependencies and six fresh finite replays included.

- [Incidence, simultaneous contact and exterior rigidity (26 December 2026)](research-drafts/necessary-methods/incidence-rigidity-2026-12-26/README.md): dated research drafts, exact sources and finite-check material, with verification boundaries preserved.

- [Unit equations, cyclotomic dissociation and conjugate ranks — 26 December 2026](research-drafts/arithmetic-unit-equations-2026-12-26/README.md): exact original sources, checker materials and scope notes.

- [Forced operations: observable algebras, fibre tests and simultaneous descent (26 December 2026)](research-drafts/forced-operations/observable-algebra-2026-12-26/README.md): exact updated manuscript and checker artifacts with stated verification scope.

## Public research-draft continuation — 27 December 2026 UTC

- [Closed-walk angle fields and sparse Galois-orbit rank](research-drafts/arithmetic-unit-equations-2026-12-26/README.md#27-december-2026-utc--cycle-fields-and-sparse-galois-orbits): new manuscripts and exact source checkers, with dependent arithmetic inputs stated.
- [Rational observations and exact decoder prices](research-drafts/forced-operations/observable-algebra-2026-12-26/README.md#27-december-2026-utc--rational-observations-and-exact-decoder-prices): new manuscripts, exact finite solver and checker transcripts.

- [Elliptic windows, residue charts and formula encoders (27 December 2026)](research-drafts/forced-operations/elliptic-and-decoder-2026-12-27/README.md): exact dated manuscripts and source tests, with polynomial readout and fixed-field bounds.
- [Short walks and conjugate rank (27 December 2026)](research-drafts/arithmetic-unit-equations-2026-12-27/README.md): explicit polylogarithmic rank bounds, nilpotent group factorization and orbit rank gain.

- [Semiabelian observations and affine instruction charts (27 December 2026)](research-drafts/forced-operations/semiabelian-and-instructions-2026-12-27/README.md): observable quotient and memory classifications, finite chart systems and field-degree/readout examples, with arithmetic-input boundaries.


- [Four eidetic bridge theorems — exact Lean source edition, 27 December 2026](research-drafts/eidetic-bridge-theorems-2026-12-27/README.md): 34 source-reported kernel-replayed declarations, finite covers, gauge identities, and Grassmannian costs. Exact imports, axiom-audit source, toolchain pin, and standalone instructions.


- [Wave 2: Eidetic bridge theorems A–E and Wave-1 algebraic cores](research-drafts/eidetic-bridge-theorems-2026-12-27/wave-2/README.md): complete exact module closure with 65 source-reported axiom-audit statements, including clear scope for cubic polarization, Langlands coinvariants, determinant and finite matrix identities.
- [Expanded bridge theorem formalization: 250 declarations and 143 source-reported axiom audits](research-drafts/eidetic-bridge-theorems-2026-12-27/wave-3-formalization/README.md): 101 additional Lean theorems/lemmas, including SU(3) frame identities, graph representations, finite GL3 algebra and cyclotomic norm identities. Exact sources; no fresh kernel replay in this export.


- [Finite-budget subgroup reconstruction](research-drafts/finite-budget-subgroup-reconstruction-2026-12-27/README.md): marked derivative prices, finite quotient inverse and exact query/corruption costs; six fresh finite checks.
- [Bridge theorem operational correction](research-drafts/eidetic-bridge-theorems-2026-12-27/operational-correction/README.md): normalize randomized fractional cost, with new exact 27-declaration source closure and scope clarifications.

- [Observable factors and exact unit-step fields — 27 December 2026](research-drafts/forced-operations/observable-factors-and-unit-steps-2026-12-27/README.md): largest reversible field of transition tables, arbitrary finite unions of divisibility degrees, phase matching and solvable-spectrum field lists.

- [Reversible lifts and exact integral affine trees — 27 December 2026](research-drafts/forced-operations/integral-affine-trees-2026-12-27/README.md): simultaneous maximal-rank lifts and finite prime criterion for integral surjectivity above assignment rank; exact sources and fresh integral-tree checks.

- [Carry-free homology: 27-row calculation and prescribed invisible torsion — 28 December 2026](research-drafts/carry-free-homology-2026-12-28/README.md): independent written audit of exact integral splitting, rational series and three all-exponent torsion-free families; separate new paper-level fixed-order realization of arbitrary invisible finite abelian summands in every homological degree ≥2, with sharp support and two-generation recovery. Degrees zero and one remain open.
