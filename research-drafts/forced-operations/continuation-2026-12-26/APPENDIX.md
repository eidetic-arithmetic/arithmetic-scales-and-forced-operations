# Proof guide and remaining questions

**[Scale method extended](SCALES.md)** · [Arithmetic Scales §§4–7](Arithmetic-Scales.pdf#page=5) treat relative plane motion with a shared prime charge. [§14](Arithmetic-Scales.pdf#page=20) shows the sharp obstruction to deleting that charge. See §15 for a transfer criterion.

[Paper](Forced-Operations.pdf) · [Results by problem](README.md) · [Parent ledger](../APPENDIX.md)

## Where the argument changed

The first version ended with a search for a nonsplit regular critical cubic. That question is closed. The general lifting equations still apply outside the regular setting. In [§13](Forced-Operations.pdf#page=16) a determinant cubic has zero radical and a genuine shear that moves its singular planes. This shows why regularity enters after the tensor identity. [Obstruction to Operation §17](../obstruction-to-operation/Obstruction-to-Operation.tex) independently solves the cubic problem.

Read (9) through (11) together. First center the errors by a common change of splitting, in increasing block gap. In each tensor degree their total action vanishes. The components above the allowed weight are projections of one tensor, so their squared norms add to zero. Every infinitesimal similitude must preserve the actual sites. Only at that step do the provisional projections become the canonical ones.

## Where to audit the height proof

[§16](Forced-Operations.pdf#page=21) adds the dyadic scales as torus coordinates. Its central estimates are (17) and (18). Keep the ordinary Grassmannian map and its transformed map on the same resolution. Only the inverse image of the torus boundary enters the logarithmic divisor. At the real place subtract the diagonal logarithmic velocity from the derivative of the transformed map. At finite places use the saturated sublattice, the quotient lattice and the integral logarithmic tangent. The determinant generator is in the dual of the log canonical line. On each exception resolve anew, retaining the dimension drop. A constant plane image is an output. A computable bound on the number of unseen planes would be insufficient.

[§17](Forced-Operations.pdf#page=24) clips very small factors and takes the gap above the known vector. In the affine variant homogenize with the denominator itself. Slice each exceptional linear subspace back at last coordinate one. Recompute the dimension of its direction intersection at every step. Exact rational points on the shifted target must be separated out.

## Comparison on an unknown set of states

The [finite extraction](Forced-Operations.tex#L859) uses a different source of repetition from the matched frames of §5. In a single path use successive intervals. In a rooted forest count common descendants. The strict dimension drop in [the proof](Forced-Operations.tex#L936) uses the source when the comparison leaves the current variety and the target when its image is smaller. This distinction permits singular instructions along a path. A bounded number of terminal positions and finite inverse images of bounded sets ensure arbitrarily long paths in the infinite application.

The [identity component](Forced-Operations.tex#L974) supplies a rational curve, and even a Laurent curve under polynomial decoding. In [the one-instruction argument](Forced-Operations.tex#L1106) the small dimensions two and three in degree two need the extra relation or the conic argument. On the [cubic torus](Forced-Operations.tex#L1465) the group argument recovers a separate algebra on each of two triple spectra. Normality requires a global check outside the observed orbit. See [the polynomial list proof](Forced-Operations.tex#L1385) for the use of a long monochromatic progression.

**Crown question about finite implementations.** Determine the optimal path length for a fixed number of affine instructions with arbitrary switching, dimensions and equation degrees given. The recursion in Theorem 19.1 is effective and very large. Even the sharp order in the number of registers for a fixed elliptic curve with one repeated instruction is unknown here. This measures the cost of retaining an exact arithmetic point when only the next affine instruction can change.

**Local versus global answers.** Determine when the characters recovered on the comparison variety can be read from every late record by one formula. [Obstruction to Operation §54](../obstruction-to-operation/Obstruction-to-Operation.tex#L6391) shows why a comparison on one subprogression is insufficient when the code is free.

## Crown questions

**First success at a fixed budget.** Corollary 17.5 bounds the height of isolated successes. It leaves the first appearance of a repeatable score open. Can one decide whether a normalized orbit ever enters the required open face without knowing an angular margin in advance? Compare [the compact group integrals in §19](../obstruction-to-operation/Obstruction-to-Operation.tex).

**Degenerate directions.** Can another tensor restore the joint kernel required in §13 when the cubic loses regularity? Test genuine higher variations or independently permitted readings on the same point. An arbitrarily chosen distinguishing tensor would change the problem.

**Inhomogeneous objectives.** A rational translation can leave a linear residual. Determine when the same coset return keeps the residual affordable. Compare [the arbitrary-rank investigation](../../../papers/09-Cubic-Integer-Minimization/Infinity-and-Finite-Search/Infinity-and-Finite-Search.tex) before asserting a global optimization result.

**Small certificates.** Replace the effective exceptional tree by explicit low-degree tests or usable numerical bounds. Keep track of the arithmetic cost of introducing additional scales and the distinction between a witness bound and a bound on every visit.
