# Successive dimensions of a field intersection (research draft)

[Original manuscript PDF](alternation.pdf) · [LaTeX source](alternation.tex)

This mathematical continuation of the forced-operations program studies the
intermediate dimensions needed to recover the common field, rather than just
the total transcendence-degree defect. It is kept separately from the
published Arithmetic Scales paper and earlier Forced Operations draft.

## Results presented in the draft

* For algebraically closed (K\subseteq A,B\subseteq\Omega) of finite
  transcendence degree over (K), alternate taking the smallest algebraic
  variety defined over the other field that contains the previous variety.
  The resulting irreducible varieties stabilize at the locus over
  (C=A\cap B). The terminal reduced Gröbner-basis coefficients recover (C)
  up to algebraic closure; after the initial rise, all increments sum to the
  modular defect (\Delta). The asserted upper bound (1+\Delta) on strict
  enlargements is sharp.
* The two sequences (a_i,b_i), started from the two fields in opposite
  directions, are classified by positivity until termination, the cross
  inequalities (a_{i+1}\le b_i, b_{i+1}\le a_i), and the equal pair sums
  (a_{2j}+a_{2j+1}=b_{2j}+b_{2j+1}). Each allowed profile pair has an
  integral-polynomial realization valid in every characteristic.
* The group-action and additive-translation formulas, exact degree and
  pole budgets, and polynomial incidence results in Sections 5–7 describe
  what hidden directions a fixed list can recover. The incidence setting
  is the particular two-map model specified by the manuscript, not a
  claim about an arbitrary family of maps. The worst degree at fixed defect
  is sharp in that model, with an exact criterion for quadratic realizability.
* Section 8 adds polynomial constructions and two cubic obstructions.
  For the two profile sums at most eight, the least incidence degree is
  determined in characteristic zero, each odd characteristic, and for
  a single integral realization valid in every characteristic. The
  characteristic-two-only case remains unresolved for five ordered pairs
  in two reduced profile types; higher-degree classifications outside
  these tests and simultaneous profiles for three fields remain open.

## Reproduction and verification boundary

Run from this folder with assertions enabled, using Python 3 standard
library only:

```sh
python3 -B alternation_check.py
python3 -B incidence_check.py
python3 -B incidence.py 1,2,1,1,1 2,1,2,1,1
sha256sum -c SHA256SUMS
```

The first two checks were freshly replayed from the exact pinned source
in the public package. See [FINITE-CHECKS.txt](FINITE-CHECKS.txt).
Both checkers enumerate 579 ordered profiles. The finite rank checks
attain 4,454 endpoint ranks in each of fields of size 101 and 128,
with seven additional reweighted cases in the new incidence check
over the latter field. The incidence classification table reproduces the
degree counts and five characteristic-two-only unresolved cases.
These finite checks are not a formal proof of all the algebraic statements.
The written proofs remain research drafts; no new Lean verification,
literature-priority audit, or independent proof of all results is asserted.

## Mathematical context and source provenance

The original manuscript's local research citations are preserved verbatim
in the exact PDF and LaTeX. Relevant context is available here:

* [Projection criterion — PDF](dependencies/projection.pdf), [TeX](dependencies/projection.tex):
  the exact earlier companion on the cost of discarding outside information, including
  the modular-defect identity and characteristic-zero sharp example.
* [Alternating subgroup products — exact cited excerpt](dependencies/mixed-excerpt.tex):
  earlier special case from *When the price of continuation forces every translate*.
* [Least field of period parameters — exact cited excerpt](dependencies/period-parameter-excerpt.tex):
  the descent-of-coefficients argument used as methodological precedent, not an
  invocation of the full relative Schanuel results by the field-intersection theorem.

The complete original manuscript and checkers are copied without alteration
from the mathematical source snapshot. The dependency files preserve
the cited mathematical material at the cited pin. [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv)
records original identities, line-excerpt origins and distributed file identities;
[SHA256SUMS](SHA256SUMS) records all package checksums.
