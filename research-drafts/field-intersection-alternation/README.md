# Successive dimensions of a field intersection (research draft)

[Alternation PDF](alternation.pdf) · [LaTeX source](alternation.tex) · [Retention sequel PDF](retention.pdf) · [LaTeX source](retention.tex)

[The immediate preceding edition](https://github.com/eidetic-arithmetic/arithmetic-scales-and-forced-operations/tree/0371aab49c9a06a566d7efba789952c0dfe726cf/research-drafts/field-intersection-alternation) is preserved. The earlier draft edition remains [archived at its public commit](https://github.com/eidetic-arithmetic/arithmetic-scales-and-forced-operations/tree/ff3428afc79264ae8e0886b19b7e29cc00823275/research-drafts/field-intersection-alternation).

This mathematical continuation of the forced-operations program studies the
intermediate dimensions needed to recover the common field, rather than just
the total transcendence-degree defect. It is kept separately from the
published Arithmetic Scales paper and earlier Forced Operations draft.

## Results presented in the draft

* For algebraically closed $K\subseteq A,B\subseteq\Omega$ of finite
  transcendence degree over $K$, alternate taking the smallest algebraic
  variety defined over the other field that contains the previous variety.
  The resulting irreducible varieties stabilize at the locus over
  $C=A\cap B$. The terminal reduced Gröbner-basis coefficients recover $C$
  up to algebraic closure; after the initial rise, all increments sum to the
  modular defect $\Delta$. The asserted upper bound $1+\Delta$ on strict
  enlargements is sharp.
* The two sequences $a_i,b_i$, started from the two fields in opposite
  directions, are classified by positivity until termination, the cross
  inequalities $a_{i+1}\le b_i$, $b_{i+1}\le a_i$, and the equal pair sums
  $a_{2j}+a_{2j+1}=b_{2j}+b_{2j+1}$. Each allowed profile pair has an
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
  a single integral realization valid in every characteristic. The updated proof using moving corners settles the five previously unresolved characteristic-two-only ordered pairs as well. Higher-degree classifications beyond these tests remain open. The sequel handles a particular three-field compatibility problem, not arbitrary triples.

## Sequel: What can a third field retain?

For algebraically closed fields of finite transcendence degree over an
algebraically closed base, let $a,b$ be the alternating rise profiles of
$A,B$, $\alpha=a_1$, $\beta=b_1$, and $c=r(A\cap B)$. For subfields
$X\subseteq A$, $Y\subseteq B$, assume
$I(X;B\mid Y)=I(Y;A\mid X)=0$. With $p=r(X\mid Y)$ and $q=r(Y\mid X)$,
each smaller rise is bounded by the corresponding outer rise. The
sharp upper bound on the smaller modular defect is

$$
C_{a,b}(p,q)=\sum_{j\ge1}\min\{
\min(p,a_{2j+1})+\min(q,a_{2j}),
\min(q,b_{2j+1})+\min(p,b_{2j})\},
$$

with value zero if $pq=0$. A single constructed pair with the prescribed
outer profiles and intersection rank realizes every feasible first-rise
budget, every shared rank between zero and $c$, and every defect from
zero to this bound, with integral polynomial formulas in every
characteristic. This is simultaneous attainability for **some**
realization of the profiles, not a lower bound for arbitrary pairs.
The capacity optimizes the sum; it does not characterize every smaller
profile.

For a third field $M$ required to form modular pairs with both $A$ and
$B$, the draft gives necessary and sufficient ranks using
$x=r(A\cap M), y=r(B\cap M), t=r(A\cap B\cap M), n=r(M)$:
there must be an integer $m$ with
$0\le t\le\min(c,m)$, $p=x-m\in[0,\alpha]$,
$q=y-m\in[0,\beta]$, $m-t\le C_{a,b}(p,q)$,
and $n\ge x+y-m$. Here $m$ can be specified as the information shared by
$X,Y$. The paper also gives all compatible ranks of the total join and
profiles of $M$ against $A\vee B$. With $e=n-(x+y-m)$ the join rank is
$r(A\vee B)+e-s$ for $0\le s\le\min(e,\alpha-p,\beta-q)$.
The general arbitrary-triple problem remains outside this theorem.

## Further sequel: When four steps suffice for a field intersection

[PDF](four-steps.pdf) · [LaTeX source](four-steps.tex) · [Witness generator](four_steps.py) · [Finite checks](four_steps_check.py)

Let $1\le q\le r$, and prescribe admissible outer profiles $a,b$ beginning with
$r,q+1$. The desired smaller profiles are $(r,q,r-q)$ and $(q,r)$.
Require the same dependence-retention conditions $I(X;B\mid Y)=I(Y;A\mid X)=0$
for algebraically closed $X\subseteq A,Y\subseteq B$. In characteristic zero,
the manuscript proves existence of an outer realization and such a restriction
if and only if $b_2=r$, $a_2\ge q$, $a_3\ge r-q$, and
whenever $a_2=q+1$ and $b_3=1$, also $b_5=0$. Necessity is for arbitrary
field incidences, not merely polynomial lists or linear observations.
Sufficiency is a construction of **some** realization of the specified profiles;
the same integral positive cases work in every characteristic, and both
intersection ranks may be specified subject to containment.
This is not an assertion that every given pair with admissible profiles
has such subfields. The proof identifies $b_4+2$ as the dimension of the span
of the lost vertical lines and confines all longer paths using local holomorphic
distributions. Positive-characteristic necessity and retention after dropping
more than one private direction remain outside the theorem.

## Companion: Many rectangles, one list of polynomials

[PDF](many-rectangles.pdf) · [LaTeX source](many-rectangles.tex) · [Symbolic and finite checks](many_rectangles_check.py)

For one polynomial list fixed before choosing a generic corner, on spaces
of dimensions $r,s$ ($r\ge1,s\ge2$) over an algebraically closed characteristic-zero
field, suppose its rectangular difference has rank $s$ in the second argument
and joint rank less than $r+s$. If $r$ linear combinations depending on just
one second-side variable recover the first-side directions in the specified
difference test, its independent mixed coefficient span has dimension at most
$rs$, regardless of polynomial degree; the coordinate products attain equality.
With retained entries $x_it$ the manuscript further classifies equality,
including noncommuting nilpotent-matrix coordinate changes. The conclusion
requires a generic corner (not one selected beforehand), the retained list
condition and characteristic zero. It supplies a degree-free obstruction in
the particular polynomial observation model, not arbitrary subfields; the
four-steps paper above supplies the general-incidence necessity in its
specified profile regime.

## Reproduction and verification boundary

Run from this folder with assertions enabled, using Python 3 standard
library (except the many-rectangles checker, which needs SymPy):

```sh
python3 -B alternation_check.py
python3 -B incidence_check.py
python3 -B retention_check.py
python3 -B corners.py
python3 -B four_steps_check.py
python3 -B many_rectangles_check.py
python3 -B incidence.py 1,2,1,1,1 2,1,2,1,1
sha256sum -c SHA256SUMS
```

The preceding edition's three checkers were freshly replayed from the exact pinned source.
See [FINITE-CHECKS.txt](FINITE-CHECKS.txt). Each enumerates 579 ordered
profiles; all 4,454 endpoint rank targets in fields of size 101 and
128 were attained. The incidence table reproduces the degree counts
with no unresolved small cases and seven additional reweighted checks.
The retention checker enumerates 11,288 first-rise budgets and 23,856
individual defects, confirming the capacity formula, fitting rows and
small-profile counts.
The new four-steps checker freshly passed: 1,409 admissible constructions,
21 termwise exclusions and 90 further step-five exclusions in the bounded
profile enumeration; 247 small successful pairs attained all 4,391 endpoint
ranks in each of the tested fields of 101 and 128 elements. The exact
many-rectangles checker freshly passed with SymPy: rank-one derivative
columns span for dimensions 1–8, and equality examples in dimensions
$(2,2),(2,3),(2,4)$ have 4,6,8 independent rows with joint ranks 3,4,5.
The earlier cubic-corner checker, now included intact, freshly passed all
4,368 sets of five distinct mixed monomials (4,236 at origin, 48 moved corners,
84 missing plane coordinate). These finite checks are not a formal proof of all the algebraic statements.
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

The complete original manuscripts and checkers are copied without alteration
from the mathematical source snapshot. The sequels cite the revised alternation and retention manuscripts; four-steps also cites the many-rectangles companion, all available directly above. The exact original PDFs and sources include the original private-origin bibliography URLs; the cited mathematics is accessible in this package. The dependency files preserve
the cited mathematical material at the cited pin. [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv)
records original identities, line-excerpt origins and distributed file identities;
[SHA256SUMS](SHA256SUMS) records all package checksums.
