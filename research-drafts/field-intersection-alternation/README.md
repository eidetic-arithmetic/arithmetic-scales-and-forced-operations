# Successive dimensions of a field intersection (research draft)

[Alternation PDF](alternation.pdf) · [LaTeX source](alternation.tex) · [Retention sequel PDF](retention.pdf) · [LaTeX source](retention.tex)

The preceding draft edition remains [archived at its public commit](https://github.com/eidetic-arithmetic/arithmetic-scales-and-forced-operations/tree/ff3428afc79264ae8e0886b19b7e29cc00823275/research-drafts/field-intersection-alternation).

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

## Reproduction and verification boundary

Run from this folder with assertions enabled, using Python 3 standard
library only:

```sh
python3 -B alternation_check.py
python3 -B incidence_check.py
python3 -B retention_check.py
python3 -B incidence.py 1,2,1,1,1 2,1,2,1,1
sha256sum -c SHA256SUMS
```

All three checks were freshly replayed from the exact pinned source.
See [FINITE-CHECKS.txt](FINITE-CHECKS.txt). Each enumerates 579 ordered
profiles; all 4,454 endpoint rank targets in fields of size 101 and
128 were attained. The incidence table reproduces the degree counts
with no unresolved small cases and seven additional reweighted checks.
The retention checker enumerates 11,288 first-rise budgets and 23,856
individual defects, confirming the capacity formula, fitting rows and
small-profile counts.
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

The complete original manuscripts and checkers are copied without alteration
from the mathematical source snapshot. The sequel cites the revised alternation manuscript, available directly above. The dependency files preserve
the cited mathematical material at the cited pin. [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv)
records original identities, line-excerpt origins and distributed file identities;
[SHA256SUMS](SHA256SUMS) records all package checksums.
