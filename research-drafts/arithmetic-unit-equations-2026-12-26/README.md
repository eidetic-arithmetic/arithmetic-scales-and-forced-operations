# Unit equations, cyclotomic dissociation and conjugate ranks — 26 December 2026

**Research drafts; not peer reviewed.** Source date: 26 December 2026. Exact source snapshot: Jason1649/Math commit `0266f41f8148e0b816d5b913bd5e220e95959f37` (source repository is private; source blob identities are supplied in SOURCE-BLOBS.tsv).

- [Independent sums of roots of unity](arithmetic/root-sums.pdf): sharp asymptotic guaranteed bounded-coefficient dissociated fraction δ_L log L → e^(−γ)/2, with the same asymptotic for logarithmic box-sum cardinality per term. Rational-angle unit distances have sharp order n log n (not unrestricted planar unit distances). Two column height-cover estimates have order V log V under the specified small-radius assumption.
- [When a complement costs exponentially many characters](incidence/conjugate-grid.pdf): for a generator of a multiquadratic field of degree 2^m, ranks s,t of the conjugate ratios of x and 1−x satisfy 1+t ≫ 2^((2m−s)/4). In particular s=m forces exponential complement rank. The unrestricted joint minimum remains open.
- [Independent parameters in the binary unit equation](incidence/binary-rank.pdf): writing h=r−2k for rank r and transcendence degree k, deletion of the six transforms of any observed transcendence basis leaves rank at most 9h and transcendence degree at most 4h. Exact size 6k+2 when h=0 in the ordinary rank setting. Purely algebraic unrestricted-rank growth remains open.
- [Unit equations with moving coefficients](incidence/moving-units.pdf): effective projective count in finite-rank groups with height-bounded moving algebraic coefficients, including the sharpened result over the abelian closure. Relative degree bounds and torsion factors are explicitly stated in the paper.

These standalone proofs cite earlier additive-relations companions for context and earlier methods. Their finite checkers are included as originally supplied. Companion citations do not release those earlier private notes or imply verification of all their claims; the papers reconstruct their core arguments. No fresh checker execution, full written-proof audit, Lean verification, or LaTeX rebuild is asserted. Research drafts; no unrestricted H10 or arbitrary-rank unit-equation asymptotic claim.

## Provenance and integrity

[Source blob manifest](SOURCE-BLOBS.tsv) · [SHA-256 checksums](SHA256SUMS). All original bytes were fetched from the pinned source and their Git blob identities reproduced in this public repository. Run `sha256sum -c SHA256SUMS` from this directory to check content integrity. The original sources retain their original citation links, authorship and dates.

## Late 26 December continuation — unit distances, height covers and rank

Research-draft snapshots: `dc6d1b5a8f70685a4172b49d2be3c2c0de0ecd39` and `dd5cc3773e79a35a6d94ac45d5815ea7fec8cf79`.

- [Endpoint angle lists](arithmetic/angle-lists.pdf): $O(n^{5/4})$ edges when each vertex supplies a fixed angle in each endpoint role; the entropy-weighted estimate is $O(n^{5/4}\exp(3h_1/4+h_2/2))$ and its reverse. This is a structured-edge condition, not an unrestricted planar unit-distance bound.
- [Unit distances with sparse directions](arithmetic/sparse-directions.pdf): each rational displacement may choose its own at most $s$ denominator primes with unrestricted exponents, giving $Cn(C+C\log(n)/s)^{Cs}$ edges for $s\ge1$; the number-field version treats reciprocal steps, including bounded individual degrees.
- [Radical directions](arithmetic/radical-directions.pdf): reduces varying radical exponents and fields of bounded degree to common-field estimates, up to the stated polylogarithmic losses.
- [Radial growth](arithmetic/radial-growth.pdf) and [Radial covers](arithmetic/radial-covers.pdf): degree-independent bounds for small-height differences and for unit-equation solutions covered by multiplicative height balls. The latter gives $O(V^{1+C\rho}\log V\log\log(4V))$ under its small-radius hypothesis.
- [Balancing singular rows](arithmetic/balanced-rank.pdf): near-linear rank for the nonzero complements of distinct algebraic numbers in a ball of radius $N^{-4/3}(\log(2N))^{-18}$, linear for distinct root-of-unity classes.
- [Binary splitting](incidence/binary-split.pdf): superlinear rank bounds for the conjugate-ratio pair on multiquadratic orbits, and logarithmic-factor gains for free abelian orbits under the stated hypotheses.
- [Direction scales](arithmetic/direction-scales.pdf): occupied dyadic height scales and prime-weight controls give near-linear edge counts. This draft explicitly uses the earlier height-diameter cover (December input HC324, stated within the manuscript); the earlier private companion proof is not included here, so the result must be read with that input and its hypotheses, not as an independently audited unconditional theorem.

Earlier proofs, source-produced finite checker code, and the exact continuation files are supplied. Companion citations do not authorize release of entire earlier private notes. No fresh checker replay, full written-proof audit, Lean verification or LaTeX rebuild is claimed.

**Byline correction (27 December 2026 UTC):** arithmetic/root-sums.tex and its PDF now identify Jason Gray, with an OpenAI Astra assistance footnote and matching PDF author metadata. The mathematical text, claims, citations, and existing priority notices are unchanged. The PDF was rebuilt, and the manifests identify the corresponding private source revision `36b13b69215fc2b6e1190349b745b23a9a27550a`. This is not a new proof audit or a change of publication status.
