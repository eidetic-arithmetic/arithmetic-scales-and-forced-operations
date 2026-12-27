# Elliptic affine readouts and exact decoder prices — research drafts, 27 December 2026 UTC

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 UTC — attribution-only edition: the current PDF first pages and corresponding TeX author lines visibly carry both names, preserving earlier acknowledgments and the mathematical content. The PDFs add a publication credit line and metadata to the original rendered pages (not a fresh LaTeX build). [ATTRIBUTION-EDITION.tsv](ATTRIBUTION-EDITION.tsv) records the archived and new blob IDs; [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) continues to document the exact original provenance. The unchanged original edition is at [public commit `3cb8e1e78`](https://github.com/eidetic-arithmetic/arithmetic-scales-and-forced-operations/tree/3cb8e1e78da5efc51b31efae067db6171662b935/research-drafts/forced-operations/elliptic-and-decoder-2026-12-27). The current checksums cover the credit-only edition.


This continues [observable algebras and rational decoder prices](../observable-algebra-2026-12-26/README.md), retaining the earlier release.

- [Elliptic windows](Elliptic-Windows.pdf): one repeated affine instruction on r scalar registers, rational readout of degree at most b, at most 3 binomial(r+b,b)−2 consecutive finite x-coordinate readings; interpolation of polynomial readouts realizes both coordinates for binomial(r+b,b) positions. Arbitrarily reordered distinct positive multiples over a fixed number field have the same order of growth for **polynomial** readout, using a primitive denominator prime. This is not an unrestricted switching theorem.
- [Residue charts](Residue-Charts.pdf): finite affine descent with arbitrary encodings at observable lattice rank, late record classification by translated isogenies, exact minimum bounded-degree decoders and extension degrees; one versus two instructions differ.
- [Formula encoders](Formula-Encoders.pdf): rational/polynomial storage and one common bounded-degree denominator; conductor criterion and one-register difference when the test passes, bounded degree price and undecidability for general monoid intersection. These are model-specific, not a solution of Hilbert's tenth problem.

The exact original Python programs/checkers are adjacent to the manuscripts. The previously public prerequisites remain in the earlier continuation.
Source snapshot: Math 36426f0cbaee9494e1382649cd82dfae30f4f10d (27 December 2026, 02:42 UTC). Exact original PDFs, TeX and program/checker files, plus recorded source transcripts where available; SOURCE-BLOBS.tsv and SHA256SUMS record identifiers. Original dates and authors are preserved. This draft upload verifies source identity, not a new proof audit, full numerical replay, Lean check or LaTeX build.
