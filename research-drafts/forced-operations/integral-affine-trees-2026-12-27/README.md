# Reversible lifts and exact integral affine trees — 27 December 2026

Jason Gray and Nick Etz · Eidetic Arithmetic · Assisted by OpenAI Astra. Research drafts, not a new formal-verification claim.

[Affine Tables](Affine-Tables.pdf) · [source](Affine-Tables.tex) · [Integral Trees](Integral-Trees.pdf) · [source](Integral-Trees.tex). Exact originals at Math revision `4c989cf17f095dfa4f5caf850b7fc9fbb03e8486`; prior [observable factors](../observable-factors-and-unit-steps-2026-12-27/README.md) remain unchanged. The earlier prime avoidance lemma from [Eight](https://github.com/eidetic-arithmetic/stupid-questions-tensor-galois-experiments/blob/7e36f65aad10d0d8c5aaf1a914d75a8dc7199d06/research-drafts/integral-cup-and-digit-geometry-2026-12-27/Eight.tex) is an input.

- Affine Tables constructs one menu attaining simultaneous maximal rank for locally injective trees and computes common reversible fields under the stated affine-table assumptions.
- Integral Trees Theorem 1.1 decides joint integral surjectivity above the assignment rank for free choices in both directions; deterministic steps use the explicit correction. A finite prime test shares determinant signs. Theorem 6.1 gives computable least width for free scalar letters, with sharp two-letter widths 5 through four nodes and 7 through five nodes. Simultaneous determinants at critical width remain open in general.

Verification: `python3 -B check_integral_trees.py` freshly replayed from exact pinned source in memory, 111 and 566 rooted-tree families, 870 odd-prime spread estimates. The archival [affine checks](affine-tree-checks.txt) record 93,492 two-letter trees and 10,230 mixed trees; they were not rerun in this pass. [Source blob inventory](SOURCE-BLOBS.tsv). No complete independent mathematical or Lean audit.
