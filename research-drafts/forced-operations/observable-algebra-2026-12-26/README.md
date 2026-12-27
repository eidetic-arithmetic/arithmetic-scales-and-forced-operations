# Forced operations — observable algebra continuation, 26 December 2026

**Research draft, not peer reviewed.** Source snapshot: `dc6d1b5a8f70685a4172b49d2be3c2c0de0ecd39`, exact source date 26 December 2026 UTC. Earlier [continuation](../continuation-2026-12-26/README.md) remains separately available.

[Updated Forced Operations](Forced-Operations.pdf) · [TeX](Forced-Operations.tex) · [Observable-core source](observable-core.tex).

The new section studies a fixed affine variety with prescribed comparison words. It constructs the smallest invariant algebra of observed polynomial readings, provides degree-bounded tests for the largest stable part of the initial readings and distinguishes polynomial descent, scheme-fibre agreement and rational descent. It tests simultaneous chart agreement under the hypotheses in the paper. Examples exhibit scheme-equal comparisons without polynomial descent, exceptional geometric fibres, a stable field larger than the fraction field of the stable algebra, and inseparable generic fibres. Earlier forced-operations arguments retain their stated effective Vojta/Subspace-type inputs; this update does not remove them.

The source-produced checker and transcript are included, alongside the earlier checker. No fresh execution, full proof audit, LaTeX or Lean rebuild is claimed. Run `python3 check_observable.py` with SymPy from this directory. The exact source files and SHA-256 manifest are preserved.

[Source blob manifest](SOURCE-BLOBS.tsv) · [SHA-256 checksums](SHA256SUMS).

## 27 December 2026 UTC — rational observations and exact decoder prices

Research-draft source snapshot: `6c7cd8f5062a844eb07237af95651f0bdde21db1` (00:42 UTC).

- [Updated Forced Operations](Forced-Operations.pdf) ([source](Forced-Operations.tex), [rational observers](rational-observers.tex)): finite stable rational field from word-growth on antisymmetric tensors, and a separate pole test for regular updates, with exact rational-observer regressions. The earlier polynomial observation algebra remains in [observable-core.tex](observable-core.tex).
- [What an arbitrary reading of a multiplicative orbit forces](Orbit-Readings.pdf): under bounded readout degree/number and density hypotheses, a finite experiment forces the observable torus translation; exact finite register-price computation for polynomial/rational decoding, including over number fields. No input-retaining finite affine descent in the presence of a genuine pole.
- [What a decoder has to store](Decoder-Prices.pdf): numerical, rational and polynomial encoders give respectively vector-space, lattice and monoid optimizations, with unbounded separations and finite-menu descent classification under the stated conditions.

Run the original adjacent `check_rational_observers.py`, `check_orbit_price.py`, and `check_decoder_prices.py` with Python/SymPy; `orbit_price.py` is the exact finite solver used by the second checker. Original source transcripts are supplied. Earlier effective Vojta/Subspace-type inputs retain their scope. New exact source and prior source snapshots are preserved via Git history; no fresh checker replay, full proof audit or Lean check is claimed.
