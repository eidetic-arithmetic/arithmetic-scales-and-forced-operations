# Arithmetic scales at half speed

Research draft by Jason Gray, assisted by OpenAI Astra. Original manuscript December 15–16, with new research on **26 December 2026, 00:46:16 UTC** ([original proof checkpoint](https://github.com/Jason1649/Math/commit/040bf3691387df9793987d336509643e6b565c60)). Public release **26 December 2026 UTC**; exact snapshot 14d4cf83792073c86fa94f1c0b28b3d5bb182447.

[88-page manuscript](Arithmetic-Scales.pdf) · [TeX](Arithmetic-Scales.tex) · [Checker](check_scales.py) · [Recorded output](scales-checks.txt)

Sections 55–56 strengthen the curved-approximation cover for transverse error O(T^-2), parameter O(T^-1/2). In the quadratic-centre case with the specified jet coefficients, only curves, points and rational planes through the centre are needed. Theorem 55.1 excludes a nonplane surface with an immersed resolution over the limiting point, under its hypotheses; the ramification test handles some failure of immersion. Theorem 56.1 compares conjugate tangent flags. Arbitrary higher-degree jets at half speed, especially singular surfaces in a rational projective three-space, remain open. The effective arithmetic estimates invoke the cited effective Vojta/Subspace inputs; this is not a full unconditional approximation theorem.

Fresh exact replay: Python/SymPy 1.14.0 check_scales.py output matched scales-checks.txt byte for byte, including 72 secant intersections and 18 pairs of quadratic jets. Original PDF/TeX retained exactly, no fresh full proof or Lean audit. Prior [83-page draft](../continuation-2026-12-26/README.md) remains unchanged. See SOURCE-BLOBS.tsv and SHA256SUMS.
