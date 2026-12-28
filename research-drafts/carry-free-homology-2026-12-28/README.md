# Carry-free homology: exact 27-row series and prescribed invisible torsion

**Jason Gray and Nick Etz · Eidetic Arithmetic · 28 December 2026.** Dated research drafts with OpenAI Codex assistance; original authorship and earlier credits in all proof inputs are retained. Source editions and exact hashes are recorded in [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) and [SHA256SUMS](SHA256SUMS).

## Audited: the entire 27-row calculation

[Full Row 27](16-Full-Row-27/Full-Row-27.pdf) · [TeX](16-Full-Row-27/Full-Row-27.tex) · [Independent proof audit](16-Full-Row-27/Full-Row-27-Audit.pdf) · [Audit TeX](16-Full-Row-27/Full-Row-27-Audit.tex).

For simultaneous carry-free addition at every divisor of $27\cdot 2^a$, Paper 16 gives integral sections realizing the full ghost group naturally over every abelian coefficient group as free copies of that group. It computes the exact rational rank series with leading exponent 1.8257807730… and the exact primitive birth series. The three integral saturation statements are torsion-freeness of $H_0(27\cdot 2^a)$, $H_1(81\cdot 2^a)$, and $H_2(243\cdot 2^a)$, for every $a\ge0$. The separate audit reconstructs the split recursion, both generating series and the saturation proof; it determines the minimum eventual rational recurrence orders 21 (ghosts) and 22 (births). Its source records independent source reconstruction and finite checks, not Lean formalization.

Finite reproduction:
- In [16-Full-Row-27](16-Full-Row-27/), run `python3 -B check_series.py | diff -u checks.txt -` and `python3 -B audit_27.py | diff -u audit-27.txt -` (SymPy 1.14 for the audit). The independent routine [check_07.py](independent-checks/check_07.py) must remain in its adjacent directory as provided.
- A fresh release check independently expanded the rational rank and birth series (first 13 and 10 entries respectively) and recomputed the polynomial GCDs modulo 7 and 5. Both reduced denominator degrees and initial values agree. This is a finite check, not a fresh complete proof audit.

Core proof inputs: [nine-row splitting excerpt](nine-row-proof-input.md), [Paper 07](07-Counting-Relations/Counting-Relations.tex), [Paper 11](11-Fixed-Odd-Part/Fixed-Odd-Part.tex), [Paper 04](04-Fertility-at-Fixed-Prime-Support/paper.tex), and [Paper 05](05-Sharp-Growth-and-Primitive-Relations/paper.tex). The November originals retain their original attribution. The 27-row audit refers to the exact source revision of its proof; it does not assume lifting in rows 81 or 243.

## New paper-level research: arbitrary finite torsion at every fixed homological degree ≥2

[Prescribed invisible torsion](20-Fixed-Degree-Torsion/Fixed-Degree-Torsion.pdf) · [TeX](20-Fixed-Degree-Torsion/Fixed-Degree-Torsion.tex). Current checked source checkpoint 92d314bb3, following the earlier 31e425eb65 fixed-degree theorem and da79be390b sharp-support extension.

For each fixed $j\ge2$ and each finite abelian group (A), the stated construction gives a period (b) with (A) as a direct summand of the integral Koszul homology (H_j(b)), killed by every individual parent projection. A prescribed cyclic decomposition admits disjoint representative supports of exactly (j+1) exterior coordinates per generator, the minimum possible for any nonzero cycle. The last theorem places the summand split injectively in (F^1H_j/F^2H_j) for the coefficient-inheritance filtration. It can therefore be recovered by the specified two-generation test although all individual parent projections vanish.

The source supplies a constructive simplicial-and-arithmetic proof for the full divisor system and both letters at every prime; periods can be very large and vary with the group. It claims a split **summand**, not the whole torsion group. Homological degrees zero and one remain open. Original [Paper 19](19-Prescribed-Torsion/Prescribed-Torsion.pdf) ([TeX](19-Prescribed-Torsion/Prescribed-Torsion.tex)) is the prerequisite large-degree construction; [Paper 09](09-Two-Letters/Two-Letters.tex) and [Paper 13](13-Invisible-Relations/Invisible-Relations.tex) supply the two-letter framework and filtration.

In [20-Fixed-Degree-Torsion](20-Fixed-Degree-Torsion/), run `python3 -B check_blocks.py | diff -u checks.txt -` and `python3 -B check_cycles.py | diff -u cycles.txt -`. The recorded source checks cover projection signs, selected binary/ternary overlap arithmetic and eight sample cyclic orders with local certificates. They do not certify the final large periods, primality or the full all-degree argument. Source records preliminary reviews of the arithmetic and signs; this sequel has **not** received the same independent complete proof audit as Paper 16 and no formal verification is claimed.

## Release integrity

Four exact credited PDFs (both authors verified in their PDF metadata) and their TeX, original check scripts and source-reported output transcripts, exact dependency TeX, one limited mathematical excerpt from the nine-row proof, and release guides are preserved. No general private research, archives or unrelated projects have been exported. All headline additions are research-draft results pending scholarly scrutiny.
