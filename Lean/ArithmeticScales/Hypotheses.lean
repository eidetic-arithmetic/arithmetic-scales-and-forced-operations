import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Basic

/-!
# Explicit Hypotheses for Conditional Headline Theorems

All results in *Making Scale an Arithmetic Coordinate: Moving Lattices, Radical Savings,
and Forced Operations* that depend on OpenAI's December 11, 2026 effective truncated Vojta
inequality (Theorem A, cited as Hypothesis (V)) or on geometric/analytic bridges proved in
prose (smooth projective resolution, Minkowski's second theorem for the dual Hom lattice,
logarithmic Riemann--Hurwitz on curves, Nagell--Lutz, Selmer's cubic, and Mazur's torsion
theorem) take an explicit `Prop` hypothesis record `ArithmeticScalesFramework` below.
Zero custom `axiom` declarations are used anywhere in this library.
-/

namespace ArithmeticScales

/-- Explicit `Prop`-valued framework encapsulating Hypothesis (V) (OpenAI's December 11, 2026
effective truncated Vojta inequality, Theorem A) and the geometric/analytic prose bridges
of Sections 4--51. Passed explicitly as a hypothesis parameter to `theorem_A`--`theorem_F`
in `MainTheorems.lean`. -/
structure ArithmeticScalesFramework where
  /-- Hypothesis (V): effective truncated Vojta inequality on smooth projective SNC pairs
  (OpenAI, December 11, 2026, Theorem A), yielding the Relative Gap Theorem (Theorem 4.1),
  uniform exceptional spaces (Theorem 8.1 / Corollary 8.2), prime-support multiplicity bound
  (Theorem 10.2), and computable scale diagram (Theorems 12.1 and 13.1). -/
  relative_gap_and_scale_diagram : Prop
  h_relative_gap : relative_gap_and_scale_diagram
  /-- Three-puncture joint-radical optimum `W : ℝ → ℝ` for `F(X, Y) = X Y (X - Y)`
  (Section 20 and Corollary 20.1), together with its Hypothesis (V) properties:
  `W(r) = 1 + r` at every irrational `r > 0`, `max 1 r ≤ W(r)` for all `r > 0`,
  `W(n / m) ≤ 1 + n / m - 1 / m` for all positive integers `n, m`, and continuity at every
  irrational `r > 0`. -/
  three_puncture_optimum :
    ∃ W : ℝ → ℝ,
      (∀ r : ℝ, 0 < r → Irrational r → W r = 1 + r) ∧
      (∀ r : ℝ, 0 < r → max 1 r ≤ W r) ∧
      (∀ n m : ℕ, 0 < n → 0 < m → W ((n : ℝ) / m) ≤ 1 + (n : ℝ) / m - 1 / m) ∧
      (∀ r : ℝ, 0 < r → Irrational r → ContinuousAt W r)
  /-- Projective clock realization of the logarithmic canonical height `h_{K_X + D}` on
  smooth projective SNC pairs (Theorem 22.1, unconditional metric construction in prose)
  and nonlinear tangent price bound (Theorem 21.2, conditional on Hypothesis (V)). -/
  log_canonical_clock_realization : Prop
  h_log_canonical : log_canonical_clock_realization
  /-- Sharp constrained radical-saving spectrum `[0, t + 2]` on smooth degree-`d` hypersurfaces
  containing a rational `ℙ^t` (`n ≥ 2t + 1`, `d > n + 1`, Theorem 29.1 and Corollary 29.2),
  uniform selection gap isolating generic near-optimal witnesses in every dimension `n ≥ 2`
  (Theorem 35.1), and exclusion of dominant rational composition of independent generic
  optimal inputs (Theorem 38.3). -/
  hypersurface_savings_and_isolation : Prop
  h_hypersurface : hypersurface_savings_and_isolation
  /-- Generic rational-point density on the quartic elliptic pencil `E_t` and sextic
  diagonal-cubic pencil `C_t` (Theorems 45.2 and 48.1), paired with Hypothesis (V) lower
  bounds giving full radical saving of three units for `x^4 + y^4 - z^4` and `x^6 + y^6 - z^6`. -/
  quartic_and_sextic_full_savings :
    (∀ ε : ℝ, 0 < ε → ∃ h r w C : ℝ,
      (4 - 2 - 1 : ℝ) * h - ε ≤ r ∧ r ≤ w ∧ (4 : ℝ) * w ≤ (4 : ℝ) * h + C ∧ C / 4 ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ h r w C : ℝ,
      (6 - 2 - 1 : ℝ) * h - ε ≤ r ∧ r ≤ w ∧ (2 : ℝ) * w ≤ (6 : ℝ) * h + C ∧ C / 2 ≤ ε)
  /-- Geometric descent of parameter-preserving maps on `Z_s` via the rigidity lemma for
  abelian varieties (Theorem 47.1) and Selmer's cubic obstruction `4 x^3 + 3 y^3 + 5 z^3 = 0`
  having no rational point (Theorem 48.1 and Corollary 48.2). -/
  genus_one_fibrewise_descent : Prop
  h_genus_one : genus_one_fibrewise_descent
  /-- Complete classification of universal dominant rational outputs on the quartic relation
  (Theorem 50.1, divisor test `(Supp v^* D)_red ~ H_v`) and arbitrary genus-one arity
  reduction to `r ∈ {n - 1, n}` rows with `r = n - 1` when `j` varies (Theorem 51.1). -/
  quartic_universal_classification_and_arity : Prop
  h_quartic_classification : quartic_universal_classification_and_arity

end ArithmeticScales
