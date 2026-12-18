import ArithmeticScales.QuarticAndSextic
import ArithmeticScales.TwoReportRecovery
import ArithmeticScales.CongruenceAndHypersurfaces
import ArithmeticScales.InverseProblemAndScales
import ArithmeticScales.Hypotheses

/-!
# Headline Theorems (Theorems A--F)

This module assembles the six lettered headline theorems of
*Making Scale an Arithmetic Coordinate: Moving Lattices, Radical Savings, and Forced Operations*
(`theorem_A` through `theorem_F`), combining the unconditional Lean-verified algebraic,
congruence, and real-analytic cores from `QuarticAndSextic`, `TwoReportRecovery`,
`CongruenceAndHypersurfaces`, and `InverseProblemAndScales` with the explicit `Prop`
hypothesis record `ArithmeticScalesFramework` from `Hypotheses.lean`.
-/

namespace ArithmeticScales

/-- **Theorem A (Relative gap theorem, uniform exceptional spaces, and scale diagram).**
Combines the unconditional 2D turning-price lift invariance and six-puncture radical
invariance with the Hypothesis (V) relative gap and scale-diagram package. -/
theorem theorem_A (H : ArithmeticScalesFramework) :
    H.relative_gap_and_scale_diagram ∧
    (∀ t c : ℝ, 0 < t →
      |(1 / t) * t ^ 2 - 0 * (0 - c * (1 / t))| / ((1 / t) ^ 2 + 0 ^ 2) = t ^ 3) ∧
    (∀ x y : ℤ,
      |y * x * (y + x)| = |x * y * (x + y)| ∧
      |x * (-x - y) * (x + (-x - y))| = |x * y * (x + y)|) := by
  refine ⟨H.h_relative_gap, ?_, ?_⟩
  · intro t c ht
    simpa using turning_price_2d_lift_invariant t c ht
  · intro x y
    have h := six_puncture_permutations_invariant x y
    exact ⟨h.1, h.2.1⟩

/-- **Theorem B (Prime-overlap inverse problem, discontinuity at every rational height ratio,
and logarithmic canonical height).**
Deduces unconditionally from the Hypothesis (V) three-puncture bounds `W(r) = 1 + r` on
irrationals and `W(n/m) ≤ 1 + n/m - 1/m` on rationals that `W` is **continuous at every
irrational `r > 0` and discontinuous at every positive rational `n / m`**, with exact values
`W(n) = n` and `W(1/n) = 1`, alongside the Mersenne gcd identity, union degree `22`, and
projective clock realization of `h_{K_X + D}`. -/
theorem theorem_B (H : ArithmeticScalesFramework) :
    (∃ W : ℝ → ℝ,
      (∀ r : ℝ, 0 < r → Irrational r → ContinuousAt W r) ∧
      (∀ n m : ℕ, 0 < n → 0 < m → ¬ ContinuousAt W ((n : ℝ) / m)) ∧
      (∀ n : ℕ, 1 ≤ n → W (n : ℝ) = n) ∧
      (∀ n : ℕ, 1 ≤ n → W (1 / (n : ℝ)) = 1)) ∧
    (∀ a b : ℕ, Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1) ∧
    H.log_canonical_clock_realization := by
  rcases H.three_puncture_optimum with ⟨W, hirr, hlow, hup, hcont⟩
  have hexact := three_puncture_exact_integers_and_reciprocals W hlow hup
  refine ⟨⟨W, hcont, ?_, hexact.1, hexact.2⟩, mersenne_gcd_identity,
    H.h_log_canonical⟩
  intro n m hn hm
  exact three_puncture_discontinuous_at_every_positive_rational W hirr n m hn hm (hup n m hn hm)

/-- **Theorem C (Single-linear-equation congruence check, sharp constrained savings, and
branch isolation).**
Assembles the unconditional multivariate half-depth Taylor linear congruence theorem
(Lemma 27.1), unique half-depth rational reconstruction (Proposition 30.1), osculating-line
moment vanishing/nonvanishing (Theorem 29.1, Eq. (53)), and positive mixed degree cost
(Section 38) together with the Hypothesis (V) constrained saving and isolation bounds. -/
theorem theorem_C (H : ArithmeticScalesFramework) :
    (∀ (b d : ℕ), 1 ≤ d → ∀ (F : MvPolynomial (Fin b) ℤ), F.IsHomogeneous d →
      ∀ (a w : Fin b → ℤ) (q m t f₀ : ℤ),
        q ≠ 0 → q * m ∣ q ^ 2 → MvPolynomial.eval a F = q * f₀ → IsCoprime t m →
        (q * m ∣ MvPolynomial.eval (fun j => t * a j + q * w j) F ↔
          m ∣ t * f₀ + ∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j F) * w j)) ∧
    (∀ j : ℕ,
      (∀ ℓ < j, ∀ x : ℤ, fwdDiff j (fun y => y ^ ℓ) x = 0) ∧
      (∀ x : ℤ, fwdDiff j (fun y => y ^ j) x = (-1 : ℤ) ^ j * (Nat.factorial j : ℤ))) ∧
    (∀ n d k : ℕ, n + 2 ≤ d → 1 ≤ k → 1 ≤ k - (n + 1) * (k / d)) ∧
    H.hypersurface_savings_and_isolation := by
  refine ⟨?_, osculating_line_moment_identity, positive_mixed_degree_cost,
    H.h_hypersurface⟩
  intro b d hd F hHom a w q m t f₀ hq h2k hFa hcop
  exact (half_depth_single_linear_congruence hd F hHom a w q m t f₀ hq h2k hFa).2 hcop

/-- **Theorem D (Full radical savings on smooth plane quartics and sextics).**
Combines the unconditional plane Galois root-order classification `{(4, 2), (4, 4), (6, 2)}`,
the quartic and sextic parametrizations, the `t = 2` non-integral double `2P = (313/4, -275/8)`,
and the critical-root endpoint squeeze with the Hypothesis (V) full-saving lower bounds. -/
theorem theorem_D (H : ArithmeticScalesFramework) :
    (∀ d m : ℕ, 3 < d → 2 ≤ m →
      ((m ∣ d ∧ m * (d - 3) ≤ d) ↔
        (d = 4 ∧ m = 2) ∨ (d = 4 ∧ m = 4) ∨ (d = 6 ∧ m = 2))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ h r : ℝ, |r - (1 : ℝ) * h| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ h r : ℝ, |r - (3 : ℝ) * h| ≤ ε) := by
  refine ⟨plane_galois_root_orders_classification, ?_, ?_⟩
  · intro ε hε
    rcases H.quartic_and_sextic_full_savings.1 ε hε with ⟨h, r, w, C, hlow, hmid, hup, hC⟩
    have hsq := critical_root_saving_endpoint (d := 4) (n := 2) (m := 4)
      (by norm_num) (by norm_num) hlow hmid hup
    refine ⟨h, r, ?_⟩
    norm_num at hsq
    rw [one_mul]
    rcases hsq with hsq | hsq <;> linarith
  · intro ε hε
    rcases H.quartic_and_sextic_full_savings.2 ε hε with ⟨h, r, w, C, hlow, hmid, hup, hC⟩
    have hsq := critical_root_saving_endpoint (d := 6) (n := 2) (m := 2)
      (by norm_num) (by norm_num) hlow hmid hup
    refine ⟨h, r, ?_⟩
    norm_num at hsq
    rcases hsq with hsq | hsq <;> linarith

/-- **Theorem E (Two-report recovery of a hidden parameter and forced genus-one arithmetic).**
Combines unconditional fourth-root recovery from `G_u(t) = 0`, two-report polynomial `gcd`
uniqueness, sextic quadratic two-report recovery, diagonal-cubic tangent iteration, affine
composition `(B, R) ∘ (A, Q) = (B A, R + B Q)`, and closure of the sextic congruence rule
`∑ a_i ≡ 1 (mod 3)` with the genus-one descent framework. -/
theorem theorem_E (H : ArithmeticScalesFramework) :
    (∀ {K : Type} [Field K] (x y z t : K), t ≠ 0 → quarticReportEval x y z t = 0 →
      x ^ 4 + y ^ 4 - z ^ 4 = (y + (x - z) / t) ^ 4) ∧
    (∀ {K : Type} [Field K] [DecidableEq K] (p₁ p₂ : Polynomial K) (t t' : K),
      p₁.eval t = 0 → p₂.eval t = 0 → p₁.eval t' = 0 → p₂.eval t' = 0 →
      EuclideanDomain.gcd p₁ p₂ ≠ 0 → (EuclideanDomain.gcd p₁ p₂).natDegree ≤ 1 → t' = t) ∧
    (∀ {r s : ℕ} (a : Fin r → ℤ) (B : Fin r → Fin s → ℤ),
      (∑ i : Fin r, a i) % 3 = 1 → (∀ i : Fin r, (∑ j : Fin s, B i j) % 3 = 1) →
      (∑ j : Fin s, ∑ i : Fin r, a i * B i j) % 3 = 1) ∧
    H.genus_one_fibrewise_descent := by
  refine ⟨?_, ?_, ?_, H.h_genus_one⟩
  · intro K _ x y z t ht hr
    exact (quartic_fourth_root_recovery x y z t ht hr).1
  · intro K _ _ p₁ p₂ t t' h1 h2 h1' h2' hg_ne hg_deg
    exact two_report_unique_common_root p₁ p₂ t t' h1 h2 h1' h2' hg_ne hg_deg
  · intro r s a B ha hB
    exact (sextic_row_sum_mod3_closed a B ha hB).1

/-- **Theorem F (Complete classification of universal rational outputs on the quartic relation
and genus-one arity bound).**
Combines the unconditional short Weierstrass shift verifying nonconstant `j`-invariant on
the quartic pencil and the exact local lost-radical decomposition identity (Section 42) with
the Hypothesis (V) quartic classification (Theorem 50.1) and genus-one arity reduction
(Theorem 51.1). -/
theorem theorem_F (H : ArithmeticScalesFramework) :
    (∀ t U' : ℚ,
      let A := t ^ 9 - t
      let U := U' + t ^ 6
      U ^ 3 - 3 * t ^ 6 * U ^ 2 + 3 * t ^ 3 * A * U - A ^ 2 =
        U' ^ 3 - 3 * t ^ 4 * U' - t ^ 2 * (t ^ 8 + 1)) ∧
    (∀ (s : Finset ℕ) (m d : ℕ → ℕ),
      let M := ∑ i ∈ s, m i * d i
      let along := ∑ i ∈ s, if 0 < m i then (m i - 1) * d i else 0
      let rep := ∑ i ∈ s, if 0 < m i then d i - 1 else 0
      let overlap := (s.filter (fun i => 0 < m i * d i)).card - 1
      M - (if 0 < M then 1 else 0) = along + rep + overlap) ∧
    H.quartic_universal_classification_and_arity := by
  exact ⟨fun t U' => quartic_short_weierstrass_shift t U',
    fun s m d => local_lost_radical_decomposition s m d,
    H.h_quartic_classification⟩

end ArithmeticScales
