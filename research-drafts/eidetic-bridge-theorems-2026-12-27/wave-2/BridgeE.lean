import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge Theorem E (& Metric Chebyshev-Radius Duality of Bridge Theorem A(3))

**Authors:** Jason Gray and Nick Etz (formalized in Lean 4.36.0 with AI assistance).
**Source:** *The Architecture of Walls*, Chapter 5 §5.1 (Bridge Theorem A(3)) & §5.5 (Bridge Theorem E),
and `eidetic-invention.md` §8.

We prove:
1. **Single-Ray Quartic Residual-Freedom Planting (Bridge Theorem E(2)):**
   Over ANY commutative ring `R`, for `deltaA a x y h z0 w1 := 2 * h ^ 2 * (z0 - a * h) ^ 2`
   evaluated along the ray `(r + t * dx, 1 + t * dy, t * dh, t * dz0, t * dw1)`:
   - `deltaA_ray_expansion`: `deltaA` equals `t ^ 4 * (2 * dh ^ 2 * (dz0 - a * dh) ^ 2)` identically.
   - `deltaA_poly_coeff_lt_four`: as a formal polynomial in `Polynomial R`, the coefficients at
     orders `t^0, t^1, t^2, t^3` vanish identically in EVERY direction `(dx, dy, dh, dz0, dw1)`.
   - `deltaA_ray_vanishes_on_kernel` & `deltaA_poly_coeff_four_on_kernel`: even at order `t^4`,
     `deltaA` vanishes identically on the entire Hessian kernel `dh = 0`.
   - `quarticF_ray_pell_two_jet`: along any Pell ray `r ^ 2 = 2`, the full quartic `F_a` agrees with
     `F_0` through order `t^3` and has exact 2-jet `2 * (2 * r * dx - 4 * dy) ^ 2 + 2 * dh ^ 2`,
     independent of `a`.

2. **Rank-1 vs. Rank-2 Quadratic-Guard Collapse (Bridge Theorem E(3)):**
   - `rank1_quad_guard_iff` & `rank1_dot_guard_iff`: over any strictly ordered ring (hence any
     ordered field), for `0 ≤ c`, `(u * x) ^ 2 ≥ c ^ 2 ↔ (u * x ≥ c ∨ u * x ≤ -c)` (and likewise
     for the inner product `(u ⬝ᵥ x) ^ 2 ≥ c ^ 2`), splitting a rank-1 guard into 2 linear
     half-spaces.
   - `parabola_mul_encoding` & `parabola_guard_encodes_mul`: over ANY commutative ring `R`,
     `2 * a * b = (a + b) ^ 2 - a ^ 2 - b ^ 2`, so the rank-2 parabola `x = y ^ 2` linearly encodes
     multiplication.

3. **Metric Chebyshev-Radius Selection Duality (Bridge Theorem A(3)):**
   For any pseudometric space `(M, d)`, reading map `q : X → M`, and nonempty finite set `e : Finset X`:
   - `chebRad_le_of_common_witness`: if a noise radius `η` admits a common witness `z : M` with
     `∀ x ∈ e, dist z (q x) ≤ η`, then `chebRad q e he ≤ η`.
   - `no_common_witness_of_lt_chebRad`: if `η < chebRad q e he`, then NO single noisy reading
     `z : M` can lie within `η` of every `q x` (`x ∈ e`) simultaneously.
   - `exists_common_witness_of_chebRad_lt`: if `chebRad q e he < η`, then there EXISTS a noisy
     reading `z : M` within `η` of every `q x` (`x ∈ e`) simultaneously.
   - `no_robust_selector_of_chebRad_lt`: consequently, for any defeating group `e` and any
     `η > chebRad q e he`, NO selector `sel : M → A` (even non-computable) can succeed robustly
     at noise radius `η`.
   - `dist_le_two_mul_chebRad`: exact half-diameter lower bound
     `dist (q x₁) (q x₂) ≤ 2 * chebRad q e he` for all `x₁, x₂ ∈ e`.
-/

namespace ArchitectureOfWalls.BridgeE

/-! ### Part 1: Single-Ray Quartic Residual-Freedom Planting (Bridge Theorem E(2)) -/

section QuarticPlanting

variable {R : Type*} [CommRing R]

/-- The quartic parameter perturbation `Δ_a(x, y, h, z0, w1) = 2 h² (z0 - a h)²`
from `eidetic-invention.md` §8 / Bridge Theorem E(2). -/
def deltaA (a _x _y h z0 _w1 : R) : R :=
  2 * h ^ 2 * (z0 - a * h) ^ 2

/-- The full single-ray quartic family `F_a(x, y, h, z0, w1)` from Bridge Theorem E(2). -/
def quarticF (a x y h z0 w1 : R) : R :=
  h ^ 4 + 2 * (x ^ 2 - 2 * y ^ 2 - h ^ 2) ^ 2 +
    2 * (z0 ^ 2 + w1 ^ 2 - y * h) ^ 2 + deltaA a x y h z0 w1

/-- **Bridge Theorem E(2), Ray Expansion:**
Over any commutative ring `R`, evaluating `Δ_a` along `(r + t*dx, 1 + t*dy, t*dh, t*dz0, t*dw1)`
factors out `t^4` identically:
`Δ_a(r + t*dx, 1 + t*dy, t*dh, t*dz0, t*dw1) = t^4 * (2 * dh^2 * (dz0 - a * dh)^2)`. -/
theorem deltaA_ray_expansion (a r t dx dy dh dz0 dw1 : R) :
    deltaA a (r + t * dx) (1 + t * dy) (t * dh) (t * dz0) (t * dw1) =
      t ^ 4 * (2 * dh ^ 2 * (dz0 - a * dh) ^ 2) := by
  unfold deltaA
  ring

/-- **Bridge Theorem E(2), Hessian-Kernel Order-4 Vanishing:**
On the entire Hessian kernel `dh = 0`, `Δ_a` vanishes identically along the ray (even at order `t^4`). -/
theorem deltaA_ray_vanishes_on_kernel (a r t dx dy dh dz0 dw1 : R) (hdh : dh = 0) :
    deltaA a (r + t * dx) (1 + t * dy) (t * dh) (t * dz0) (t * dw1) = 0 := by
  rw [deltaA_ray_expansion, hdh]
  ring

/-- Formal univariate polynomial `t ↦ Δ_a(r + t*dx, 1 + t*dy, t*dh, t*dz0, t*dw1)` in `Polynomial R`. -/
noncomputable def deltaARayPoly (a r dx dy dh dz0 dw1 : R) : Polynomial R :=
  deltaA (Polynomial.C a)
    (Polynomial.C r + Polynomial.X * Polynomial.C dx)
    (1 + Polynomial.X * Polynomial.C dy)
    (Polynomial.X * Polynomial.C dh)
    (Polynomial.X * Polynomial.C dz0)
    (Polynomial.X * Polynomial.C dw1)

/-- Exact monomial form of `deltaARayPoly` in `Polynomial R`. -/
theorem deltaARayPoly_eq_monomial (a r dx dy dh dz0 dw1 : R) :
    deltaARayPoly a r dx dy dh dz0 dw1 =
      Polynomial.C (2 * dh ^ 2 * (dz0 - a * dh) ^ 2) * Polynomial.X ^ 4 := by
  unfold deltaARayPoly
  rw [deltaA_ray_expansion]
  simp only [map_mul, map_pow, map_sub, map_ofNat]
  ring

/-- **Bridge Theorem E(2), Exact 3-Jet Vanishing:**
In every direction `(dx, dy, dh, dz0, dw1)`, all coefficients of `Δ_a` at orders `k < 4`
(`t^0, t^1, t^2, t^3`) are identically zero. -/
theorem deltaA_poly_coeff_lt_four (a r dx dy dh dz0 dw1 : R) {k : ℕ} (hk : k < 4) :
    (deltaARayPoly a r dx dy dh dz0 dw1).coeff k = 0 := by
  rw [deltaARayPoly_eq_monomial, Polynomial.coeff_C_mul_X_pow]
  have hne : k ≠ 4 := Nat.ne_of_lt hk
  simp [hne]

/-- Exact order-4 coefficient of `Δ_a` along any ray. -/
theorem deltaA_poly_coeff_four (a r dx dy dh dz0 dw1 : R) :
    (deltaARayPoly a r dx dy dh dz0 dw1).coeff 4 = 2 * dh ^ 2 * (dz0 - a * dh) ^ 2 := by
  rw [deltaARayPoly_eq_monomial, Polynomial.coeff_C_mul_X_pow]
  simp

/-- On the Hessian kernel `dh = 0`, even the order-4 coefficient of `Δ_a` vanishes identically. -/
theorem deltaA_poly_coeff_four_on_kernel (a r dx dy dh dz0 dw1 : R) (hdh : dh = 0) :
    (deltaARayPoly a r dx dy dh dz0 dw1).coeff 4 = 0 := by
  rw [deltaA_poly_coeff_four, hdh]
  ring

/-- Along any Pell ray `r^2 = 2`, the full quartic `F_a` satisfies the exact Taylor split
`F_a(p + t d) = t^2 * (2*(2*r*dx - 4*dy)^2 + 2*dh^2) + t^3 * (...) + t^4 * (...)`,
so its 0-jet, 1-jet, 2-jet, and 3-jet are completely independent of `a`. -/
theorem quarticF_ray_pell_split (a r t dx dy dh dz0 dw1 : R) (hr : r ^ 2 = 2) :
    quarticF a (r + t * dx) (1 + t * dy) (t * dh) (t * dz0) (t * dw1) =
      t ^ 2 * (2 * (2 * r * dx - 4 * dy) ^ 2 + 2 * dh ^ 2) +
      t ^ 3 * (4 * (2 * r * dx - 4 * dy) * (dx ^ 2 - 2 * dy ^ 2 - dh ^ 2) -
               4 * dh * (dz0 ^ 2 + dw1 ^ 2 - dy * dh)) +
      t ^ 4 * (dh ^ 4 + 2 * (dx ^ 2 - 2 * dy ^ 2 - dh ^ 2) ^ 2 +
               2 * (dz0 ^ 2 + dw1 ^ 2 - dy * dh) ^ 2 +
               2 * dh ^ 2 * (dz0 - a * dh) ^ 2) := by
  unfold quarticF deltaA
  have h1 : (r + t * dx) ^ 2 - 2 * (1 + t * dy) ^ 2 - (t * dh) ^ 2 =
      t * (2 * r * dx - 4 * dy) + t ^ 2 * (dx ^ 2 - 2 * dy ^ 2 - dh ^ 2) := by
    calc (r + t * dx) ^ 2 - 2 * (1 + t * dy) ^ 2 - (t * dh) ^ 2
        = (r ^ 2 - 2) + t * (2 * r * dx - 4 * dy) +
          t ^ 2 * (dx ^ 2 - 2 * dy ^ 2 - dh ^ 2) := by ring
      _ = t * (2 * r * dx - 4 * dy) + t ^ 2 * (dx ^ 2 - 2 * dy ^ 2 - dh ^ 2) := by
          rw [hr]; ring
  rw [h1]
  ring

end QuarticPlanting

/-! ### Part 2: Rank-1 vs. Rank-2 Quadratic-Guard Collapse (Bridge Theorem E(3)) -/

section QuadraticGuardCollapse

/-- **Bridge Theorem E(3), Rank-1 Guard Collapse (Scalar Form):**
Over any strictly ordered commutative ring (in particular any ordered field `ℝ`, `ℚ`),
for `0 ≤ c`, the rank-1 quadratic guard `(u * x)^2 ≥ c^2` splits identically into the union of
two linear half-spaces `u * x ≥ c ∨ u * x ≤ -c`. -/
theorem rank1_quad_guard_iff {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {c : F} (hc : 0 ≤ c) (u x : F) :
    (u * x) ^ 2 ≥ c ^ 2 ↔ (u * x ≥ c ∨ u * x ≤ -c) := by
  constructor
  · intro hsq
    have habs : |c| ≤ |u * x| := sq_le_sq.mp hsq
    rw [abs_of_nonneg hc] at habs
    rcases le_total 0 (u * x) with hnonneg | hnonpos
    · left
      rwa [abs_of_nonneg hnonneg] at habs
    · right
      rw [abs_of_nonpos hnonpos] at habs
      linarith
  · rintro (hge | hle)
    · have habs : |c| ≤ |u * x| := by
        rw [abs_of_nonneg hc, abs_of_nonneg (le_trans hc hge)]
        exact hge
      exact sq_le_sq.mpr habs
    · have hnonpos : u * x ≤ 0 := by linarith
      have habs : |c| ≤ |u * x| := by
        rw [abs_of_nonneg hc, abs_of_nonpos hnonpos]
        linarith
      exact sq_le_sq.mpr habs

/-- **Bridge Theorem E(3), Rank-1 Guard Collapse (Vector / Dot-Product Form):**
For any vectors `u, x : ι → F` over an ordered ring/field and `0 ≤ c`, the rank-1 quadratic guard
`(u ⬝ᵥ x)^2 ≥ c^2` decomposes into two linear half-spaces `{u ⬝ᵥ x ≥ c} ∪ {u ⬝ᵥ x ≤ -c}`. -/
theorem rank1_dot_guard_iff {ι F : Type*} [Fintype ι] [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {c : F} (hc : 0 ≤ c) (u x : ι → F) :
    (dotProduct u x) ^ 2 ≥ c ^ 2 ↔ (dotProduct u x ≥ c ∨ dotProduct u x ≤ -c) := by
  simpa using rank1_quad_guard_iff hc (1 : F) (dotProduct u x)

/-- **Bridge Theorem E(3), Rank-2 Parabola Multiplication Encoding:**
Over any commutative ring `R`, polarization on the parabola `x = y^2` linearly encodes
multiplication via `2 * a * b = (a + b)^2 - a^2 - b^2`. -/
theorem parabola_mul_encoding {R : Type*} [CommRing R] (a b : R) :
    2 * a * b = (a + b) ^ 2 - a ^ 2 - b ^ 2 := by
  ring

/-- Relational form on the rank-2 homogeneous quadratic guard `y^2 - x * z = 0` restricted to `z = 1`:
three points `(xa, a)`, `(xb, b)`, `(xab, a + b)` on the parabola linearly recover `2 * a * b`. -/
theorem parabola_guard_encodes_mul {R : Type*} [CommRing R] {xa xb xab a b : R}
    (ha : xa = a ^ 2) (hb : xb = b ^ 2) (hab : xab = (a + b) ^ 2) :
    2 * a * b = xab - xa - xb := by
  rw [ha, hb, hab]
  ring

end QuadraticGuardCollapse

/-! ### Part 3: Metric Chebyshev-Radius Selection Duality (Bridge Theorem A(3)) -/

section ChebyshevRadiusDuality

variable {X M A : Type*} [PseudoMetricSpace M]

/-- The covering radius of a finite nonempty set `e` under reading map `q : X → M`
centered at a candidate noisy reading `z : M`: `max_{x ∈ e} dist z (q x)`. -/
noncomputable def coverRad (q : X → M) (e : Finset X) (he : e.Nonempty) (z : M) : ℝ :=
  e.sup' he (fun x => dist z (q x))

/-- The metric **Chebyshev radius** of `q(e)` in `(M, d)`:
`rad_Cheb(q(e)) := inf_{z ∈ M} max_{x ∈ e} dist z (q x)`. -/
noncomputable def chebRad (q : X → M) (e : Finset X) (he : e.Nonempty) : ℝ :=
  sInf (Set.range (coverRad q e he))

theorem coverRad_le_iff (q : X → M) (e : Finset X) (he : e.Nonempty) (z : M) (η : ℝ) :
    coverRad q e he z ≤ η ↔ ∀ x ∈ e, dist z (q x) ≤ η := by
  simp [coverRad]

theorem coverRad_nonneg (q : X → M) (e : Finset X) (he : e.Nonempty) (z : M) :
    0 ≤ coverRad q e he z := by
  obtain ⟨x₀, hx₀⟩ := he
  exact le_trans dist_nonneg (Finset.le_sup' (f := fun x => dist z (q x)) hx₀)

theorem bddBelow_range_coverRad (q : X → M) (e : Finset X) (he : e.Nonempty) :
    BddBelow (Set.range (coverRad q e he)) := by
  refine ⟨0, ?_⟩
  rintro r ⟨z, rfl⟩
  exact coverRad_nonneg q e he z

theorem nonempty_range_coverRad (q : X → M) (e : Finset X) (he : e.Nonempty) :
    (Set.range (coverRad q e he)).Nonempty := by
  have ⟨x₀, _⟩ := he
  exact ⟨coverRad q e he (q x₀), q x₀, rfl⟩

/-- The Chebyshev radius of any finite nonempty set is nonnegative. -/
theorem chebRad_nonneg (q : X → M) (e : Finset X) (he : e.Nonempty) :
    0 ≤ chebRad q e he := by
  apply le_csInf (nonempty_range_coverRad q e he)
  rintro r ⟨z, rfl⟩
  exact coverRad_nonneg q e he z

/-- **Bridge Theorem A(3), Common-Witness Lower Bound:**
If a noise radius `η` admits a common witness `z : M` within `η` of every `q x` (`x ∈ e`),
then `chebRad q e he ≤ η`. -/
theorem chebRad_le_of_common_witness (q : X → M) (e : Finset X) (he : e.Nonempty) {η : ℝ}
    (hw : ∃ z : M, ∀ x ∈ e, dist z (q x) ≤ η) :
    chebRad q e he ≤ η := by
  obtain ⟨z, hz⟩ := hw
  have hcz : coverRad q e he z ≤ η := (coverRad_le_iff q e he z η).mpr hz
  exact le_trans (csInf_le (bddBelow_range_coverRad q e he) ⟨z, rfl⟩) hcz

/-- **Bridge Theorem A(3), Sub-Chebyshev Separation:**
If `η < chebRad q e he`, then NO single noisy reading `z : M` can simultaneously lie within
distance `η` of every member of `e` (every `z` misses at least one `x ∈ e`). -/
theorem no_common_witness_of_lt_chebRad (q : X → M) (e : Finset X) (he : e.Nonempty) {η : ℝ}
    (hη : η < chebRad q e he) :
    ¬ ∃ z : M, ∀ x ∈ e, dist z (q x) ≤ η := by
  intro hw
  have hle : chebRad q e he ≤ η := chebRad_le_of_common_witness q e he hw
  linarith

/-- Equivalent universal form of `no_common_witness_of_lt_chebRad`:
for every `z : M`, there exists `x ∈ e` with `η < dist z (q x)`. -/
theorem forall_exists_far_of_lt_chebRad (q : X → M) (e : Finset X) (he : e.Nonempty) {η : ℝ}
    (hη : η < chebRad q e he) (z : M) :
    ∃ x ∈ e, η < dist z (q x) := by
  by_contra h
  push Not at h
  exact no_common_witness_of_lt_chebRad q e he hη ⟨z, h⟩

/-- **Bridge Theorem A(3), Super-Chebyshev Confusion Witness:**
If `chebRad q e he < η`, then there EXISTS a single noisy reading `z : M` within `η` of every
point `q x` (`x ∈ e`) simultaneously (in fact strictly within `η`). -/
theorem exists_common_witness_of_chebRad_lt (q : X → M) (e : Finset X) (he : e.Nonempty) {η : ℝ}
    (hη : chebRad q e he < η) :
    ∃ z : M, ∀ x ∈ e, dist z (q x) ≤ η := by
  rw [chebRad, csInf_lt_iff (bddBelow_range_coverRad q e he) (nonempty_range_coverRad q e he)] at hη
  rcases hη with ⟨r, ⟨z, rfl⟩, hrz⟩
  refine ⟨z, ?_⟩
  exact (coverRad_le_iff q e he z η).mp (le_of_lt hrz)

/-- **Bridge Theorem A(3), Unconditional No-Selector Obstruction Above Chebyshev Radius:**
If `e` defeats every action (`∀ a : A, ∃ x ∈ e, a ∉ G x`) and `chebRad q e he < η`, then NO
selector `sel : M → A` (even arbitrary / non-computable) can guarantee `sel z ∈ G x` for every
`x ∈ e` and every perturbed reading `z` with `dist z (q x) ≤ η`. -/
theorem no_robust_selector_of_chebRad_lt (G : X → Set A) (q : X → M) (e : Finset X)
    (he : e.Nonempty) {η : ℝ}
    (hdef : ∀ a : A, ∃ x ∈ e, a ∉ G x)
    (hη : chebRad q e he < η) :
    ¬ ∃ sel : M → A, ∀ x ∈ e, ∀ z : M, dist z (q x) ≤ η → sel z ∈ G x := by
  rintro ⟨sel, hsel⟩
  obtain ⟨z, hz⟩ := exists_common_witness_of_chebRad_lt q e he hη
  obtain ⟨x, hxe, hnot⟩ := hdef (sel z)
  exact hnot (hsel x hxe z (hz x hxe))

/-- **Bridge Theorem A(3), Robust Selector Existence Below Defeating Threshold:**
Conversely, if every ball fiber `{x | dist z (q x) ≤ η}` shares a common admissible action
(in particular whenever `η` lies strictly below the Chebyshev radius of every defeating group on a
finite domain), then a robust selector `sel : M → A` exists. -/
theorem exists_robust_selector_of_nonempty_fibers (G : X → Set A) (q : X → M) (η : ℝ)
    (hfib : ∀ z : M, ∃ a : A, ∀ x : X, dist z (q x) ≤ η → a ∈ G x) :
    ∃ sel : M → A, ∀ x : X, ∀ z : M, dist z (q x) ≤ η → sel z ∈ G x := by
  choose sel hsel using hfib
  exact ⟨sel, fun x z hz => hsel z x hz⟩

/-- **Half-Diameter Lower Bound:**
For any two points `x₁, x₂ ∈ e`, `dist (q x₁) (q x₂) ≤ 2 * chebRad q e he`, i.e.,
`(1 / 2) * diam(q(e)) ≤ rad_Cheb(q(e))`. -/
theorem dist_le_two_mul_chebRad (q : X → M) (e : Finset X) (he : e.Nonempty)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ e) (hx₂ : x₂ ∈ e) :
    dist (q x₁) (q x₂) ≤ 2 * chebRad q e he := by
  have hle : ∀ z : M, dist (q x₁) (q x₂) / 2 ≤ coverRad q e he z := by
    intro z
    have h1 : dist z (q x₁) ≤ coverRad q e he z :=
      Finset.le_sup' (f := fun x => dist z (q x)) hx₁
    have h2 : dist z (q x₂) ≤ coverRad q e he z :=
      Finset.le_sup' (f := fun x => dist z (q x)) hx₂
    have htri : dist (q x₁) (q x₂) ≤ dist (q x₁) z + dist z (q x₂) := dist_triangle _ _ _
    rw [dist_comm (q x₁) z] at htri
    linarith
  have hinf : dist (q x₁) (q x₂) / 2 ≤ chebRad q e he := by
    apply le_csInf (nonempty_range_coverRad q e he)
    rintro r ⟨z, rfl⟩
    exact hle z
  linarith

end ChebyshevRadiusDuality

end ArchitectureOfWalls.BridgeE
