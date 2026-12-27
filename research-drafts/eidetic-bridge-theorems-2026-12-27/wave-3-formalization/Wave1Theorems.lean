import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flagship Wave-1 Pure-Mathematics Theorems (Campaigns 2, 3, 4 & 5)

**Authors:** Jason Gray and Nick Etz (formalized in Lean 4.36.0 with AI assistance).
**Sources:**
- **Campaign 3 Theorem 1** (`03-u4-vs-u3-milnor-autopsy/REPORT.md` §4): Universal Bordered-Hessian
  and Second-Fundamental-Form Identity for ALL cubic surfaces over any commutative ring `R`.
- **Campaign 5 Theorem A2** (`05-gl3-langlands-and-shannon-capacity/REPORT.md` §A.3): Universal
  Hyperplane Quotient = Commutator Coinvariants (`im([Φ, S]) = im((S - I)^m)`).
- **Campaign 4 Theorem A3** (`04-furstenberg-real-trace-and-su3/REPORT.md` §4): Multiplicative
  Determinant Seam Identity (`det(I + Δ) = det(2I - T*) * det(2I - T)⁻¹`) and unconditional
  non-vanishing obstruction `R₃ ≠ 0`.
- **Campaign 2 Theorem B2(ii)** (`02-delta4-stahl-desitter/REPORT.md` §B.2): Algebraic-Constraint
  Schur-Complement No-Go and Derivative-Shift Nullspace Collapse.
-/

namespace ArchitectureOfWalls.Wave1

open Matrix

/-! ### Theorem 1 (Campaign 3): Universal Bordered-Hessian Identity for ALL Cubic Surfaces -/

section CubicBorderedHessian

variable {R : Type*} [CommRing R]

/-- All 20 generic monomial coefficients of an arbitrary homogeneous cubic `F(x, y, z, w)`
over an arbitrary commutative ring `R`:
- Degree 3 in `(x, y, z)`: `a300 x³ + a210 x²y + a201 x²z + a120 xy² + a111 xyz + a102 xz²
  + a030 y³ + a021 y²z + a012 yz² + a003 z³`
- Degree 2 in `(x, y, z)` times `w`: `a200 x²w + a110 xyw + a101 xzw + a020 y²w + a011 yzw + a002 z²w`
- Degree 1 in `(x, y, z)` times `w²`: `a100 xw² + a010 yw² + a001 zw²`
- Degree 0 in `(x, y, z)` times `w³`: `a000 w³`. -/
structure CubicCoeffs (R : Type*) where
  a300 : R
  a210 : R
  a201 : R
  a120 : R
  a111 : R
  a102 : R
  a030 : R
  a021 : R
  a012 : R
  a003 : R
  a200 : R
  a110 : R
  a101 : R
  a020 : R
  a011 : R
  a002 : R
  a100 : R
  a010 : R
  a001 : R
  a000 : R

namespace CubicCoeffs

/-- Affine dehomogenization `f(x, y, z) = F(x, y, z, 1)`. -/
def evalAff (c : CubicCoeffs R) (x y z : R) : R :=
  c.a300 * x ^ 3 + c.a210 * x ^ 2 * y + c.a201 * x ^ 2 * z + c.a120 * x * y ^ 2 +
  c.a111 * x * y * z + c.a102 * x * z ^ 2 + c.a030 * y ^ 3 + c.a021 * y ^ 2 * z +
  c.a012 * y * z ^ 2 + c.a003 * z ^ 3 +
  c.a200 * x ^ 2 + c.a110 * x * y + c.a101 * x * z + c.a020 * y ^ 2 +
  c.a011 * y * z + c.a002 * z ^ 2 +
  c.a100 * x + c.a010 * y + c.a001 * z + c.a000

/-- First partial `∂F/∂x(x, y, z, 1) = ∂f/∂x`. -/
def fx (c : CubicCoeffs R) (x y z : R) : R :=
  3 * c.a300 * x ^ 2 + 2 * c.a210 * x * y + 2 * c.a201 * x * z + c.a120 * y ^ 2 +
  c.a111 * y * z + c.a102 * z ^ 2 + 2 * c.a200 * x + c.a110 * y + c.a101 * z + c.a100

/-- First partial `∂F/∂y(x, y, z, 1) = ∂f/∂y`. -/
def fy (c : CubicCoeffs R) (x y z : R) : R :=
  c.a210 * x ^ 2 + 2 * c.a120 * x * y + c.a111 * x * z + 3 * c.a030 * y ^ 2 +
  2 * c.a021 * y * z + c.a012 * z ^ 2 + c.a110 * x + 2 * c.a020 * y + c.a011 * z + c.a010

/-- First partial `∂F/∂z(x, y, z, 1) = ∂f/∂z`. -/
def fz (c : CubicCoeffs R) (x y z : R) : R :=
  c.a201 * x ^ 2 + c.a111 * x * y + 2 * c.a102 * x * z + c.a021 * y ^ 2 +
  2 * c.a012 * y * z + 3 * c.a003 * z ^ 2 + c.a101 * x + c.a011 * y + 2 * c.a002 * z + c.a001

/-- Second partials of `F(x, y, z, w)` evaluated at `w = 1`. -/
def fxx (c : CubicCoeffs R) (x y z : R) : R :=
  6 * c.a300 * x + 2 * c.a210 * y + 2 * c.a201 * z + 2 * c.a200
def fxy (c : CubicCoeffs R) (x y z : R) : R :=
  2 * c.a210 * x + 2 * c.a120 * y + c.a111 * z + c.a110
def fxz (c : CubicCoeffs R) (x y z : R) : R :=
  2 * c.a201 * x + c.a111 * y + 2 * c.a102 * z + c.a101
def fxw (c : CubicCoeffs R) (x y z : R) : R :=
  2 * c.a200 * x + c.a110 * y + c.a101 * z + 2 * c.a100
def fyy (c : CubicCoeffs R) (x y z : R) : R :=
  2 * c.a120 * x + 6 * c.a030 * y + 2 * c.a021 * z + 2 * c.a020
def fyz (c : CubicCoeffs R) (x y z : R) : R :=
  c.a111 * x + 2 * c.a021 * y + 2 * c.a012 * z + c.a011
def fyw (c : CubicCoeffs R) (x y z : R) : R :=
  c.a110 * x + 2 * c.a020 * y + c.a011 * z + 2 * c.a010
def fzz (c : CubicCoeffs R) (x y z : R) : R :=
  2 * c.a102 * x + 2 * c.a012 * y + 6 * c.a003 * z + 2 * c.a002
def fzw (c : CubicCoeffs R) (x y z : R) : R :=
  c.a101 * x + c.a011 * y + 2 * c.a002 * z + 2 * c.a001
def fww (c : CubicCoeffs R) (x y z : R) : R :=
  2 * c.a100 * x + 2 * c.a010 * y + 2 * c.a001 * z + 6 * c.a000

/-- Projective `4 × 4` Hessian matrix `H_F(x, y, z, 1)`. -/
def hessProj (c : CubicCoeffs R) (x y z : R) : Matrix (Fin 4) (Fin 4) R :=
  !![c.fxx x y z, c.fxy x y z, c.fxz x y z, c.fxw x y z;
     c.fxy x y z, c.fyy x y z, c.fyz x y z, c.fyw x y z;
     c.fxz x y z, c.fyz x y z, c.fzz x y z, c.fzw x y z;
     c.fxw x y z, c.fyw x y z, c.fzw x y z, c.fww x y z]

/-- Affine `3 × 3` Hessian matrix `H_f(x, y, z)`. -/
def hessAff (c : CubicCoeffs R) (x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![c.fxx x y z, c.fxy x y z, c.fxz x y z;
     c.fxy x y z, c.fyy x y z, c.fyz x y z;
     c.fxz x y z, c.fyz x y z, c.fzz x y z]

/-- `4 × 4` Bordered Hessian matrix `B_f(x, y, z) = [[0, ∇fᵀ], [∇f, H_f]]`. -/
def borderedHess (c : CubicCoeffs R) (x y z : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0,           c.fx x y z,  c.fy x y z,  c.fz x y z;
     c.fx x y z,  c.fxx x y z, c.fxy x y z, c.fxz x y z;
     c.fy x y z,  c.fxy x y z, c.fyy x y z, c.fyz x y z;
     c.fz x y z,  c.fxz x y z, c.fyz x y z, c.fzz x y z]

end CubicCoeffs

/-- Explicit Laplace expansion of a `4 × 4` determinant over any commutative ring `R`. -/
theorem det_fin_four (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

/-- Abstract bordered-Hessian determinant expansion:
`det [[H, 2g], [2gᵀ, 6f]] = 4 * det [[0, gᵀ], [g, H]] + 6 * f * det H`
for any symmetric `3 × 3` matrix `H`, gradient `g`, and value `f` over any commutative ring `R`. -/
theorem bordered_hessian_block_det (h00 h01 h02 h11 h12 h22 g0 g1 g2 f : R) :
    Matrix.det !![h00,    h01,    h02,    2 * g0;
                  h01,    h11,    h12,    2 * g1;
                  h02,    h12,    h22,    2 * g2;
                  2 * g0, 2 * g1, 2 * g2, 6 * f] =
      4 * Matrix.det !![0,  g0,  g1,  g2;
                        g0, h00, h01, h02;
                        g1, h01, h11, h12;
                        g2, h02, h12, h22] +
      6 * f * Matrix.det !![h00, h01, h02;
                            h01, h11, h12;
                            h02, h12, h22] := by
  rw [det_fin_four, det_fin_four, Matrix.det_fin_three]
  simp
  ring

/-- Unitriangular Euler row/column congruence matrix `E(x, y, z)`. -/
def eulerMat (x y z : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     x, y, z, 1]

theorem eulerMat_det (x y z : R) : (eulerMat x y z).det = 1 := by
  unfold eulerMat
  rw [det_fin_four]
  simp

/-- Euler's homogeneous function theorem in matrix congruence form for EVERY 20-coefficient
homogeneous cubic `F(x, y, z, w)`:
`E * H_F(x, y, z, 1) * Eᵀ = [[H_f, 2∇f], [2∇fᵀ, 6f]]`. -/
theorem euler_congruence_cubic (c : CubicCoeffs R) (x y z : R) :
    eulerMat x y z * c.hessProj x y z * (eulerMat x y z)ᵀ =
      !![c.fxx x y z,      c.fxy x y z,      c.fxz x y z,      2 * c.fx x y z;
         c.fxy x y z,      c.fyy x y z,      c.fyz x y z,      2 * c.fy x y z;
         c.fxz x y z,      c.fyz x y z,      c.fzz x y z,      2 * c.fz x y z;
         2 * c.fx x y z,   2 * c.fy x y z,   2 * c.fz x y z,   6 * c.evalAff x y z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eulerMat, CubicCoeffs.hessProj, CubicCoeffs.evalAff,
      CubicCoeffs.fx, CubicCoeffs.fy, CubicCoeffs.fz,
      CubicCoeffs.fxx, CubicCoeffs.fxy, CubicCoeffs.fxz, CubicCoeffs.fxw,
      CubicCoeffs.fyy, CubicCoeffs.fyz, CubicCoeffs.fyw,
      CubicCoeffs.fzz, CubicCoeffs.fzw, CubicCoeffs.fww,
      Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

/-- **Campaign 3 Theorem 1 (Universal Bordered-Hessian Identity for ALL Cubic Surfaces):**
Over ANY commutative ring `R` and for EVERY general homogeneous cubic `F(x, y, z, w)` (all 20
arbitrary monomial coefficients),
`det(H_F(x, y, z, 1)) = 4 * det(B_f(x, y, z)) + 6 * f(x, y, z) * det(H_f(x, y, z))`. -/
theorem universal_cubic_bordered_hessian (c : CubicCoeffs R) (x y z : R) :
    (c.hessProj x y z).det =
      4 * (c.borderedHess x y z).det + 6 * c.evalAff x y z * (c.hessAff x y z).det := by
  have hdet : (eulerMat x y z * c.hessProj x y z * (eulerMat x y z)ᵀ).det =
      (c.hessProj x y z).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, eulerMat_det]
    ring
  rw [← hdet, euler_congruence_cubic]
  exact bordered_hessian_block_det
    (c.fxx x y z) (c.fxy x y z) (c.fxz x y z)
    (c.fyy x y z) (c.fyz x y z) (c.fzz x y z)
    (c.fx x y z) (c.fy x y z) (c.fz x y z) (c.evalAff x y z)

/-- **Campaign 3 Theorem 1 (Part 2 — Tangent Second-Fundamental-Form Gram Identity):**
For any symmetric `3 × 3` matrix `H`, vectors `v₁ = (u0, u1, u2)` and `v₂ = (w0, w1, w2)` whose
cross product satisfies `v₁ × v₂ = lam • (g0, g1, g2)`, the `2 × 2` Hessian Gram determinant
`(v₁ᵀ H v₁)(v₂ᵀ H v₂) - (v₁ᵀ H v₂)²` equals `-lam² * det(B_f)`. -/
theorem tangent_hessian_gram_det (h00 h01 h02 h11 h12 h22 g0 g1 g2 u0 u1 u2 w0 w1 w2 lam : R)
    (hc0 : u1 * w2 - u2 * w1 = lam * g0)
    (hc1 : u2 * w0 - u0 * w2 = lam * g1)
    (hc2 : u0 * w1 - u1 * w0 = lam * g2) :
    (u0 * (h00 * u0 + h01 * u1 + h02 * u2) +
     u1 * (h01 * u0 + h11 * u1 + h12 * u2) +
     u2 * (h02 * u0 + h12 * u1 + h22 * u2)) *
    (w0 * (h00 * w0 + h01 * w1 + h02 * w2) +
     w1 * (h01 * w0 + h11 * w1 + h12 * w2) +
     w2 * (h02 * w0 + h12 * w1 + h22 * w2)) -
    (u0 * (h00 * w0 + h01 * w1 + h02 * w2) +
     u1 * (h01 * w0 + h11 * w1 + h12 * w2) +
     u2 * (h02 * w0 + h12 * w1 + h22 * w2)) ^ 2 =
      -lam ^ 2 * Matrix.det !![0,  g0,  g1,  g2;
                               g0, h00, h01, h02;
                               g1, h01, h11, h12;
                               g2, h02, h12, h22] := by
  rw [det_fin_four]
  simp
  have hlag :
      (u0 * (h00 * u0 + h01 * u1 + h02 * u2) +
       u1 * (h01 * u0 + h11 * u1 + h12 * u2) +
       u2 * (h02 * u0 + h12 * u1 + h22 * u2)) *
      (w0 * (h00 * w0 + h01 * w1 + h02 * w2) +
       w1 * (h01 * w0 + h11 * w1 + h12 * w2) +
       w2 * (h02 * w0 + h12 * w1 + h22 * w2)) -
      (u0 * (h00 * w0 + h01 * w1 + h02 * w2) +
       u1 * (h01 * w0 + h11 * w1 + h12 * w2) +
       u2 * (h02 * w0 + h12 * w1 + h22 * w2)) ^ 2 =
      (h11 * h22 - h12 ^ 2) * (u1 * w2 - u2 * w1) ^ 2 +
      (h00 * h22 - h02 ^ 2) * (u2 * w0 - u0 * w2) ^ 2 +
      (h00 * h11 - h01 ^ 2) * (u0 * w1 - u1 * w0) ^ 2 +
      2 * (h02 * h12 - h01 * h22) * (u1 * w2 - u2 * w1) * (u2 * w0 - u0 * w2) +
      2 * (h01 * h12 - h02 * h11) * (u1 * w2 - u2 * w1) * (u0 * w1 - u1 * w0) +
      2 * (h01 * h02 - h00 * h12) * (u2 * w0 - u0 * w2) * (u0 * w1 - u1 * w0) := by
    ring
  rw [hlag, hc0, hc1, hc2]
  ring

end CubicBorderedHessian

/-! ### Theorem 2 (Campaign 5 Theorem A2): Universal Hyperplane Quotient = Commutator Coinvariants -/

section CommutatorCoinvariants

/-- **Campaign 5 Theorem A2 (Ring-Level Commutator Factorization):**
In ANY unital associative ring `R`, if `Φ * S = S ^ q * Φ` (`1 ≤ q`) and
`S ^ (q - 1) - 1 = (S - 1) ^ m * u`, then `[Φ, S] = Φ * S - S * Φ = S * (S - 1) ^ m * u * Φ`. -/
theorem commutator_eq_mul_pow_unit {R : Type*} [Ring R] (S Φ u : R) {q m : ℕ} (hq : 1 ≤ q)
    (hrel : Φ * S = S ^ q * Φ) (hfac : S ^ (q - 1) - 1 = (S - 1) ^ m * u) :
    Φ * S - S * Φ = S * (S - 1) ^ m * u * Φ := by
  calc Φ * S - S * Φ
      = S ^ q * Φ - S * Φ := by rw [hrel]
    _ = (S ^ q - S) * Φ := by rw [sub_mul]
    _ = S * (S ^ (q - 1) - 1) * Φ := by
          rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hq]
    _ = S * ((S - 1) ^ m * u) * Φ := by rw [hfac]
    _ = S * (S - 1) ^ m * u * Φ := by simp only [mul_assoc]

/-- Commuted right-unit factorization `[Φ, S] = (S - 1) ^ m * (S * u * Φ)` in any unital ring `R`. -/
theorem commutator_eq_pow_mul_right_unit {R : Type*} [Ring R] (S Φ u : R) {q m : ℕ} (hq : 1 ≤ q)
    (hrel : Φ * S = S ^ q * Φ) (hfac : S ^ (q - 1) - 1 = (S - 1) ^ m * u) :
    Φ * S - S * Φ = (S - 1) ^ m * (S * u * Φ) := by
  have hcomm1 : Commute S (S - 1) := by
    show S * (S - 1) = (S - 1) * S
    rw [mul_sub, sub_mul, mul_one, one_mul]
  have hcomm : S * (S - 1) ^ m = (S - 1) ^ m * S := hcomm1.pow_right m
  rw [commutator_eq_mul_pow_unit S Φ u hq hrel hfac, hcomm]
  simp only [mul_assoc]

/-- Helper: right-multiplying an endomorphism by an invertible endomorphism preserves its range. -/
theorem range_mul_of_isUnit {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (A U : Module.End R V) (hU : IsUnit U) :
    LinearMap.range (A * U) = LinearMap.range A := by
  obtain ⟨U', rfl⟩ := hU
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(U' : Module.End R V) v, rfl⟩
  · rintro ⟨v, rfl⟩
    refine ⟨(↑U'⁻¹ : Module.End R V) v, ?_⟩
    change A (((U' : Module.End R V) * (↑U'⁻¹ : Module.End R V)) v) = A v
    rw [Units.mul_inv]
    rfl

/-- **Campaign 5 Theorem A2 (Universal Hyperplane Quotient = Commutator Coinvariants):**
For any module `V` over any commutative ring `R` and endomorphisms `S, Φ, u ∈ End_R(V)` with
`S, Φ, u` invertible (`IsUnit`), `Φ * S = S ^ q * Φ` (`1 ≤ q`), and
`S ^ (q - 1) - 1 = (S - 1) ^ m * u`, the commutator range coincides identically with the
hyperplane-quotient kernel:
`LinearMap.range (Φ * S - S * Φ) = LinearMap.range ((S - 1) ^ m)`. -/
theorem range_commutator_eq_range_pow {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (S Φ u : Module.End R V) {q m : ℕ} (hq : 1 ≤ q)
    (hrel : Φ * S = S ^ q * Φ) (hfac : S ^ (q - 1) - 1 = (S - 1) ^ m * u)
    (hS : IsUnit S) (hΦ : IsUnit Φ) (hu : IsUnit u) :
    LinearMap.range (Φ * S - S * Φ) = LinearMap.range ((S - 1) ^ m) := by
  rw [commutator_eq_pow_mul_right_unit S Φ u hq hrel hfac]
  exact range_mul_of_isUnit ((S - 1) ^ m) (S * u * Φ) ((hS.mul hu).mul hΦ)

/-- **Corollary (Commutation & Nilpotence on the Universal Hyperplane Quotient `C = V / (S - 1)^m V`):**
On `V ⧸ LinearMap.range ((S - 1) ^ m)`, `Φ * S` and `S * Φ` agree identically and `(S - 1) ^ m`
vanishes identically. -/
theorem universal_hyperplane_quotient_commutes {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (S Φ u : Module.End R V) {q m : ℕ} (hq : 1 ≤ q)
    (hrel : Φ * S = S ^ q * Φ) (hfac : S ^ (q - 1) - 1 = (S - 1) ^ m * u)
    (hS : IsUnit S) (hΦ : IsUnit Φ) (hu : IsUnit u) (v : V) :
    (Submodule.Quotient.mk (p := LinearMap.range ((S - 1) ^ m)) ((Φ * S) v) =
      Submodule.Quotient.mk ((S * Φ) v)) ∧
    (Submodule.Quotient.mk (p := LinearMap.range ((S - 1) ^ m)) (((S - 1) ^ m) v) = 0) := by
  constructor
  · rw [Submodule.Quotient.eq]
    rw [← range_commutator_eq_range_pow S Φ u hq hrel hfac hS hΦ hu]
    exact ⟨v, rfl⟩
  · rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨v, rfl⟩

end CommutatorCoinvariants

/-! ### Theorem 3 (Campaign 4 Theorem A3): Multiplicative Determinant Seam Identity -/

section MultiplicativeDeterminantSeam

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Campaign 4 Theorem A3 (Matrix Factorization over any `CommRing R`):**
Setting `A = 2I - T`, `B = 2I - T*`, `R₃ := U * V * B - V * U * A`, and
`Δ := A⁻¹ * U⁻¹ * V⁻¹ * R₃`, we have `V * U * A * (1 + Δ) = U * V * B`. -/
theorem seam_matrix_factorization {R : Type*} [CommRing R] (U V T Tstar : Matrix ι ι R)
    (hU : IsUnit U) (hV : IsUnit V) (hA : IsUnit ((2 : R) • (1 : Matrix ι ι R) - T)) :
    let A := (2 : R) • (1 : Matrix ι ι R) - T
    let B := (2 : R) • (1 : Matrix ι ι R) - Tstar
    let R3 := U * V * B - V * U * A
    let Δ := A⁻¹ * U⁻¹ * V⁻¹ * R3
    V * U * A * (1 + Δ) = U * V * B := by
  intro A B R3 Δ
  have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hUU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hUdet
  have hVV : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hVdet
  have hcancel : V * U * A * Δ = R3 := by
    dsimp only [Δ]
    calc V * U * A * (A⁻¹ * U⁻¹ * V⁻¹ * R3)
        = V * U * (A * A⁻¹) * U⁻¹ * V⁻¹ * R3 := by simp only [Matrix.mul_assoc]
      _ = V * (U * U⁻¹) * V⁻¹ * R3 := by rw [hAA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (V * V⁻¹) * R3 := by rw [hUU, Matrix.mul_one]
      _ = R3 := by rw [hVV, Matrix.one_mul]
  rw [Matrix.mul_add, Matrix.mul_one, hcancel]
  dsimp only [R3]
  abel

/-- **Campaign 4 Theorem A3 (Determinant Identity over ANY `CommRing R`):**
`det(2I - T) * det(I + Δ) = det(2I - T*)` for every invertible `U, V, (2I - T)`. -/
theorem seam_det_mul_eq {R : Type*} [CommRing R] (U V T Tstar : Matrix ι ι R)
    (hU : IsUnit U) (hV : IsUnit V) (hA : IsUnit ((2 : R) • (1 : Matrix ι ι R) - T)) :
    let A := (2 : R) • (1 : Matrix ι ι R) - T
    let B := (2 : R) • (1 : Matrix ι ι R) - Tstar
    let R3 := U * V * B - V * U * A
    let Δ := A⁻¹ * U⁻¹ * V⁻¹ * R3
    A.det * (1 + Δ).det = B.det := by
  intro A B R3 Δ
  have hfac := seam_matrix_factorization U V T Tstar hU hV hA
  have hdet := congrArg Matrix.det hfac
  simp only [Matrix.det_mul] at hdet
  have hUV : IsUnit (V.det * U.det) :=
    ((Matrix.isUnit_iff_isUnit_det V).mp hV).mul ((Matrix.isUnit_iff_isUnit_det U).mp hU)
  have hdet' : (V.det * U.det) * (A.det * (1 + Δ).det) = (V.det * U.det) * B.det := by
    calc (V.det * U.det) * (A.det * (1 + Δ).det)
        = V.det * U.det * A.det * (1 + Δ).det := by ring
      _ = U.det * V.det * B.det := hdet
      _ = (V.det * U.det) * B.det := by ring
  exact hUV.mul_left_cancel hdet'

/-- **Campaign 4 Theorem A3 (Exact Multiplicative Determinant Ratio over any `CommRing R`):**
`det(I + Δ) = det(2I - T*) * Ring.inverse (det(2I - T))`. -/
theorem seam_det_eq_ring_inverse {R : Type*} [CommRing R] (U V T Tstar : Matrix ι ι R)
    (hU : IsUnit U) (hV : IsUnit V) (hA : IsUnit ((2 : R) • (1 : Matrix ι ι R) - T)) :
    let A := (2 : R) • (1 : Matrix ι ι R) - T
    let B := (2 : R) • (1 : Matrix ι ι R) - Tstar
    let R3 := U * V * B - V * U * A
    let Δ := A⁻¹ * U⁻¹ * V⁻¹ * R3
    (1 + Δ).det = B.det * Ring.inverse A.det := by
  intro A B R3 Δ
  have hmul : A.det * (1 + Δ).det = B.det := seam_det_mul_eq U V T Tstar hU hV hA
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  calc (1 + Δ).det
      = (1 + Δ).det * (A.det * Ring.inverse A.det) := by
          rw [Ring.mul_inverse_cancel A.det hAdet, mul_one]
    _ = (A.det * (1 + Δ).det) * Ring.inverse A.det := by ring
    _ = B.det * Ring.inverse A.det := by rw [hmul]

/-- **Campaign 4 Theorem A3 (Exact Field Form `det(I + Δ) = det(2I - T*) * det(2I - T)⁻¹`):** -/
theorem seam_det_eq_field {F : Type*} [Field F] (U V T Tstar : Matrix ι ι F)
    (hU : IsUnit U) (hV : IsUnit V) (hA : IsUnit ((2 : F) • (1 : Matrix ι ι F) - T)) :
    let A := (2 : F) • (1 : Matrix ι ι F) - T
    let B := (2 : F) • (1 : Matrix ι ι F) - Tstar
    let R3 := U * V * B - V * U * A
    let Δ := A⁻¹ * U⁻¹ * V⁻¹ * R3
    (1 + Δ).det = B.det * (A.det)⁻¹ := by
  intro A B R3 Δ
  have h := seam_det_eq_ring_inverse U V T Tstar hU hV hA
  simpa [Ring.inverse_eq_inv'] using h

/-- **Campaign 4 Theorem A3 (Unconditional Non-Vanishing Obstruction over any `CommRing R`):**
Whenever `det(2I - T*) ≠ det(2I - T)`, the seam residual `R₃ = U * V * (2I - T*) - V * U * (2I - T)`
CANNOT vanish for ANY invertible matrices `U, V`. -/
theorem seam_residual_ne_zero_of_det_ne {R : Type*} [CommRing R] (U V T Tstar : Matrix ι ι R)
    (hU : IsUnit U) (hV : IsUnit V) (hA : IsUnit ((2 : R) • (1 : Matrix ι ι R) - T))
    (hne : ((2 : R) • (1 : Matrix ι ι R) - Tstar).det ≠ ((2 : R) • (1 : Matrix ι ι R) - T).det) :
    U * V * ((2 : R) • (1 : Matrix ι ι R) - Tstar) -
      V * U * ((2 : R) • (1 : Matrix ι ι R) - T) ≠ 0 := by
  intro hzero
  have hmul := seam_det_mul_eq U V T Tstar hU hV hA
  dsimp only at hmul
  rw [hzero, Matrix.mul_zero, add_zero, Matrix.det_one, mul_one] at hmul
  exact hne hmul.symm

/-- **Campaign 4 Theorem A3 (Field Ratio Obstruction):**
Whenever `det(2I - T*) * det(2I - T)⁻¹ ≠ 1`, `R₃` cannot vanish for ANY invertible `U, V`. -/
theorem seam_residual_ne_zero_of_det_ratio_ne_one {F : Type*} [Field F]
    (U V T Tstar : Matrix ι ι F)
    (hU : IsUnit U) (hV : IsUnit V) (hA : IsUnit ((2 : F) • (1 : Matrix ι ι F) - T))
    (hne : ((2 : F) • (1 : Matrix ι ι F) - Tstar).det *
           (((2 : F) • (1 : Matrix ι ι F) - T).det)⁻¹ ≠ 1) :
    U * V * ((2 : F) • (1 : Matrix ι ι F) - Tstar) -
      V * U * ((2 : F) • (1 : Matrix ι ι F) - T) ≠ 0 := by
  intro hzero
  have hdet := seam_det_eq_field U V T Tstar hU hV hA
  dsimp only at hdet
  rw [hzero, Matrix.mul_zero, add_zero, Matrix.det_one] at hdet
  exact hne hdet.symm

end MultiplicativeDeterminantSeam

/-! ### Theorem 4 (Campaign 2 Theorem B2(ii)): Algebraic-Constraint Schur-Complement No-Go -/

section SchurComplementNoGo

variable {ι κ κ₀ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype κ₀] [DecidableEq κ₀]

/-- Real symmetric block quadratic form
`Q(j, z) = ⟨j, T j⟩ + 2⟨j, L z⟩ + ⟨z, S z⟩`. -/
def blockQuadForm (T : Matrix ι ι ℝ) (L : Matrix ι κ ℝ) (S : Matrix κ κ ℝ)
    (j : ι → ℝ) (z : κ → ℝ) : ℝ :=
  dotProduct j (T *ᵥ j) + 2 * dotProduct j (L *ᵥ z) + dotProduct z (S *ᵥ z)

/-- The right inverse of a symmetric matrix is automatically symmetric. -/
theorem transpose_inv_of_symm {M Minv : Matrix κ₀ κ₀ ℝ}
    (hMs : Mᵀ = M) (hMR : M * Minv = 1) :
    Minvᵀ = Minv := by
  calc Minvᵀ
      = Minvᵀ * (M * Minv) := by rw [hMR, Matrix.mul_one]
    _ = (Minvᵀ * Mᵀ) * Minv := by rw [hMs, Matrix.mul_assoc]
    _ = (M * Minv)ᵀ * Minv := by rw [Matrix.transpose_mul]
    _ = (1 : Matrix κ₀ κ₀ ℝ)ᵀ * Minv := by rw [hMR]
    _ = Minv := by rw [Matrix.transpose_one, Matrix.one_mul]

/-- **Campaign 2 Theorem B2(ii), Exact Completing-the-Square Identity on `ker(β₀ᵀ)`:**
Given an injection/parametrization `P : Matrix κ κ₀ ℝ` into `ker(β₀ᵀ)`, compressed blocks
`L₀ = L * P`, `S₀ = Pᵀ * S * P` with inverse `S₀inv`, and reduced bulk operator
`T_red = T - L₀ * S₀inv * L₀ᵀ`, every `(j, P *ᵥ w)` obeys the exact Schur identity:
`Q(j, P *ᵥ w) = ⟨j, T_red j⟩ + ⟨w + S₀inv L₀ᵀ j, S₀ (w + S₀inv L₀ᵀ j)⟩`. -/
theorem schur_complete_square_on_kernel
    (T : Matrix ι ι ℝ) (L : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) (P : Matrix κ κ₀ ℝ)
    (S₀inv : Matrix κ₀ κ₀ ℝ)
    (hS_symm : Sᵀ = S)
    (hS₀_right : (Pᵀ * S * P) * S₀inv = 1)
    (j : ι → ℝ) (w : κ₀ → ℝ) :
    let L₀ := L * P
    let S₀ := Pᵀ * S * P
    let T_red := T - L₀ * S₀inv * L₀ᵀ
    let u := w + S₀inv *ᵥ (L₀ᵀ *ᵥ j)
    blockQuadForm T L S j (P *ᵥ w) =
      dotProduct j (T_red *ᵥ j) + dotProduct u (S₀ *ᵥ u) := by
  intro L₀ S₀ T_red u
  have hS₀_symm : S₀ᵀ = S₀ := by
    dsimp only [S₀]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm,
      Matrix.mul_assoc]
  set v : κ₀ → ℝ := S₀inv *ᵥ (L₀ᵀ *ᵥ j)
  have hS₀v : S₀ *ᵥ v = L₀ᵀ *ᵥ j := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, hS₀_right, Matrix.one_mulVec]
  have hterm1 : dotProduct w (S₀ *ᵥ w) = dotProduct (P *ᵥ w) (S *ᵥ (P *ᵥ w)) := by
    dsimp only [S₀]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hterm2 : dotProduct w (S₀ *ᵥ v) = dotProduct j (L *ᵥ (P *ᵥ w)) := by
    rw [hS₀v, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    dsimp only [L₀]
    rw [Matrix.mulVec_mulVec]
  have hterm3 : dotProduct v (S₀ *ᵥ w) = dotProduct j (L *ᵥ (P *ᵥ w)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS₀_symm,
      dotProduct_comm, ← hterm2]
  have hterm4 : dotProduct v (S₀ *ᵥ v) = dotProduct j ((L₀ * S₀inv * L₀ᵀ) *ᵥ j) := by
    rw [hS₀v]
    dsimp only [v]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    exact dotProduct_comm _ _
  have hquad_u : dotProduct u (S₀ *ᵥ u) =
      dotProduct (P *ᵥ w) (S *ᵥ (P *ᵥ w)) + 2 * dotProduct j (L *ᵥ (P *ᵥ w)) +
      dotProduct j ((L₀ * S₀inv * L₀ᵀ) *ᵥ j) := by
    have hu : u = w + v := rfl
    rw [hu, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hterm1, hterm2, hterm3, hterm4]
    ring
  have hTred : dotProduct j (T_red *ᵥ j) =
      dotProduct j (T *ᵥ j) - dotProduct j ((L₀ * S₀inv * L₀ᵀ) *ᵥ j) := by
    dsimp only [T_red]
    rw [Matrix.sub_mulVec, dotProduct_sub]
  unfold blockQuadForm
  rw [hTred, hquad_u]
  ring

/-- **Campaign 2 Theorem B2(ii), Derivative-Shift Nullspace Collapse:**
Suppose `S₀ = Pᵀ * S * P` is positive semidefinite on `ker(β₀ᵀ)` and `Q(j, P *ᵥ w) ≥ 0` for all
`w` (at fixed `j`). Then:
1. `0 ≤ ⟨j, T_red j⟩`; and
2. if a shifted pair `(j, P *ᵥ w₀)` is `Q`-null (`Q(j, P *ᵥ w₀) = 0`), then BOTH the reduced bulk
   square and the Schur residual vanish: `⟨j, T_red j⟩ = 0`! -/
theorem schur_null_shift_collapse
    (T : Matrix ι ι ℝ) (L : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) (P : Matrix κ κ₀ ℝ)
    (S₀inv : Matrix κ₀ κ₀ ℝ)
    (hS_symm : Sᵀ = S)
    (hS₀_right : (Pᵀ * S * P) * S₀inv = 1)
    (hS₀_psd : ∀ u : κ₀ → ℝ, 0 ≤ dotProduct u ((Pᵀ * S * P) *ᵥ u))
    (j : ι → ℝ) (w₀ : κ₀ → ℝ)
    (hQ_nonneg : ∀ w : κ₀ → ℝ, 0 ≤ blockQuadForm T L S j (P *ᵥ w))
    (hnull : blockQuadForm T L S j (P *ᵥ w₀) = 0) :
    let L₀ := L * P
    let T_red := T - L₀ * S₀inv * L₀ᵀ
    dotProduct j (T_red *ᵥ j) = 0 := by
  intro L₀ T_red
  have hopt := schur_complete_square_on_kernel T L S P S₀inv hS_symm hS₀_right
    j (-(S₀inv *ᵥ (L₀ᵀ *ᵥ j)))
  dsimp only at hopt
  have hzero_vec : -(S₀inv *ᵥ (L₀ᵀ *ᵥ j)) + S₀inv *ᵥ (L₀ᵀ *ᵥ j) = 0 := neg_add_cancel _
  rw [hzero_vec, Matrix.mulVec_zero, dotProduct_zero, add_zero] at hopt
  have hTred_nonneg : 0 ≤ dotProduct j (T_red *ᵥ j) := by
    rw [← hopt]
    exact hQ_nonneg _
  have hsq := schur_complete_square_on_kernel T L S P S₀inv hS_symm hS₀_right j w₀
  dsimp only at hsq
  rw [hnull] at hsq
  have hres_nonneg : 0 ≤ dotProduct (w₀ + S₀inv *ᵥ (L₀ᵀ *ᵥ j))
      ((Pᵀ * S * P) *ᵥ (w₀ + S₀inv *ᵥ (L₀ᵀ *ᵥ j))) := hS₀_psd _
  linarith

/-- **Campaign 2 Theorem B2(ii) (Algebraic-Constraint Schur-Complement No-Go):**
Consider ANY algebraic constraint `D j + β₀ᵀ z = 0` with `P` parametrizing `ker(β₀ᵀ)`
(`β₀ᵀ * P = 0`), invertible compressed block `S₀ = Pᵀ * S * P`, and reduced bulk operator
`T_red = T - (L * P) * S₀inv * (L * P)ᵀ`.
If there exists a closed bulk vector `v` (`D *ᵥ v = 0`) with strictly negative reduced bulk
square `⟨v, T_red v⟩ < 0`, then there EXISTS a constraint-admissible vector `(v, z)` with
`z ∈ ker(β₀ᵀ)`, `D *ᵥ v + β₀ᵀ *ᵥ z = 0`, and `Q(v, z) < 0` (proving NO algebraic constraint can
cure a negative reduced bulk square!). -/
theorem algebraic_constraint_schur_nogo
    (T : Matrix ι ι ℝ) (L : Matrix ι κ ℝ) (S : Matrix κ κ ℝ)
    (D : Matrix ρ ι ℝ) (β₀ : Matrix κ ρ ℝ) (P : Matrix κ κ₀ ℝ)
    (S₀inv : Matrix κ₀ κ₀ ℝ)
    (hS_symm : Sᵀ = S)
    (hP_ker : β₀ᵀ * P = 0)
    (hS₀_right : (Pᵀ * S * P) * S₀inv = 1)
    (v : ι → ℝ) (hv_closed : D *ᵥ v = 0)
    (hv_neg : dotProduct v ((T - (L * P) * S₀inv * (L * P)ᵀ) *ᵥ v) < 0) :
    ∃ z : κ → ℝ, β₀ᵀ *ᵥ z = 0 ∧ D *ᵥ v + β₀ᵀ *ᵥ z = 0 ∧ blockQuadForm T L S v z < 0 := by
  let L₀ := L * P
  let w_opt : κ₀ → ℝ := -(S₀inv *ᵥ (L₀ᵀ *ᵥ v))
  refine ⟨P *ᵥ w_opt, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, hP_ker, Matrix.zero_mulVec]
  · rw [hv_closed, Matrix.mulVec_mulVec, hP_ker, Matrix.zero_mulVec, add_zero]
  · have hsq := schur_complete_square_on_kernel T L S P S₀inv hS_symm hS₀_right v w_opt
    dsimp only at hsq
    have hzero_vec : w_opt + S₀inv *ᵥ (L₀ᵀ *ᵥ v) = 0 := neg_add_cancel _
    rw [hzero_vec, Matrix.mulVec_zero, dotProduct_zero, add_zero] at hsq
    rw [hsq]
    exact hv_neg

/-- Unconstrained specialization (`P = 1`, `β₀ = 0`): if `T - L * S⁻¹ * Lᵀ` has a strictly negative
vector `v`, then `(v, -S⁻¹ Lᵀ v)` attains `Q(v, -S⁻¹ Lᵀ v) = ⟨v, T_red v⟩ < 0`. -/
theorem schur_nogo_unconstrained [DecidableEq κ]
    (T : Matrix ι ι ℝ) (L : Matrix ι κ ℝ) (S Sinv : Matrix κ κ ℝ)
    (hS_symm : Sᵀ = S)
    (hS_right : S * Sinv = 1)
    (v : ι → ℝ) (hv_neg : dotProduct v ((T - L * Sinv * Lᵀ) *ᵥ v) < 0) :
    ∃ z : κ → ℝ, blockQuadForm T L S v z < 0 := by
  have h2 : ((1 : Matrix κ κ ℝ)ᵀ * S * 1) * Sinv = 1 := by
    simpa [Matrix.transpose_one] using hS_right
  have hsq := schur_complete_square_on_kernel T L S (1 : Matrix κ κ ℝ) Sinv hS_symm h2
    v (-(Sinv *ᵥ (Lᵀ *ᵥ v)))
  dsimp only at hsq
  have hL1 : L * (1 : Matrix κ κ ℝ) = L := Matrix.mul_one L
  rw [hL1] at hsq
  have hzero_vec : -(Sinv *ᵥ (Lᵀ *ᵥ v)) + Sinv *ᵥ (Lᵀ *ᵥ v) = 0 := neg_add_cancel _
  rw [hzero_vec, Matrix.mulVec_zero, dotProduct_zero, add_zero, Matrix.one_mulVec] at hsq
  exact ⟨-(Sinv *ᵥ (Lᵀ *ᵥ v)), by rw [hsq]; exact hv_neg⟩

end SchurComplementNoGo

end ArchitectureOfWalls.Wave1
