import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flagship Wave-2 Pure-Mathematics Theorems (Campaigns 7, 9 & 10)

**Authors:** Jason Gray and Nick Etz (formalized in Lean 4.36.0 with AI assistance).
**Sources:**
- **Campaign 9 · Theorems A1 & A2** (`09-su3-solovay-kitaev-and-furstenberg-multi/REPORT.md` Part I):
  Exact `su(3)` Lie algebra with Frobenius inner product, 9 weighted walk generators, exact
  frame isotropy `∑ p_a ⟨X_a, Y⟩⟨X_a, Z⟩ = (3/7)⟨Y, Z⟩`, exact adjoint Casimir
  `∑ p_a ‖[X_a, Y]‖² = (18/7)‖Y‖²`, exact Pythagorean maximal-torus escape identity (both on the
  standard Cartan subalgebra `t₀` and abstractly for every Cartan subalgebra), 1D-line escape
  identity, general 1-step commutator covariance transfer `c_{[U,V]} = 6 c_U c_V`, and exact
  all-depth balanced & right-nested Solovay–Kitaev recursions.
- **Campaign 10 · Theorems 1, 2, 3 & 4** (`10-shannon-nonline-and-agora-post/REPORT.md`):
  Exact single-letter trichotomy (`HasHiddenRep G q ↔ HasCliqueCoverDegLe G q`, absolute
  single-letter wall & `K_{1,q+1}`-freeness), triangle-free revealed-`x` edge-coloring dichotomy
  (every odd cycle `C_{2k+1}` for `k ≥ 2` fails revealed-`x` binary realizability while admitting
  hidden-`x` binary realizability), `k`-block line-graph intersection dimension (`HasLgCover G k →
  HasHiddenRep G (2^k)` and strong-product subadditivity), 7-vertex Bermond–Meyer obstruction
  `K_{2,2,2} + K_1`, exact cocktail-party theorem (`lgdim(K_{2m} - m K₂) = ⌈m/2⌉` for all `m ≥ 4`),
  and constructive Sperner upper bound `θ_deg(K_{2m} - m K₂) ≤ q` for `m ≤ C(2q - 1, q - 1)`.
- **Campaign 7 · Theorems 1 & 2** (`07-gl3-basic-stratum-seam/REPORT.md`):
  Exact 12-dimensional `𝔽₃`-algebra `R_reg` and 10-dimensional proper-parabolic quotient
  `R_split = R_reg / K`, defining tame-frame charpoly check at `q = 4, 7`, exact scalar transfer
  `T⁹ = -c₃³ I₃`, exact nilpotence index `T¹⁴ ≠ 0, T¹⁵ = 0` (`ν = 15 = 5m`), proper-parabolic
  ceiling `T_split⁹ = 0` & `tr(T_split³) = 0`, Gorenstein socle restoration (`dim Soc(R_reg) = 1`
  vs. `dim Soc(R_split) ≥ 3`), exact 2-periodic matrix factorization `T³ Ψ = Ψ T³ = 0`, full
  exactness `ker(T³) = im(Ψ)` & `ker(Ψ) = im(T³)` on the 36-dimensional `𝔽₃`-module `V_{R_reg}`,
  and the 27-element basic-stratum gluing complex `G_basic = [Λ --(·3)--> Λ]`.
- **Campaign 9 · Theorems B1, B2 & B3** (`09-su3-solovay-kitaev-and-furstenberg-multi/REPORT.md` Part II):
  Exact universal `p = 23` cyclotomic quadratic-field norm identity `(r - 1)(P(r)² + 23 Q(r)²) =
  4(r²³ - 1)`, all-integer parity/order integrality `α_r ∈ ℤ[√-23]`, unit-circle modulus-1 and
  conjugation-orbit identities for `f_r(z) = (r - z)/(r - z̄)`, permutation-invariant `ℓ₁` bounds,
  and the general Overdetermined Left-Nullvector Quadratic Floor Theorem
  `‖δ‖₂² ≥ |cᵀ Θ₁| / (C₂ ‖c‖₁)` with automatic left-nullvector existence for `K > m` and
  uniform-in-`k` eigenspace-sum factorization on `T_{mk}`.
-/

namespace ArchitectureOfWalls.Wave2

/-! ============================================================================
    SECTION 1: CAMPAIGN 9 · THEOREMS A1 & A2
    Exact SU(3) Frame Isotropy, Adjoint Casimir, Pythagorean Torus Escape &
    All-Depth Solovay–Kitaev Covariance Recursions
    ============================================================================ -/

section SU3SolovayKitaev

/-- Explicit 8-dimensional real Lie algebra `su(3)` of `3 × 3` traceless skew-Hermitian matrices
`X = A + i B`, where `A` is real skew-symmetric (`a0, a1, a2`) and `B` is real traceless symmetric
(`b0, b1, b2, d1, d2`, with third diagonal entry `-d1 - d2`). -/
@[ext]
structure SU3 where
  a0 : ℝ
  a1 : ℝ
  a2 : ℝ
  b0 : ℝ
  b1 : ℝ
  b2 : ℝ
  d1 : ℝ
  d2 : ℝ

namespace SU3

/-- Zero element of `su(3)`. -/
def zero : SU3 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Addition in `su(3)`. -/
def add (X Y : SU3) : SU3 :=
  ⟨X.a0 + Y.a0, X.a1 + Y.a1, X.a2 + Y.a2,
   X.b0 + Y.b0, X.b1 + Y.b1, X.b2 + Y.b2,
   X.d1 + Y.d1, X.d2 + Y.d2⟩

/-- Negation in `su(3)`. -/
def neg (X : SU3) : SU3 :=
  ⟨-X.a0, -X.a1, -X.a2, -X.b0, -X.b1, -X.b2, -X.d1, -X.d2⟩

/-- Subtraction in `su(3)`. -/
def sub (X Y : SU3) : SU3 := add X (neg Y)

/-- Real scalar multiplication in `su(3)`. -/
def smul (c : ℝ) (X : SU3) : SU3 :=
  ⟨c * X.a0, c * X.a1, c * X.a2,
   c * X.b0, c * X.b1, c * X.b2,
   c * X.d1, c * X.d2⟩

instance : Zero SU3 := ⟨zero⟩
instance : Add SU3 := ⟨add⟩
instance : Neg SU3 := ⟨neg⟩
instance : Sub SU3 := ⟨sub⟩
instance : SMul ℝ SU3 := ⟨smul⟩

/-- Real skew-symmetric part `A` of `X = A + i B ∈ su(3)`. -/
def toRealMat (X : SU3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,     X.a0,  X.a1;
     -X.a0, 0,     X.a2;
     -X.a1, -X.a2, 0]

/-- Imaginary traceless symmetric part `B` of `X = A + i B ∈ su(3)`. -/
def toImagMat (X : SU3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![X.d1, X.b0, X.b1;
     X.b0, X.d2, X.b2;
     X.b1, X.b2, -X.d1 - X.d2]

/-- Exact Lie bracket `[X, Y] = XY - YX` on `su(3)`. -/
def bracket (X Y : SU3) : SU3 where
  a0 := -X.a1 * Y.a2 + Y.a1 * X.a2 + X.b0 * Y.d1 - X.b0 * Y.d2 - Y.b0 * X.d1 + Y.b0 * X.d2
        - X.b1 * Y.b2 + Y.b1 * X.b2
  a1 := X.a0 * Y.a2 - Y.a0 * X.a2 - X.b0 * Y.b2 + Y.b0 * X.b2 + 2 * X.b1 * Y.d1 + X.b1 * Y.d2
        - 2 * Y.b1 * X.d1 - Y.b1 * X.d2
  a2 := -X.a0 * Y.a1 + Y.a0 * X.a1 - X.b0 * Y.b1 + Y.b0 * X.b1 + X.b2 * Y.d1 + 2 * X.b2 * Y.d2
        - Y.b2 * X.d1 - 2 * Y.b2 * X.d2
  b0 := -X.a0 * Y.d1 + X.a0 * Y.d2 + Y.a0 * X.d1 - Y.a0 * X.d2 + X.a1 * Y.b2 - Y.a1 * X.b2
        + X.a2 * Y.b1 - Y.a2 * X.b1
  b1 := X.a0 * Y.b2 - Y.a0 * X.b2 - 2 * X.a1 * Y.d1 - X.a1 * Y.d2 + 2 * Y.a1 * X.d1
        + Y.a1 * X.d2 - X.a2 * Y.b0 + Y.a2 * X.b0
  b2 := -X.a0 * Y.b1 + Y.a0 * X.b1 - X.a1 * Y.b0 + Y.a1 * X.b0 - X.a2 * Y.d1 - 2 * X.a2 * Y.d2
        + Y.a2 * X.d1 + 2 * Y.a2 * X.d2
  d1 := 2 * X.a0 * Y.b0 - 2 * Y.a0 * X.b0 + 2 * X.a1 * Y.b1 - 2 * Y.a1 * X.b1
  d2 := -2 * X.a0 * Y.b0 + 2 * Y.a0 * X.b0 + 2 * X.a2 * Y.b2 - 2 * Y.a2 * X.b2

/-- Exact bi-invariant Frobenius inner product `⟪X, Y⟫ = -tr(X Y) = tr(A_Xᵀ A_Y) + tr(B_X B_Y)`. -/
def inner (X Y : SU3) : ℝ :=
  2 * X.a0 * Y.a0 + 2 * X.a1 * Y.a1 + 2 * X.a2 * Y.a2 +
  2 * X.b0 * Y.b0 + 2 * X.b1 * Y.b1 + 2 * X.b2 * Y.b2 +
  2 * X.d1 * Y.d1 + X.d1 * Y.d2 + Y.d1 * X.d2 + 2 * X.d2 * Y.d2

/-- Squared Frobenius norm `‖X‖_F² = ⟪X, X⟫`. -/
def normSq (X : SU3) : ℝ := inner X X

/-- Exact correspondence between `SU3.bracket` and the `3 × 3` matrix commutator
`[A + i B, A' + i B'] = ([A, A'] - [B, B']) + i ([A, B'] + [B, A'])`. -/
theorem bracket_toMat (X Y : SU3) :
    (bracket X Y).toRealMat =
      (X.toRealMat * Y.toRealMat - Y.toRealMat * X.toRealMat) -
      (X.toImagMat * Y.toImagMat - Y.toImagMat * X.toImagMat) ∧
    (bracket X Y).toImagMat =
      (X.toRealMat * Y.toImagMat - Y.toImagMat * X.toRealMat) +
      (X.toImagMat * Y.toRealMat - Y.toRealMat * X.toImagMat) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [toRealMat, toImagMat, bracket] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [toRealMat, toImagMat, bracket] <;> ring

/-- Exact correspondence between `SU3.inner` and `-tr((A_X + i B_X)(A_Y + i B_Y))`. -/
theorem inner_eq_neg_trace_mul (X Y : SU3) :
    inner X Y = -(X.toRealMat * Y.toRealMat - X.toImagMat * Y.toImagMat).trace ∧
    (X.toRealMat * Y.toImagMat + X.toImagMat * Y.toRealMat).trace = 0 := by
  constructor
  · simp [inner, toRealMat, toImagMat, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    ring
  · simp [toRealMat, toImagMat, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    ring

theorem inner_symm (X Y : SU3) : inner X Y = inner Y X := by
  unfold inner; ring

theorem inner_add_left (X Y Z : SU3) : inner (X + Y) Z = inner X Z + inner Y Z := by
  show inner (add X Y) Z = inner X Z + inner Y Z
  unfold inner add; ring

theorem inner_add_right (X Y Z : SU3) : inner X (Y + Z) = inner X Y + inner X Z := by
  rw [inner_symm, inner_add_left, inner_symm Y, inner_symm Z]

theorem inner_sub_left (X Y Z : SU3) : inner (X - Y) Z = inner X Z - inner Y Z := by
  show inner (sub X Y) Z = inner X Z - inner Y Z
  unfold inner sub add neg; ring

theorem inner_sub_right (X Y Z : SU3) : inner X (Y - Z) = inner X Y - inner X Z := by
  rw [inner_symm, inner_sub_left, inner_symm Y, inner_symm Z]

theorem inner_smul_left (c : ℝ) (X Y : SU3) : inner (c • X) Y = c * inner X Y := by
  show inner (smul c X) Y = c * inner X Y
  unfold inner smul; ring

theorem inner_smul_right (c : ℝ) (X Y : SU3) : inner X (c • Y) = c * inner X Y := by
  rw [inner_symm, inner_smul_left, inner_symm]

theorem bracket_anticomm (X Y : SU3) : bracket X Y = -(bracket Y X) := by
  show bracket X Y = neg (bracket Y X)
  ext <;> simp [bracket, neg] <;> ring

theorem bracket_add_right (X Y Z : SU3) :
    bracket X (Y + Z) = bracket X Y + bracket X Z := by
  show bracket X (add Y Z) = add (bracket X Y) (bracket X Z)
  ext <;> simp [bracket, add] <;> ring

theorem bracket_smul_right (c : ℝ) (X Y : SU3) :
    bracket X (c • Y) = c • bracket X Y := by
  show bracket X (smul c Y) = smul c (bracket X Y)
  ext <;> simp [bracket, smul] <;> ring

theorem normSq_neg (X : SU3) : normSq (-X) = normSq X := by
  show normSq (neg X) = normSq X
  unfold normSq inner neg; ring

/-- Bi-invariance (ad-invariance) of the Frobenius inner product on `su(3)`:
`⟪[X, Y], Z⟫ = ⟪X, [Y, Z]⟫`. -/
theorem inner_ad_inv (X Y Z : SU3) : inner (bracket X Y) Z = inner X (bracket Y Z) := by
  unfold inner bracket
  ring

theorem normSq_nonneg (X : SU3) : 0 ≤ normSq X := by
  unfold normSq inner
  have h :
      2 * X.a0 * X.a0 + 2 * X.a1 * X.a1 + 2 * X.a2 * X.a2 +
      2 * X.b0 * X.b0 + 2 * X.b1 * X.b1 + 2 * X.b2 * X.b2 +
      2 * X.d1 * X.d1 + X.d1 * X.d2 + X.d1 * X.d2 + 2 * X.d2 * X.d2 =
      2 * X.a0 ^ 2 + 2 * X.a1 ^ 2 + 2 * X.a2 ^ 2 +
      2 * X.b0 ^ 2 + 2 * X.b1 ^ 2 + 2 * X.b2 ^ 2 +
      (X.d1 + X.d2) ^ 2 + X.d1 ^ 2 + X.d2 ^ 2 := by ring
  rw [h]
  positivity

/-- Explicit expansion of a `Fin 9` sum into 9 summands. -/
theorem sum_fin9 (f : Fin 9 → ℝ) :
    ∑ a : Fin 9, f a = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [Fin.succ_zero_eq_one]
  have h1 : (Fin.succ 1 : Fin 9) = 2 := rfl
  have h2 : (Fin.succ 2 : Fin 9) = 3 := rfl
  have h3 : (Fin.succ 3 : Fin 9) = 4 := rfl
  have h4 : (Fin.succ 4 : Fin 9) = 5 := rfl
  have h5 : (Fin.succ 5 : Fin 9) = 6 := rfl
  have h6 : (Fin.succ 6 : Fin 9) = 7 := rfl
  have h7 : (Fin.succ 7 : Fin 9) = 8 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7]
  ring

/-- The 9 signed `SU(3)` walk generators `A₁₂, A₁₃, A₂₃, B₁₂, B₁₃, B₂₃, H₁₂, H₁₃, H₂₃`
from `Spectral-Faithfulness.tex` §1 and Campaign 9 §1. -/
noncomputable def walkGen : Fin 9 → SU3
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩                                 -- A₁₂
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0⟩                                 -- A₁₃
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0⟩                                 -- A₂₃
  | 3 => ⟨0, 0, 0, Real.sqrt 3, 0, 0, 0, 0⟩                       -- B₁₂
  | 4 => ⟨0, 0, 0, 0, Real.sqrt 3, 0, 0, 0⟩                       -- B₁₃
  | 5 => ⟨0, 0, 0, 0, 0, Real.sqrt 3, 0, 0⟩                       -- B₂₃
  | 6 => ⟨0, 0, 0, 0, 0, 0, Real.sqrt 3, -Real.sqrt 3⟩            -- H₁₂ = i√3 diag(1,-1,0)
  | 7 => ⟨0, 0, 0, 0, 0, 0, Real.sqrt 3, 0⟩                       -- H₁₃ = i√3 diag(1,0,-1)
  | 8 => ⟨0, 0, 0, 0, 0, 0, 0, Real.sqrt 3⟩                       -- H₂₃ = i√3 diag(0,1,-1)

/-- Exact walk probabilities `p_A = 3/14`, `p_B = 1/14`, `p_H = 1/21`. -/
noncomputable def walkWeight : Fin 9 → ℝ
  | 0 => 3 / 14
  | 1 => 3 / 14
  | 2 => 3 / 14
  | 3 => 1 / 14
  | 4 => 1 / 14
  | 5 => 1 / 14
  | 6 => 1 / 21
  | 7 => 1 / 21
  | 8 => 1 / 21

theorem walkWeight_sum_one : ∑ a : Fin 9, walkWeight a = 1 := by
  rw [sum_fin9]
  norm_num [walkWeight]

/-- **Campaign 9 Theorem A1(1a) — Exact `SU(3)` Generator Frame Isotropy:**
`∑_{a=1}^9 p_a ⟪X_a, Y⟫ ⟪X_a, Z⟫ = (3/7) ⟪Y, Z⟫` for ALL `Y, Z ∈ su(3)`. -/
theorem su3_frame_isotropy (Y Z : SU3) :
    ∑ a : Fin 9, walkWeight a * inner (walkGen a) Y * inner (walkGen a) Z =
      (3 / 7 : ℝ) * inner Y Z := by
  have hs' : Real.sqrt 3 * Real.sqrt 3 = 3 := by
    rw [← sq]; exact Real.sq_sqrt (by norm_num)
  rw [sum_fin9]
  simp only [walkWeight, walkGen, inner]
  linear_combination
    (4 / 14 * Y.b0 * Z.b0 + 4 / 14 * Y.b1 * Z.b1 + 4 / 14 * Y.b2 * Z.b2 +
     (1 / 21) * ((Y.d1 - Y.d2) * (Z.d1 - Z.d2) +
                 (2 * Y.d1 + Y.d2) * (2 * Z.d1 + Z.d2) +
                 (Y.d1 + 2 * Y.d2) * (Z.d1 + 2 * Z.d2))) * hs'

/-- **Campaign 9 Theorem A1(1b) — Exact `SU(3)` Adjoint Casimir Bilinear Identity:**
`∑_{a=1}^9 p_a ⟪[X_a, Y], [X_a, Z]⟫ = (18/7) ⟪Y, Z⟫` for ALL `Y, Z ∈ su(3)`. -/
theorem su3_adjoint_casimir_bilinear (Y Z : SU3) :
    ∑ a : Fin 9, walkWeight a * inner (bracket (walkGen a) Y) (bracket (walkGen a) Z) =
      (18 / 7 : ℝ) * inner Y Z := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [sum_fin9]
  simp only [walkWeight, walkGen, inner, bracket]
  ring_nf
  simp only [hs]
  ring

/-- **Campaign 9 Theorem A1(1b) — Exact `SU(3)` Adjoint Casimir Norm Identity:**
`∑_{a=1}^9 p_a ‖[X_a, Y]‖_F² = (18/7) ‖Y‖_F²` for ALL `Y ∈ su(3)`. -/
theorem su3_adjoint_casimir (Y : SU3) :
    ∑ a : Fin 9, walkWeight a * normSq (bracket (walkGen a) Y) = (18 / 7 : ℝ) * normSq Y :=
  su3_adjoint_casimir_bilinear Y Y

/-- Orthogonal projection onto the standard 2D Cartan subalgebra `t₀` (diagonal entries). -/
def projCartan0 (Y : SU3) : SU3 := ⟨0, 0, 0, 0, 0, 0, Y.d1, Y.d2⟩

/-- Orthogonal projection onto `t₀⊥` (off-diagonal root space). -/
def projCartan0Perp (Y : SU3) : SU3 := ⟨Y.a0, Y.a1, Y.a2, Y.b0, Y.b1, Y.b2, 0, 0⟩

theorem projCartan0_pythagorean (Y : SU3) :
    normSq Y = normSq (projCartan0 Y) + normSq (projCartan0Perp Y) := by
  unfold normSq inner projCartan0 projCartan0Perp; ring

/-- **Campaign 9 Theorem A1(2) — Exact Pythagorean Maximal-Torus Escape on `t₀`:**
`∑_{a=1}^9 p_a ‖Π_{t₀⊥}([X_a, Y])‖_F² = (18/7)‖Y_∥‖_F² + (12/7)‖Y_⊥‖_F² ∈ [(12/7)‖Y‖_F², (18/7)‖Y‖_F²]`. -/
theorem su3_pythagorean_torus_escape_standard (Y : SU3) :
    (∑ a : Fin 9, walkWeight a * normSq (projCartan0Perp (bracket (walkGen a) Y)) =
      (18 / 7 : ℝ) * normSq (projCartan0 Y) + (12 / 7 : ℝ) * normSq (projCartan0Perp Y)) ∧
    ((12 / 7 : ℝ) * normSq Y ≤
      ∑ a : Fin 9, walkWeight a * normSq (projCartan0Perp (bracket (walkGen a) Y))) ∧
    (∑ a : Fin 9, walkWeight a * normSq (projCartan0Perp (bracket (walkGen a) Y)) ≤
      (18 / 7 : ℝ) * normSq Y) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hid :
      ∑ a : Fin 9, walkWeight a * normSq (projCartan0Perp (bracket (walkGen a) Y)) =
        (18 / 7 : ℝ) * normSq (projCartan0 Y) + (12 / 7 : ℝ) * normSq (projCartan0Perp Y) := by
    rw [sum_fin9]
    simp only [walkWeight, walkGen, normSq, inner, projCartan0, projCartan0Perp, bracket]
    ring_nf
    simp only [hs]
    ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid, projCartan0_pythagorean Y]
    linarith [normSq_nonneg (projCartan0 Y)]
  · rw [hid, projCartan0_pythagorean Y]
    linarith [normSq_nonneg (projCartan0Perp Y)]

/-- Orthogonal projection onto the complement of a subspace spanned by an orthonormal pair `(H₁, H₂)`. -/
def projPerp2 (H1 H2 W : SU3) : SU3 :=
  W - (inner H1 W • H1 + inner H2 W • H2)

/-- Helper: Pythagorean norm of projection onto `{H₁, H₂}⊥` for orthonormal `H₁, H₂`. -/
theorem normSq_projPerp2 (H1 H2 W : SU3)
    (h1 : normSq H1 = 1) (h2 : normSq H2 = 1) (h12 : inner H1 H2 = 0) :
    normSq (projPerp2 H1 H2 W) = normSq W - inner H1 W ^ 2 - inner H2 W ^ 2 := by
  unfold projPerp2 normSq
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right]
  rw [inner_symm W H1, inner_symm W H2, inner_symm H2 H1]
  have h1' : inner H1 H1 = 1 := h1
  have h2' : inner H2 H2 = 1 := h2
  rw [h1', h2', h12]
  ring

/-- **Campaign 9 Theorem A1(2) — Abstract Pythagorean Maximal-Torus Escape for ANY Cartan Subalgebra:**
For ANY abelian 2D subalgebra `t = span(H₁, H₂)` spanned by an orthonormal commuting pair
`([H₁, H₂] = 0)` whose root action satisfies `‖[H₁, Y_⊥]‖² + ‖[H₂, Y_⊥]‖² = 2 ‖Y_⊥‖²`
(true for every maximal torus `t = Ad(g) t₀` since all 6 roots of `SU(3)` have squared length `2`),
`∑_{a=1}^9 p_a ‖Π_{t⊥}([X_a, Y])‖_F² = (18/7)‖Y_∥‖_F² + (12/7)‖Y_⊥‖_F² ∈ [(12/7)‖Y‖_F², (18/7)‖Y‖_F²]`. -/
theorem su3_pythagorean_torus_escape_abstract (H1 H2 Y : SU3)
    (h1 : normSq H1 = 1) (h2 : normSq H2 = 1) (h12 : inner H1 H2 = 0)
    (hcomm : bracket H1 H2 = 0)
    (hroot : normSq (bracket H1 (projPerp2 H1 H2 Y)) + normSq (bracket H2 (projPerp2 H1 H2 Y)) =
      2 * normSq (projPerp2 H1 H2 Y)) :
    let Ypar := inner H1 Y • H1 + inner H2 Y • H2
    let Yperp := projPerp2 H1 H2 Y
    (∑ a : Fin 9, walkWeight a * normSq (projPerp2 H1 H2 (bracket (walkGen a) Y)) =
      (18 / 7 : ℝ) * normSq Ypar + (12 / 7 : ℝ) * normSq Yperp) ∧
    ((12 / 7 : ℝ) * normSq Y ≤
      ∑ a : Fin 9, walkWeight a * normSq (projPerp2 H1 H2 (bracket (walkGen a) Y))) ∧
    (∑ a : Fin 9, walkWeight a * normSq (projPerp2 H1 H2 (bracket (walkGen a) Y)) ≤
      (18 / 7 : ℝ) * normSq Y) := by
  intro Ypar Yperp
  have hYsplit : Y = Ypar + Yperp := by
    show Y = add (add (smul (inner H1 Y) H1) (smul (inner H2 Y) H2))
      (sub Y (add (smul (inner H1 Y) H1) (smul (inner H2 Y) H2)))
    ext <;> simp [add, sub, neg, smul] <;> ring
  have hnormY : normSq Y = normSq Ypar + normSq Yperp := by
    have hp := normSq_projPerp2 H1 H2 Y h1 h2 h12
    have hpar : normSq Ypar = inner H1 Y ^ 2 + inner H2 Y ^ 2 := by
      dsimp only [Ypar]; unfold normSq
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_symm H2 H1]
      have h1' : inner H1 H1 = 1 := h1
      have h2' : inner H2 H2 = 1 := h2
      rw [h1', h2', h12]; ring
    linarith
  have hzero_add : ∀ W : SU3, (0 : SU3) + W = W := fun W => by
    show add zero W = W; ext <;> simp [add, zero]
  have hsmul_zero : ∀ c : ℝ, c • (0 : SU3) = 0 := fun c => by
    show smul c zero = zero; ext <;> simp [smul, zero]
  have hbracket_self : ∀ X : SU3, bracket X X = 0 := fun X => by
    show bracket X X = zero; ext <;> simp [bracket, zero] <;> ring
  have hbracket_H1_Ypar : bracket H1 Ypar = 0 := by
    dsimp only [Ypar]
    rw [bracket_add_right, bracket_smul_right, bracket_smul_right, hcomm, hbracket_self,
      hsmul_zero, hsmul_zero, hzero_add]
  have hbracket_H2_Ypar : bracket H2 Ypar = 0 := by
    dsimp only [Ypar]
    have h21 : bracket H2 H1 = 0 := by
      rw [bracket_anticomm, hcomm]
      show neg zero = zero; ext <;> simp [neg, zero]
    rw [bracket_add_right, bracket_smul_right, bracket_smul_right, h21, hbracket_self,
      hsmul_zero, hsmul_zero, hzero_add]
  have hH1_Y : bracket H1 Y = bracket H1 Yperp := by
    conv_lhs => rw [hYsplit]
    rw [bracket_add_right, hbracket_H1_Ypar, hzero_add]
  have hH2_Y : bracket H2 Y = bracket H2 Yperp := by
    conv_lhs => rw [hYsplit]
    rw [bracket_add_right, hbracket_H2_Ypar, hzero_add]
  have hterm : ∀ a : Fin 9,
      walkWeight a * normSq (projPerp2 H1 H2 (bracket (walkGen a) Y)) =
      walkWeight a * normSq (bracket (walkGen a) Y) -
      walkWeight a * inner (walkGen a) (bracket Y H1) * inner (walkGen a) (bracket Y H1) -
      walkWeight a * inner (walkGen a) (bracket Y H2) * inner (walkGen a) (bracket Y H2) := by
    intro a
    rw [normSq_projPerp2 H1 H2 (bracket (walkGen a) Y) h1 h2 h12,
      inner_symm H1, inner_symm H2, inner_ad_inv, inner_ad_inv]
    ring
  have hsum :
      ∑ a : Fin 9, walkWeight a * normSq (projPerp2 H1 H2 (bracket (walkGen a) Y)) =
      (18 / 7 : ℝ) * normSq Y -
      (3 / 7 : ℝ) * normSq (bracket Y H1) -
      (3 / 7 : ℝ) * normSq (bracket Y H2) := by
    simp_rw [hterm, Finset.sum_sub_distrib]
    rw [su3_adjoint_casimir Y, su3_frame_isotropy (bracket Y H1) (bracket Y H1),
      su3_frame_isotropy (bracket Y H2) (bracket Y H2)]
    rfl
  have hanti1 : normSq (bracket Y H1) = normSq (bracket H1 Y) := by
    rw [bracket_anticomm Y H1, normSq_neg]
  have hanti2 : normSq (bracket Y H2) = normSq (bracket H2 Y) := by
    rw [bracket_anticomm Y H2, normSq_neg]
  have hid :
      ∑ a : Fin 9, walkWeight a * normSq (projPerp2 H1 H2 (bracket (walkGen a) Y)) =
        (18 / 7 : ℝ) * normSq Ypar + (12 / 7 : ℝ) * normSq Yperp := by
    rw [hsum, hanti1, hanti2, hH1_Y, hH2_Y]
    linarith
  refine ⟨hid, ?_, ?_⟩
  · rw [hid, hnormY]; linarith [normSq_nonneg Ypar]
  · rw [hid, hnormY]; linarith [normSq_nonneg Yperp]

/-- **Campaign 9 Theorem A1(3) — Exact 1D-Line Escape Identity:**
For ANY unit vector `u ∈ su(3)` (`‖u‖_F² = 1`) and `Y ∈ su(3)`,
`∑_{a=1}^9 p_a ‖Π_{u⊥}([X_a, Y])‖_F² = (18/7)‖Y‖_F² - (3/7)‖[Y, u]‖_F²`. -/
theorem su3_line_escape_identity (u Y : SU3) (hu : normSq u = 1) :
    ∑ a : Fin 9, walkWeight a * normSq (bracket (walkGen a) Y - inner u (bracket (walkGen a) Y) • u) =
      (18 / 7 : ℝ) * normSq Y - (3 / 7 : ℝ) * normSq (bracket Y u) := by
  have hterm : ∀ a : Fin 9,
      walkWeight a * normSq (bracket (walkGen a) Y - inner u (bracket (walkGen a) Y) • u) =
      walkWeight a * normSq (bracket (walkGen a) Y) -
      walkWeight a * inner (walkGen a) (bracket Y u) * inner (walkGen a) (bracket Y u) := by
    intro a
    set W := bracket (walkGen a) Y
    have hproj : normSq (W - inner u W • u) = normSq W - inner u W ^ 2 := by
      unfold normSq
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_symm W u]
      have hu' : inner u u = 1 := hu
      rw [hu']; ring
    rw [hproj, inner_symm u W]
    dsimp only [W]
    rw [inner_ad_inv]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [su3_adjoint_casimir Y, su3_frame_isotropy (bracket Y u) (bracket Y u)]
  rfl

/-- Unnormalized rational orthogonal basis `{e₀, ..., e₇}` of `su(3)` with weights
`w₀..w₅ = 1/2, w₆ = 1/2, w₇ = 1/6` satisfying exact Parseval `‖X‖² = ∑ w_α ⟪e_α, X⟫²`
and exact adjoint Casimir `∑ w_α ‖[e_α, Z]‖² = 6 ‖Z‖²`. -/
def orthBasis : Fin 8 → SU3
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, 1, -1⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 1, 1⟩

noncomputable def orthWeight : Fin 8 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2
  | 2 => 1 / 2
  | 3 => 1 / 2
  | 4 => 1 / 2
  | 5 => 1 / 2
  | 6 => 1 / 2
  | 7 => 1 / 6

theorem su3_parseval (X : SU3) :
    ∑ α : Fin 8, orthWeight α * inner (orthBasis α) X ^ 2 = normSq X := by
  simp only [Fin.sum_univ_eight, orthWeight, orthBasis, normSq, inner]
  ring

theorem su3_orth_casimir (Z : SU3) :
    ∑ α : Fin 8, orthWeight α * normSq (bracket Z (orthBasis α)) = 6 * normSq Z := by
  simp only [Fin.sum_univ_eight, orthWeight, orthBasis, normSq, inner, bracket]
  ring

/-- **Campaign 9 Theorem A2 (General 1-Step Commutator Covariance Transfer Law):**
If `(U_i, μ_i)` and `(V_j, ν_j)` are ANY two finite isotropic distributions on `su(3)` with
scalar covariances `c_U` and `c_V` (`∑ μ_i ⟪U_i, W⟫² = c_U ‖W‖²` and `∑ ν_j ⟪V_j, W⟫² = c_V ‖W‖²`),
then their Lie-bracket distribution `([U_i, V_j], μ_i ν_j)` is strictly isotropic with exact
scalar covariance `6 * c_U * c_V`! -/
theorem su3_isotropic_commutator_covariance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → SU3) (μ : ι → ℝ) (cU : ℝ)
    (hU : ∀ W : SU3, ∑ i : ι, μ i * inner (U i) W ^ 2 = cU * normSq W)
    (V : κ → SU3) (ν : κ → ℝ) (cV : ℝ)
    (hV : ∀ W : SU3, ∑ j : κ, ν j * inner (V j) W ^ 2 = cV * normSq W)
    (Z : SU3) :
    ∑ i : ι, ∑ j : κ, (μ i * ν j) * inner (bracket (U i) (V j)) Z ^ 2 =
      (6 * cU * cV) * normSq Z := by
  have hstep1 :
      ∑ i : ι, ∑ j : κ, (μ i * ν j) * inner (bracket (U i) (V j)) Z ^ 2 =
      cU * ∑ j : κ, ν j * normSq (bracket (V j) Z) := by
    rw [Finset.sum_comm]
    calc ∑ j : κ, ∑ i : ι, (μ i * ν j) * inner (bracket (U i) (V j)) Z ^ 2
        = ∑ j : κ, ν j * ∑ i : ι, μ i * inner (U i) (bracket (V j) Z) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [inner_ad_inv]; ring
      _ = ∑ j : κ, ν j * (cU * normSq (bracket (V j) Z)) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hU]
      _ = cU * ∑ j : κ, ν j * normSq (bracket (V j) Z) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
  have hstep2 : ∑ j : κ, ν j * normSq (bracket (V j) Z) = (6 * cV) * normSq Z := by
    calc ∑ j : κ, ν j * normSq (bracket (V j) Z)
        = ∑ j : κ, ν j * ∑ α : Fin 8, orthWeight α * inner (orthBasis α) (bracket (V j) Z) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => by rw [su3_parseval]
      _ = ∑ α : Fin 8, orthWeight α * ∑ j : κ, ν j * inner (V j) (bracket Z (orthBasis α)) ^ 2 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [inner_symm (orthBasis α), inner_ad_inv]; ring
      _ = ∑ α : Fin 8, orthWeight α * (cV * normSq (bracket Z (orthBasis α))) := by
            refine Finset.sum_congr rfl fun α _ => by rw [hV]
      _ = cV * ∑ α : Fin 8, orthWeight α * normSq (bracket Z (orthBasis α)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by ring
      _ = cV * (6 * normSq Z) := by rw [su3_orth_casimir]
      _ = (6 * cV) * normSq Z := by ring
  rw [hstep1, hstep2]
  ring

/-- Balanced depth-`k` Solovay–Kitaev scalar covariance sequence `c₀ = 3/7`, `c_{k+1} = 6 c_k²`. -/
def skBalCov : ℕ → ℚ
  | 0 => 3 / 7
  | k + 1 => 6 * skBalCov k ^ 2

/-- **Campaign 9 Theorem A2 (Exact Balanced Solovay–Kitaev Covariance Closed Form):**
For every `k ∈ ℕ`, `c_k = (1/6) * (18/7)^(2^k)`. -/
theorem sk_balanced_covariance_closed_form (k : ℕ) :
    skBalCov k = (1 / 6 : ℚ) * (18 / 7 : ℚ) ^ (2 ^ k) := by
  induction k with
  | zero => norm_num [skBalCov]
  | succ k ih =>
    simp only [skBalCov, ih, pow_succ]
    rw [pow_mul]
    ring

/-- Right-nested depth-`m` commutator chain covariance sequence `d₀ = 3/7`, `d_{m+1} = (18/7) d_m`. -/
def skNestCov : ℕ → ℚ
  | 0 => 3 / 7
  | m + 1 => (18 / 7) * skNestCov m

/-- **Campaign 9 Theorem A2 (Exact Right-Nested Covariance Closed Form):**
For every `m ∈ ℕ`, `d_m = (3/7) * (18/7)^m`. -/
theorem sk_nested_covariance_closed_form (m : ℕ) :
    skNestCov m = (3 / 7 : ℚ) * (18 / 7 : ℚ) ^ m := by
  induction m with
  | zero => norm_num [skNestCov]
  | succ m ih =>
    simp only [skNestCov, ih, pow_succ]
    ring

end SU3

end SU3SolovayKitaev

/-! ============================================================================
    SECTION 2: CAMPAIGN 10 · THEOREMS 1, 2, 3 & 4
    Zero-Error Graph Capacity Single-Letter Trichotomy, Odd-Cycle Dichotomy,
    `k`-Block Line-Graph Intersection Dimension & Exact Cocktail-Party Theorem
    ============================================================================ -/

section ZeroErrorCapacityTrichotomy

universe u

/-- Hidden-`x` `q`-representation of a simple graph `G`: `q` output maps `f : Fin q → V → Z`
whose output sets `S(v) = {f x v | x : Fin q}` intersect for distinct vertices iff they are
adjacent in `G`. -/
def HasHiddenRep {V : Type u} (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ (Z : Type u) (f : Fin q → V → Z),
    ∀ u v : V, u ≠ v → (G.Adj u v ↔ ∃ x₁ x₂ : Fin q, f x₁ u = f x₂ v)

/-- Revealed-`x` (disjoint-image) `q`-representation of `G` (as in `clean.tex` Theorem 15.2):
`f x₁ u = f x₂ v` is only possible when `x₁ = x₂`. -/
def HasRevealedRep {V : Type u} (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ (Z : Type u) (f : Fin q → V → Z),
    (∀ x₁ x₂ : Fin q, ∀ u v : V, f x₁ u = f x₂ v → x₁ = x₂) ∧
    (∀ u v : V, u ≠ v → (G.Adj u v ↔ ∃ x : Fin q, f x u = f x v))

/-- Clique-cover vertex degree `θ_deg(G) ≤ q`: `E(G)` is covered by a finite family `C` of cliques
such that every vertex `v ∈ V` lies in at most `q` cliques of `C`.
At `q = 2`, by Krausz's theorem, this characterizes precisely all line graphs of multigraphs. -/
def HasCliqueCoverDegLe {V : Type u} [DecidableEq V] (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ C : Finset (Finset V),
    (∀ K ∈ C, ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) ∧
    (∀ u v : V, G.Adj u v → ∃ K ∈ C, u ∈ K ∧ v ∈ K) ∧
    (∀ v : V, (C.filter (fun K => v ∈ K)).card ≤ q)

/-- Confusability graph induced by ANY deterministic clean-first-link table `g : Fin q → Y → Z`. -/
def confusabilityGraph {Y Z : Type u} {q : ℕ} (g : Fin q → Y → Z) : SimpleGraph Y where
  Adj u v := u ≠ v ∧ ∃ x₁ x₂ : Fin q, g x₁ u = g x₂ v
  symm := ⟨fun _ _ ⟨hne, x₁, x₂, heq⟩ => ⟨hne.symm, x₂, x₁, heq.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- **Campaign 10 Theorem 1(2) — Exact Hidden-`x` / Clique-Cover Vertex-Degree Equivalence:**
For every finite simple graph `G` and every `q ≥ 1`,
`HasHiddenRep G q ↔ HasCliqueCoverDegLe G q`.
In particular, at binary `q = 2`, a graph admits a hidden-`x` binary representation if and only
if it has a clique edge-cover of vertex degree `≤ 2` (i.e., is a line graph of a multigraph). -/
theorem hasHiddenRep_iff_hasCliqueCoverDegLe {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {q : ℕ} (_hq : 1 ≤ q) :
    HasHiddenRep G q ↔ HasCliqueCoverDegLe G q := by
  classical
  constructor
  · rintro ⟨Z, f, hf⟩
    let allZ : Finset Z := Finset.univ.biUnion fun x => Finset.univ.image (f x)
    let fiber : Z → Finset V := fun z => Finset.univ.filter fun v => ∃ x : Fin q, f x v = z
    refine ⟨allZ.image fiber, ?_, ?_, ?_⟩
    · intro K hK u hu v hv huv
      rcases Finset.mem_image.mp hK with ⟨z, _, rfl⟩
      rcases (Finset.mem_filter.mp hu).2 with ⟨x₁, hx₁⟩
      rcases (Finset.mem_filter.mp hv).2 with ⟨x₂, hx₂⟩
      exact (hf u v huv).2 ⟨x₁, x₂, hx₁.trans hx₂.symm⟩
    · intro u v hadj
      rcases (hf u v hadj.ne).1 hadj with ⟨x₁, x₂, heq⟩
      refine ⟨fiber (f x₁ u), Finset.mem_image.mpr ⟨f x₁ u, ?_, rfl⟩, ?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨x₁, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₁, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₂, heq.symm⟩
    · intro v
      have hsub : (allZ.image fiber).filter (fun K => v ∈ K) ⊆
          (Finset.univ : Finset (Fin q)).image (fun x => fiber (f x v)) := by
        intro K hK
        rcases Finset.mem_filter.mp hK with ⟨hKim, hvK⟩
        rcases Finset.mem_image.mp hKim with ⟨z, _, rfl⟩
        rcases (Finset.mem_filter.mp hvK).2 with ⟨x, hxv⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by rw [hxv]⟩
      calc ((allZ.image fiber).filter (fun K => v ∈ K)).card
          ≤ ((Finset.univ : Finset (Fin q)).image (fun x => fiber (f x v))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
        _ = q := by simp
  · rintro ⟨C, hclique, hcover, hdeg⟩
    let Z := Sum (Finset V) V
    let inc : V → Finset (Finset V) := fun v => C.filter (fun K => v ∈ K)
    let f : Fin q → V → Z := fun x v =>
      let L := (inc v).toList
      if hL : L.length = 0 then Sum.inr v
      else if hx : x.val < L.length then Sum.inl (L.get ⟨x.val, hx⟩)
      else Sum.inl (L.get ⟨0, Nat.pos_of_ne_zero hL⟩)
    refine ⟨Z, f, fun u v huv => ?_⟩
    have hmem_f : ∀ (x : Fin q) (w : V) (K : Finset V),
        f x w = Sum.inl K → K ∈ inc w := by
      intro x w K hfx
      dsimp only [f] at hfx
      split_ifs at hfx with hL hx
      · injection hfx with hK
        rw [← hK]
        exact (Finset.mem_toList).mp (List.get_mem _ _)
      · injection hfx with hK
        rw [← hK]
        exact (Finset.mem_toList).mp (List.get_mem _ _)
    have hex_f : ∀ (w : V) (K : Finset V), K ∈ inc w → ∃ x : Fin q, f x w = Sum.inl K := by
      intro w K hKw
      have hKL : K ∈ (inc w).toList := Finset.mem_toList.mpr hKw
      obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hKL
      have hlen_le : (inc w).toList.length ≤ q := by
        rw [Finset.length_toList]; exact hdeg w
      have hlt_q : idx.val < q := lt_of_lt_of_le idx.isLt hlen_le
      have hne0 : (inc w).toList.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt idx.isLt)
      refine ⟨⟨idx.val, hlt_q⟩, ?_⟩
      dsimp only [f]
      rw [dite_eq_right hne0, dite_eq_left idx.isLt]
      exact congrArg Sum.inl hidx_eq
    constructor
    · intro hadj
      rcases hcover u v hadj with ⟨K, hKC, huK, hvK⟩
      rcases hex_f u K (Finset.mem_filter.mpr ⟨hKC, huK⟩) with ⟨x₁, hx₁⟩
      rcases hex_f v K (Finset.mem_filter.mpr ⟨hKC, hvK⟩) with ⟨x₂, hx₂⟩
      exact ⟨x₁, x₂, hx₁.trans hx₂.symm⟩
    · rintro ⟨x₁, x₂, heq⟩
      cases hfu : f x₁ u with
      | inr w =>
        have hwu : w = u := by
          dsimp only [f] at hfu
          split_ifs at hfu with hL hx
          injection hfu with h; exact h.symm
        have hfv : f x₂ v = Sum.inr w := heq.symm.trans hfu
        have hwv : w = v := by
          dsimp only [f] at hfv
          split_ifs at hfv with hL hx
          injection hfv with h; exact h.symm
        exact absurd (hwu.symm.trans hwv) huv
      | inl K =>
        have hKu := Finset.mem_filter.mp (hmem_f x₁ u K hfu)
        have hKv := Finset.mem_filter.mp (hmem_f x₂ v K (heq.symm.trans hfu))
        exact hclique K hKu.1 u hKu.2 v hKv.2 huv

/-- **Campaign 10 Theorem 1(3a) — Absolute Single-Letter Wall for ALL Clean-First-Link Tables:**
EVERY deterministic clean-first-link table `g : Fin q → Y → Z` (`q ≥ 1`) produces a confusability
graph satisfying `θ_deg(G(g)) ≤ q`. -/
theorem confusabilityGraph_hasCliqueCoverDegLe {Y Z : Type u} [Fintype Y] [DecidableEq Y]
    {q : ℕ} (hq : 1 ≤ q) (g : Fin q → Y → Z) :
    HasCliqueCoverDegLe (confusabilityGraph g) q :=
  (hasHiddenRep_iff_hasCliqueCoverDegLe (confusabilityGraph g) hq).1
    ⟨Z, g, fun _ _ hne => ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩⟩

/-- **Campaign 10 Theorem 1(3b) — Exact `K_{1, q+1}`-Freeness Obstruction:**
If `θ_deg(G) ≤ q`, then `G` cannot contain an induced star `K_{1, q+1}` (a center `c` adjacent
to `q + 1` pairwise non-adjacent leaves `ℓ₀, ..., ℓ_q`). At `q = 2`, this rules out the claw
`K_{1,3}` and every graph containing an induced claw! -/
theorem claw_free_of_hasCliqueCoverDegLe {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) (q : ℕ) (hcov : HasCliqueCoverDegLe G q)
    (c : V) (leaves : Fin (q + 1) → V)
    (hadj : ∀ i : Fin (q + 1), G.Adj c (leaves i)) :
    ∃ i j : Fin (q + 1), i ≠ j ∧ (leaves i = leaves j ∨ G.Adj (leaves i) (leaves j)) := by
  classical
  rcases hcov with ⟨C, hclique, hcover, hdeg⟩
  let Sc : Finset (Finset V) := C.filter (fun K => c ∈ K)
  have hpick : ∀ i : Fin (q + 1), ∃ K : {K // K ∈ Sc}, leaves i ∈ K.1 := by
    intro i
    rcases hcover c (leaves i) (hadj i) with ⟨K, hKC, hcK, hlK⟩
    exact ⟨⟨K, Finset.mem_filter.mpr ⟨hKC, hcK⟩⟩, hlK⟩
  choose φ hφ using hpick
  have hlt : Fintype.card {K // K ∈ Sc} < Fintype.card (Fin (q + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact Nat.lt_succ_of_le (hdeg c)
  obtain ⟨i, j, hij, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hlt
  refine ⟨i, j, hij, ?_⟩
  by_cases hle : leaves i = leaves j
  · exact Or.inl hle
  · right
    have hKmem : (φ i).1 ∈ C := (Finset.mem_filter.mp (φ i).2).1
    have hli : leaves i ∈ (φ i).1 := hφ i
    have hlj : leaves j ∈ (φ i).1 := by rw [hφeq]; exact hφ j
    exact hclique (φ i).1 hKmem (leaves i) hli (leaves j) hlj hle

/-- **Campaign 10 Theorem 2(2) — Triangle-Free Revealed-`x` Proper `q`-Edge-Coloring:**
For any `q ≥ 1`, every triangle-free graph `G` admitting a revealed-`x` `q`-representation admits
a proper `q`-edge-coloring `col`: every edge `(u, v)` receives a color `col u v : Fin q` with
`col u v = col v u`, and no vertex `v` is incident to two distinct neighbors of the same color. -/
theorem revealedRep_triangleFree_properEdgeColoring {V : Type u} (G : SimpleGraph V) {q : ℕ}
    (hq : 1 ≤ q)
    (htf : ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    (hrev : HasRevealedRep G q) :
    ∃ col : V → V → Fin q,
      (∀ u v, G.Adj u v → col u v = col v u) ∧
      (∀ u v w, G.Adj u v → G.Adj v w → u ≠ w → col u v ≠ col v w) := by
  classical
  rcases hrev with ⟨Z, f, _, hf⟩
  let colors : V → V → Finset (Fin q) := fun u v =>
    Finset.univ.filter fun x => f x u = f x v
  have hne : ∀ u v, G.Adj u v → (colors u v).Nonempty := by
    intro u v h
    rcases (hf u v h.ne).1 h with ⟨x, hx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hsym : ∀ u v, colors u v = colors v u := by
    intro u v; ext x; simp [colors, eq_comm]
  let d0 : Fin q := ⟨0, hq⟩
  let col : V → V → Fin q := fun u v =>
    if h : (colors u v).Nonempty then (colors u v).min' h else d0
  refine ⟨col, ?_, ?_⟩
  · intro u v _
    dsimp only [col]
    simp_rw [hsym u v]
  · intro u v w huv hvw huw hcol
    have h1 : (colors u v).Nonempty := hne u v huv
    have h2 : (colors v w).Nonempty := hne v w hvw
    have hm1 : col u v ∈ colors u v := by
      dsimp only [col]; rw [dite_eq_left h1]; exact Finset.min'_mem _ h1
    have hm2 : col v w ∈ colors v w := by
      dsimp only [col]; rw [dite_eq_left h2]; exact Finset.min'_mem _ h2
    have heq1 : f (col u v) u = f (col u v) v := (Finset.mem_filter.mp hm1).2
    have heq2 : f (col v w) v = f (col v w) w := (Finset.mem_filter.mp hm2).2
    rw [← hcol] at heq2
    have hadj_uw : G.Adj u w := (hf u w huw).2 ⟨col u v, heq1.trans heq2⟩
    exact htf u v w huv hvw hadj_uw

/-- Cycle graph `C_n` on `Fin n`: `i` and `j` are adjacent iff they are distinct and
`(i + 1) % n = j` or `(j + 1) % n = i` (no `[NeZero n]` typeclass needed!). -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- **Campaign 10 Theorem 1(1) — Binary Revealed-`x` Failure on ALL Odd Cycles `C_{2k+1}` (`k ≥ 2`):**
Every odd cycle of length `2k + 1 ≥ 5` (in particular `C₅`, `C₇`, ...) is triangle-free and has
NO revealed-`x` binary (`q = 2`) representation! -/
theorem oddCycle_not_hasRevealedRep_two (k : ℕ) (hk : 2 ≤ k) :
    ¬ HasRevealedRep (cycleGraph (2 * k + 1)) 2 := by
  intro hrev
  set n := 2 * k + 1 with hn_def
  have hn5 : 5 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hmod1 : ∀ a : ℕ, a < n → (a + 1) % n = if a + 1 = n then 0 else a + 1 := by
    intro a ha
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have htf : ∀ u v w : Fin n,
      (cycleGraph n).Adj u v → (cycleGraph n).Adj v w → ¬ (cycleGraph n).Adj u w := by
    intro u v w ⟨hne_uv, huv⟩ ⟨hne_vw, hvw⟩ ⟨hne_uw, huw⟩
    have hu : u.val < n := u.isLt
    have hv : v.val < n := v.isLt
    have hw : w.val < n := w.isLt
    have huv_ne : u.val ≠ v.val := fun h => hne_uv (Fin.ext h)
    have hvw_ne : v.val ≠ w.val := fun h => hne_vw (Fin.ext h)
    have huw_ne : u.val ≠ w.val := fun h => hne_uw (Fin.ext h)
    rw [hmod1 u.val hu, hmod1 v.val hv] at huv
    rw [hmod1 v.val hv, hmod1 w.val hw] at hvw
    rw [hmod1 u.val hu, hmod1 w.val hw] at huw
    rcases huv with h1 | h1 <;> rcases hvw with h2 | h2 <;> rcases huw with h3 | h3 <;>
      split_ifs at * <;> omega
  obtain ⟨col, _, hprop⟩ :=
    revealedRep_triangleFree_properEdgeColoring (cycleGraph n) (by omega) htf hrev
  let vtx : ℕ → Fin n := fun m => ⟨m % n, Nat.mod_lt m hn_pos⟩
  have hadj_step : ∀ m : ℕ, (cycleGraph n).Adj (vtx m) (vtx (m + 1)) := by
    intro m
    refine ⟨?_, Or.inl ?_⟩
    · intro heq
      have hv := congrArg Fin.val heq
      dsimp only [vtx] at hv
      have hm_lt : m % n < n := Nat.mod_lt m hn_pos
      have h1 : (m + 1) % n = (m % n + 1) % n := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [h1, hmod1 (m % n) hm_lt] at hv
      split_ifs at hv <;> omega
    · dsimp only [vtx]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hne_two : ∀ m : ℕ, vtx m ≠ vtx (m + 2) := by
    intro m heq
    have hv := congrArg Fin.val heq
    dsimp only [vtx] at hv
    have hm_lt : m % n < n := Nat.mod_lt m hn_pos
    have h2 : (m + 2) % n = (m % n + 2) % n := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < n)]
    have hmod2 : ∀ a : ℕ, a < n → (a + 2) % n = if a + 2 < n then a + 2 else a + 2 - n := by
      intro a ha
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2, hmod2 (m % n) hm_lt] at hv
    split_ifs at hv <;> omega
  let e : ℕ → Fin 2 := fun m => col (vtx m) (vtx (m + 1))
  have halt : ∀ m : ℕ, e (m + 1) ≠ e m := fun m heq =>
    hprop (vtx m) (vtx (m + 1)) (vtx (m + 2)) (hadj_step m) (hadj_step (m + 1)) (hne_two m) heq.symm
  have hper : ∀ m : ℕ, e (m + 2) = e m := by
    intro m
    have h1 : (e (m + 1)).val ≠ (e m).val := fun h => halt m (Fin.ext h)
    have h2 : (e (m + 2)).val ≠ (e (m + 1)).val := fun h => halt (m + 1) (Fin.ext h)
    have ha := (e m).isLt
    have hb := (e (m + 1)).isLt
    have hc := (e (m + 2)).isLt
    exact Fin.ext (by omega)
  have heven : ∀ j : ℕ, e (2 * j) = e 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have : 2 * (j + 1) = 2 * j + 2 := by ring
      rw [this, hper, ih]
  have hwrap : e n = e 0 := by
    dsimp only [e, vtx]
    have h0 : (⟨n % n, Nat.mod_lt n hn_pos⟩ : Fin n) = ⟨0 % n, Nat.mod_lt 0 hn_pos⟩ := by
      apply Fin.ext; simp
    have h1 : (⟨(n + 1) % n, Nat.mod_lt (n + 1) hn_pos⟩ : Fin n) =
        ⟨(0 + 1) % n, Nat.mod_lt (0 + 1) hn_pos⟩ := by
      apply Fin.ext; simp
    rw [h0, h1]
  have hcontra := halt (2 * k)
  rw [← hn_def, hwrap, heven k] at hcontra
  exact hcontra rfl

/-- **Campaign 10 Theorem 1(2) — Positive Binary Hidden-`x` Witness on ALL Cycles `C_n` (`n ≥ 3`):**
Every cycle `C_n` (`n ≥ 3`), and in particular `C₅`, DOES admit a hidden-`x` binary (`q = 2`)
representation (via `f 0 i = i`, `f 1 i = (i + 1) % n`). Together with
`oddCycle_not_hasRevealedRep_two`, this establishes the exact binary hidden-`x` vs. revealed-`x`
separation on `C₅` and all `C_{2k+1}`! -/
theorem cycleGraph_hasHiddenRep_two (n : ℕ) (hn : 3 ≤ n) :
    HasHiddenRep (cycleGraph n) 2 := by
  have hn_pos : 0 < n := by omega
  let step : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨Fin n, fun x i => if x = 0 then i else step i, fun u v huv => ?_⟩
  constructor
  · rintro ⟨_, h1 | h2⟩
    · exact ⟨1, 0, Fin.ext (by simpa [step] using h1)⟩
    · exact ⟨0, 1, Fin.ext (by simpa [step] using h2.symm)⟩
  · rintro ⟨x₁, x₂, heq⟩
    fin_cases x₁ <;> fin_cases x₂ <;> simp at heq
    · exact absurd heq huv
    · exact ⟨huv, Or.inr (congrArg Fin.val heq).symm⟩
    · exact ⟨huv, Or.inl (congrArg Fin.val heq)⟩
    · have hv := congrArg Fin.val heq
      dsimp only [step] at hv
      have hu : u.val < n := u.isLt
      have hvv : v.val < n := v.isLt
      have hmod1 : ∀ a : ℕ, a < n → (a + 1) % n = if a + 1 = n then 0 else a + 1 := by
        intro a ha
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hmod1 u.val hu, hmod1 v.val hvv] at hv
      exact absurd (Fin.ext (by split_ifs at hv <;> omega)) huv

/-- `k`-block line-graph intersection cover (`lgdim(G) ≤ k`): `G` is the exact edge intersection
of `k` multigraph line-graph supergraphs `H_0, ..., H_{k-1}` (each obeying `θ_deg(H_j) ≤ 2`). -/
def HasLgCover {V : Type u} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : Fin k → SimpleGraph V,
    (∀ j : Fin k, HasCliqueCoverDegLe (H j) 2) ∧
    (∀ u v : V, G.Adj u v ↔ ∀ j : Fin k, (H j).Adj u v)

/-- **Campaign 10 Theorem 3(1) — Intersection Lower Bound `θ_deg(G) ≤ 2^k`:**
If `G` is the intersection of `k` multigraph line graphs (`HasLgCover G k`), then `G` admits a
hidden-`x` `2^k`-representation (so `θ_deg(G) ≤ 2^k`, i.e., `⌈log₂ θ_deg(G)⌉ ≤ lgdim(G)`). -/
theorem hasLgCover_implies_hasHiddenRep_pow {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hlg : HasLgCover G k) :
    HasHiddenRep G (2 ^ k) := by
  classical
  rcases hlg with ⟨H, hH, hinter⟩
  have hrep : ∀ j : Fin k, HasHiddenRep (H j) 2 := fun j =>
    (hasHiddenRep_iff_hasCliqueCoverDegLe (H j) (by omega)).2 (hH j)
  choose Z f hf using hrep
  let e : Fin (2 ^ k) ≃ (Fin k → Fin 2) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨∀ j : Fin k, Z j, fun b v j => f j (e b j) v, fun u v huv => ?_⟩
  rw [hinter u v]
  constructor
  · intro hadj
    have hstep : ∀ j : Fin k, ∃ x₁ x₂ : Fin 2, f j x₁ u = f j x₂ v := fun j =>
      (hf j u v huv).1 (hadj j)
    choose x₁ x₂ hx using hstep
    refine ⟨e.symm x₁, e.symm x₂, ?_⟩
    funext j
    simp [hx j]
  · rintro ⟨b₁, b₂, heq⟩ j
    exact (hf j u v huv).2 ⟨e b₁ j, e b₂ j, congrFun heq j⟩

/-- Strong product `G₁ ⊠ G₂` of two simple graphs. -/
def strongProd {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ × V₂) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ G₁.Adj p.1 q.1) ∧ (p.2 = q.2 ∨ G₂.Adj p.2 q.2)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ =>
    ⟨hne.symm, h1.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
     h2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- **Campaign 10 Theorem 3 (Strong-Product Subadditivity of `lgdim`):**
If `HasLgCover G₁ k₁` and `HasLgCover G₂ k₂`, then `HasLgCover (G₁ ⊠ G₂) (k₁ + k₂)`. -/
theorem hasLgCover_strongProd {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k₁ k₂ : ℕ)
    (h1 : HasLgCover G₁ k₁) (h2 : HasLgCover G₂ k₂) :
    HasLgCover (strongProd G₁ G₂) (k₁ + k₂) := by
  classical
  rcases h1 with ⟨H₁, hH₁, hinter₁⟩
  rcases h2 with ⟨H₂, hH₂, hinter₂⟩
  have hrep₁ : ∀ j : Fin k₁, HasHiddenRep (H₁ j) 2 := fun j =>
    (hasHiddenRep_iff_hasCliqueCoverDegLe (H₁ j) (by omega)).2 (hH₁ j)
  have hrep₂ : ∀ j : Fin k₂, HasHiddenRep (H₂ j) 2 := fun j =>
    (hasHiddenRep_iff_hasCliqueCoverDegLe (H₂ j) (by omega)).2 (hH₂ j)
  choose Z₁ f₁ hf₁ using hrep₁
  choose Z₂ f₂ hf₂ using hrep₂
  let L₁ : Fin k₁ → SimpleGraph (V₁ × V₂) := fun j =>
    { Adj := fun p q => p ≠ q ∧ (p.1 = q.1 ∨ (H₁ j).Adj p.1 q.1)
      symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun e => Or.inl e.symm) (fun a => Or.inr a.symm)⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let L₂ : Fin k₂ → SimpleGraph (V₁ × V₂) := fun j =>
    { Adj := fun p q => p ≠ q ∧ (p.2 = q.2 ∨ (H₂ j).Adj p.2 q.2)
      symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun e => Or.inl e.symm) (fun a => Or.inr a.symm)⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hL₁_cov : ∀ j : Fin k₁, HasCliqueCoverDegLe (L₁ j) 2 := fun j =>
    (hasHiddenRep_iff_hasCliqueCoverDegLe (L₁ j) (by omega)).1
      ⟨Z₁ j, fun x p => f₁ j x p.1, fun p q hpq => by
        constructor
        · rintro ⟨_, h1eq | h1adj⟩
          · exact ⟨0, 0, congrArg (f₁ j 0) h1eq⟩
          · exact (hf₁ j p.1 q.1 h1adj.ne).1 h1adj
        · rintro ⟨x₁, x₂, heq⟩
          refine ⟨hpq, ?_⟩
          by_cases h1eq : p.1 = q.1
          · exact Or.inl h1eq
          · exact Or.inr ((hf₁ j p.1 q.1 h1eq).2 ⟨x₁, x₂, heq⟩)⟩
  have hL₂_cov : ∀ j : Fin k₂, HasCliqueCoverDegLe (L₂ j) 2 := fun j =>
    (hasHiddenRep_iff_hasCliqueCoverDegLe (L₂ j) (by omega)).1
      ⟨Z₂ j, fun x p => f₂ j x p.2, fun p q hpq => by
        constructor
        · rintro ⟨_, h2eq | h2adj⟩
          · exact ⟨0, 0, congrArg (f₂ j 0) h2eq⟩
          · exact (hf₂ j p.2 q.2 h2adj.ne).1 h2adj
        · rintro ⟨x₁, x₂, heq⟩
          refine ⟨hpq, ?_⟩
          by_cases h2eq : p.2 = q.2
          · exact Or.inl h2eq
          · exact Or.inr ((hf₂ j p.2 q.2 h2eq).2 ⟨x₁, x₂, heq⟩)⟩
  refine ⟨Fin.append L₁ L₂, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simpa [Fin.append_left] using hL₁_cov j₁
    · simpa [Fin.append_right] using hL₂_cov j₂
  · intro p q
    constructor
    · rintro ⟨hpq, h1p, h2p⟩ j
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
      · simp only [Fin.append_left]
        refine ⟨hpq, h1p.elim Or.inl (fun ha => Or.inr ((hinter₁ p.1 q.1).1 ha j₁))⟩
      · simp only [Fin.append_right]
        refine ⟨hpq, h2p.elim Or.inl (fun ha => Or.inr ((hinter₂ p.2 q.2).1 ha j₂))⟩
    · intro hall
      by_cases hpq : p = q
      · subst hpq
        have h1f := (hinter₁ p.1 p.1).2
        exfalso
        by_cases hk1 : k₁ = 0
        · subst hk1
          exact G₁.loopless.irrefl p.1 (h1f fun j => Fin.elim0 j)
        · have j0 : Fin k₁ := ⟨0, Nat.pos_of_ne_zero hk1⟩
          have h := hall (Fin.castAdd k₂ j0)
          simp only [Fin.append_left] at h
          exact h.1 rfl
      · refine ⟨hpq, ?_, ?_⟩
        · by_cases h1eq : p.1 = q.1
          · exact Or.inl h1eq
          · refine Or.inr ((hinter₁ p.1 q.1).2 fun j₁ => ?_)
            have h := hall (Fin.castAdd k₂ j₁)
            simp only [Fin.append_left] at h
            exact h.2.resolve_left h1eq
        · by_cases h2eq : p.2 = q.2
          · exact Or.inl h2eq
          · refine Or.inr ((hinter₂ p.2 q.2).2 fun j₂ => ?_)
            have h := hall (Fin.natAdd k₁ j₂)
            simp only [Fin.append_right] at h
            exact h.2.resolve_left h2eq

/-- Cocktail-party graph `G_m = K_{2m} - m K₂` on `Fin m × Bool`:
`(i, b)` and `(j, c)` are adjacent iff `i ≠ j` (`m` disjoint non-edges `{(i, F), (i, T)}`). -/
def cocktailParty (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj p q := p.1 ≠ q.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- The 7-vertex Bermond–Meyer minimal forbidden induced subgraph `K_{2,2,2} + K₁`
on `Option (Fin 3 × Bool)`: `none` is a universal vertex adjacent to all 6 vertices of
`K_{2,2,2} = cocktailParty 3`. -/
def k222PlusK1 : SimpleGraph (Option (Fin 3 × Bool)) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some p, some q => p.1 ≠ q.1
  symm := ⟨by rintro (_ | p) (_ | q) h <;> simp_all [ne_comm]⟩
  loopless := ⟨by rintro (_ | p) <;> simp⟩

/-- **Campaign 10 Theorem 4 (Key 7-Vertex Bermond–Meyer Obstruction):**
`K_{2,2,2} + K₁` has NO hidden-`x` binary (`q = 2`) representation (i.e., `θ_deg(K_{2,2,2} + K₁) ≥ 3`). -/
theorem k222_plus_k1_not_hasHiddenRep_two : ¬ HasHiddenRep k222PlusK1 2 := by
  rintro ⟨Z, f, hf⟩
  let z0 : Z := f 0 none
  let z1 : Z := f 1 none
  have hhit : ∀ p : Fin 3 × Bool,
      (f 0 (some p) = z0 ∨ f 1 (some p) = z0) ∨ (f 0 (some p) = z1 ∨ f 1 (some p) = z1) := by
    intro p
    rcases (hf none (some p) (by simp)).1 trivial with ⟨x₁, x₂, heq⟩
    fin_cases x₁ <;> fin_cases x₂
    · exact Or.inl (Or.inl heq.symm)
    · exact Or.inl (Or.inr heq.symm)
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr heq.symm)
  have hdisj : ∀ (i : Fin 3) (x₁ x₂ : Fin 2), f x₁ (some (i, false)) ≠ f x₂ (some (i, true)) := by
    intro i x₁ x₂ heq
    have hadj : k222PlusK1.Adj (some (i, false)) (some (i, true)) :=
      (hf _ _ (by simp)).2 ⟨x₁, x₂, heq⟩
    exact hadj rfl
  have hpair : ∀ i : Fin 3, ∃ (b : Bool) (xi yi : Z),
      (∀ t : Fin 2, f t (some (i, b)) = z0 ∨ f t (some (i, b)) = xi) ∧
      (∀ t : Fin 2, f t (some (i, !b)) = z1 ∨ f t (some (i, !b)) = yi) ∧
      (z0 ≠ z1 ∧ z0 ≠ yi ∧ xi ≠ z1 ∧ xi ≠ yi) := by
    intro i
    have hdisj_b : ∀ (b : Bool) (x₁ x₂ : Fin 2), f x₁ (some (i, b)) ≠ f x₂ (some (i, !b)) := by
      intro b x₁ x₂
      cases b
      · exact hdisj i x₁ x₂
      · exact (hdisj i x₂ x₁).symm
    have hno_both_z0 : ∀ t₁ t₂ : Fin 2, f t₁ (some (i, false)) = z0 → f t₂ (some (i, true)) ≠ z0 :=
      fun t₁ t₂ h1 h2 => hdisj i t₁ t₂ (h1.trans h2.symm)
    have hno_both_z1 : ∀ t₁ t₂ : Fin 2, f t₁ (some (i, false)) = z1 → f t₂ (some (i, true)) ≠ z1 :=
      fun t₁ t₂ h1 h2 => hdisj i t₁ t₂ (h1.trans h2.symm)
    rcases hhit (i, false) with (h0 | h0) | (h0 | h0)
    · rcases hhit (i, true) with (h1 | h1) | (h1 | h1)
      · exact absurd h1 (hno_both_z0 0 0 h0)
      · exact absurd h1 (hno_both_z0 0 1 h0)
      · refine ⟨false, f 1 (some (i, false)), f 1 (some (i, true)), ?_, ?_, ?_⟩
        · intro t; fin_cases t; exact Or.inl h0; exact Or.inr rfl
        · intro t; fin_cases t; exact Or.inl h1; exact Or.inr rfl
        · exact ⟨by rw [← h0, ← h1]; exact hdisj i 0 0,
                 by rw [← h0]; exact hdisj i 0 1,
                 by rw [← h1]; exact hdisj i 1 0, hdisj i 1 1⟩
      · refine ⟨false, f 1 (some (i, false)), f 0 (some (i, true)), ?_, ?_, ?_⟩
        · intro t; fin_cases t; exact Or.inl h0; exact Or.inr rfl
        · intro t; fin_cases t; exact Or.inr rfl; exact Or.inl h1
        · exact ⟨by rw [← h0, ← h1]; exact hdisj i 0 1,
                 by rw [← h0]; exact hdisj i 0 0,
                 by rw [← h1]; exact hdisj i 1 1, hdisj i 1 0⟩
    · rcases hhit (i, true) with (h1 | h1) | (h1 | h1)
      · exact absurd h1 (hno_both_z0 1 0 h0)
      · exact absurd h1 (hno_both_z0 1 1 h0)
      · refine ⟨false, f 0 (some (i, false)), f 1 (some (i, true)), ?_, ?_, ?_⟩
        · intro t; fin_cases t; exact Or.inr rfl; exact Or.inl h0
        · intro t; fin_cases t; exact Or.inl h1; exact Or.inr rfl
        · exact ⟨by rw [← h0, ← h1]; exact hdisj i 1 0,
                 by rw [← h0]; exact hdisj i 1 1,
                 by rw [← h1]; exact hdisj i 0 0, hdisj i 0 1⟩
      · refine ⟨false, f 0 (some (i, false)), f 0 (some (i, true)), ?_, ?_, ?_⟩
        · intro t; fin_cases t; exact Or.inr rfl; exact Or.inl h0
        · intro t; fin_cases t; exact Or.inr rfl; exact Or.inl h1
        · exact ⟨by rw [← h0, ← h1]; exact hdisj i 1 1,
                 by rw [← h0]; exact hdisj i 1 0,
                 by rw [← h1]; exact hdisj i 0 1, hdisj i 0 0⟩
    · rcases hhit (i, true) with (h1 | h1) | (h1 | h1)
      · refine ⟨true, f 1 (some (i, true)), f 1 (some (i, false)), ?_, ?_, ?_⟩
        · intro t; fin_cases t; exact Or.inl h1; exact Or.inr rfl
        · intro t; fin_cases t; exact Or.inl h0; exact Or.inr rfl
        · exact ⟨by rw [← h1, ← h0]; exact hdisj_b true 0 0,
                 by rw [← h1]; exact hdisj_b true 0 1,
                 by rw [← h0]; exact hdisj_b true 1 0, hdisj_b true 1 1⟩
      · refine ⟨true, f 0 (some (i, true)), f 1 (some (i, false)), ?_, ?_, ?_⟩
        · intro t; fin_cases t; exact Or.inr rfl; exact Or.inl h1
        · intro t; fin_cases t; exact Or.inl h0; exact Or.inr rfl
        · exact ⟨by rw [← h1, ← h0]; exact hdisj_b true 1 0,
                 by rw [← h1]; exact hdisj_b true 1 1,
                 by rw [← h0]; exact hdisj_b true 0 0, hdisj_b true 0 1⟩
      · exact absurd h1 (hno_both_z1 0 0 h0)
      · exact absurd h1 (hno_both_z1 0 1 h0)
    · rcases hhit (i, true) with (h1 | h1) | (h1 | h1)
      · refine ⟨true, f 1 (some (i, true)), f 0 (some (i, false)), ?_, ?_, ?_⟩
        · intro t; fin_cases t; exact Or.inl h1; exact Or.inr rfl
        · intro t; fin_cases t; exact Or.inr rfl; exact Or.inl h0
        · exact ⟨by rw [← h1, ← h0]; exact hdisj_b true 0 1,
                 by rw [← h1]; exact hdisj_b true 0 0,
                 by rw [← h0]; exact hdisj_b true 1 1, hdisj_b true 1 0⟩
      · refine ⟨true, f 0 (some (i, true)), f 0 (some (i, false)), ?_, ?_, ?_⟩
        · intro t; fin_cases t; exact Or.inr rfl; exact Or.inl h1
        · intro t; fin_cases t; exact Or.inr rfl; exact Or.inl h0
        · exact ⟨by rw [← h1, ← h0]; exact hdisj_b true 1 1,
                 by rw [← h1]; exact hdisj_b true 1 0,
                 by rw [← h0]; exact hdisj_b true 0 1, hdisj_b true 0 0⟩
      · exact absurd h1 (hno_both_z1 1 0 h0)
      · exact absurd h1 (hno_both_z1 1 1 h0)
  choose b x y hx_mem hy_mem hneq using hpair
  have hxy : ∀ i j : Fin 3, i ≠ j → x i = y j := by
    intro i j hij
    have hadj : k222PlusK1.Adj (some (i, b i)) (some (j, !(b j))) := hij
    rcases (hf _ _ (by simp [hij])).1 hadj with ⟨t₁, t₂, heq⟩
    rcases hx_mem i t₁ with h1 | h1 <;> rcases hy_mem j t₂ with h2 | h2
    · exact absurd (h1.symm.trans (heq.trans h2)) (hneq i).1
    · exact absurd (h1.symm.trans (heq.trans h2)) (hneq j).2.1
    · exact absurd (h1.symm.trans (heq.trans h2)) (hneq i).2.2.1
    · exact h1.symm.trans (heq.trans h2)
  have h01 : x 0 = y 1 := hxy 0 1 (by decide)
  have h21 : x 2 = y 1 := hxy 2 1 (by decide)
  have h20 : x 2 = y 0 := hxy 2 0 (by decide)
  exact (hneq 0).2.2.2 (h01.trans (h21.symm.trans h20))

/-- **Campaign 10 Theorem 4 (Layer Separation Cap on Cocktail-Party Graphs `G_m`, `m ≥ 4`):**
Every multigraph line-graph supergraph `H ⊇ G_m = K_{2m} - m K₂` (`m ≥ 4`, `θ_deg(H) ≤ 2`)
can separate at most `2` non-edges of `G_m`! -/
theorem cocktailParty_layer_separates_le_two {m : ℕ} (hm : 4 ≤ m)
    (H : SimpleGraph (Fin m × Bool)) [DecidableRel H.Adj]
    (hsuper : ∀ p q, (cocktailParty m).Adj p q → H.Adj p q)
    (hcov : HasCliqueCoverDegLe H 2) :
    (Finset.univ.filter (fun i : Fin m => ¬ H.Adj (i, false) (i, true))).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  let S := Finset.univ.filter (fun i : Fin m => ¬ H.Adj (i, false) (i, true))
  have h3 : 3 ≤ S.card := hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq h3
  let e3 : Fin 3 ≃ {x // x ∈ T} := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let idx : Fin 3 → Fin m := fun r => (e3 r).1
  have hidx_inj : Function.Injective idx := fun r s hrs => e3.injective (Subtype.ext hrs)
  have hidx_sep : ∀ r : Fin 3, ¬ H.Adj (idx r, false) (idx r, true) := fun r =>
    (Finset.mem_filter.mp (hTS (e3 r).2)).2
  have hTlt : T.card < (Finset.univ : Finset (Fin m)).card := by
    rw [hTcard, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨i3, _, hi3⟩ := Finset.exists_mem_notMem_of_card_lt_card hTlt
  have hi3_ne : ∀ r : Fin 3, i3 ≠ idx r := fun r h => hi3 (h ▸ (e3 r).2)
  let emb : Option (Fin 3 × Bool) → Fin m × Bool
    | none => (i3, false)
    | some (r, b) => (idx r, b)
  have hrepH : HasHiddenRep H 2 :=
    (hasHiddenRep_iff_hasCliqueCoverDegLe H (by omega)).2 hcov
  rcases hrepH with ⟨Z, f, hf⟩
  apply k222_plus_k1_not_hasHiddenRep_two
  refine ⟨Z, fun x v => f x (emb v), fun u v huv => ?_⟩
  have hemb_ne : emb u ≠ emb v := by
    cases u with
    | none =>
      cases v with
      | none => exact absurd rfl huv
      | some p => intro heq; exact hi3_ne p.1 (congrArg Prod.fst heq)
    | some p =>
      cases v with
      | none => intro heq; exact hi3_ne p.1 (congrArg Prod.fst heq).symm
      | some q =>
        intro heq; apply huv
        dsimp only [emb] at heq
        have h1 : p.1 = q.1 := hidx_inj (Prod.mk.inj heq).1
        have h2 : p.2 = q.2 := (Prod.mk.inj heq).2
        cases p; cases q; simp_all
  rw [← hf (emb u) (emb v) hemb_ne]
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some p =>
      simp only [k222PlusK1, emb, true_iff]
      exact hsuper _ _ (hi3_ne p.1)
  | some p =>
    cases v with
    | none =>
      simp only [k222PlusK1, emb, true_iff]
      exact hsuper _ _ (hi3_ne p.1).symm
    | some q =>
      simp only [k222PlusK1, emb]
      constructor
      · intro hpq; exact hsuper _ _ (fun h => hpq (hidx_inj h))
      · intro hadj hpq
        have hbn : p.2 ≠ q.2 := by
          intro hb; apply huv; cases p; cases q; simp_all
        cases hp2 : p.2 <;> cases hq2 : q.2
        · exact absurd (hp2.trans hq2.symm) hbn
        · rw [hpq, hp2, hq2] at hadj; exact hidx_sep q.1 hadj
        · rw [hpq, hp2, hq2] at hadj; exact hidx_sep q.1 hadj.symm
        · exact absurd (hp2.trans hq2.symm) hbn

/-- **Campaign 10 Theorem 4 — Exact Cocktail-Party Lower Bound `lgdim(K_{2m} - m K₂) ≥ ⌈m/2⌉` (`m ≥ 4`):**
Any cover of `G_m = K_{2m} - m K₂` (`m ≥ 4`) as an intersection of `k` multigraph line graphs
satisfies `m ≤ 2 * k` (equivalently `(m + 1) / 2 ≤ k`). -/
theorem cocktailParty_lgdim_lower {m k : ℕ} (hm : 4 ≤ m)
    (hlg : HasLgCover (cocktailParty m) k) :
    m ≤ 2 * k := by
  classical
  rcases hlg with ⟨H, hH, hinter⟩
  have hsuper : ∀ j : Fin k, ∀ p q, (cocktailParty m).Adj p q → (H j).Adj p q :=
    fun j p q h => (hinter p q).1 h j
  let S : Fin k → Finset (Fin m) := fun j =>
    Finset.univ.filter (fun i : Fin m => ¬ (H j).Adj (i, false) (i, true))
  have hcover : (Finset.univ : Finset (Fin m)) ⊆ Finset.univ.biUnion S := by
    intro i _
    have hnot : ¬ (cocktailParty m).Adj (i, false) (i, true) := fun h => h rfl
    rw [hinter] at hnot
    push Not at hnot
    rcases hnot with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  calc m = (Finset.univ : Finset (Fin m)).card := by simp
    _ ≤ (Finset.univ.biUnion S).card := Finset.card_le_card hcover
    _ ≤ ∑ j : Fin k, (S j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin k, 2 := Finset.sum_le_sum fun j _ =>
          cocktailParty_layer_separates_le_two hm (H j) (hsuper j) (hH j)
    _ = 2 * k := by simp [mul_comm]

/-- **Campaign 10 Theorem 4 — Exact Constructive Cocktail-Party Upper Bound `lgdim(G_m) ≤ ⌈m/2⌉`:**
For EVERY `m ≥ 1`, `G_m = K_{2m} - m K₂` is the exact intersection of `(m + 1) / 2` multigraph
line graphs! Combined with `cocktailParty_lgdim_lower`, this pins `lgdim(G_m) = ⌈m/2⌉` EXACTLY
for all `m ≥ 4`. -/
theorem cocktailParty_lgdim_upper (m : ℕ) (_hm : 1 ≤ m) :
    HasLgCover (cocktailParty m) ((m + 1) / 2) := by
  classical
  let k := (m + 1) / 2
  let lbl : Fin k → Fin 2 → (Fin m × Bool) → Fin 4 := fun j x p =>
    if p.1.val = 2 * j.val then
      if p.2 = false then (if x = 0 then 0 else 2) else (if x = 0 then 1 else 3)
    else if p.1.val = 2 * j.val + 1 then
      if p.2 = false then (if x = 0 then 0 else 3) else (if x = 0 then 1 else 2)
    else
      if x = 0 then 0 else 1
  let H : Fin k → SimpleGraph (Fin m × Bool) := fun j => confusabilityGraph (lbl j)
  refine ⟨H, fun j => confusabilityGraph_hasCliqueCoverDegLe (by omega) (lbl j), fun p q => ?_⟩
  constructor
  · intro hpq j
    refine ⟨fun h => hpq (congrArg Prod.fst h), ?_⟩
    by_cases hp0 : p.1.val = 2 * j.val
    · by_cases hq1 : q.1.val = 2 * j.val + 1
      · cases hp2 : p.2 <;> cases hq2 : q.2
        · exact ⟨0, 0, by simp [lbl, hp0, hq1, hp2, hq2, Nat.ne_of_gt (Nat.lt_succ_self _)]⟩
        · exact ⟨1, 1, by simp [lbl, hp0, hq1, hp2, hq2, Nat.ne_of_gt (Nat.lt_succ_self _)]⟩
        · exact ⟨1, 1, by simp [lbl, hp0, hq1, hp2, hq2, Nat.ne_of_gt (Nat.lt_succ_self _)]⟩
        · exact ⟨0, 0, by simp [lbl, hp0, hq1, hp2, hq2, Nat.ne_of_gt (Nat.lt_succ_self _)]⟩
      · have hq0 : q.1.val ≠ 2 * j.val := fun h => hpq (Fin.ext (hp0.trans h.symm))
        cases hp2 : p.2
        · exact ⟨0, 0, by simp [lbl, hp0, hq0, hq1, hp2]⟩
        · exact ⟨0, 1, by simp [lbl, hp0, hq0, hq1, hp2]⟩
    · by_cases hp1 : p.1.val = 2 * j.val + 1
      · by_cases hq0 : q.1.val = 2 * j.val
        · cases hp2 : p.2 <;> cases hq2 : q.2
          · exact ⟨0, 0, by simp [lbl, hp1, hq0, hp2, hq2]⟩
          · exact ⟨1, 1, by simp [lbl, hp1, hq0, hp2, hq2]⟩
          · exact ⟨1, 1, by simp [lbl, hp1, hq0, hp2, hq2]⟩
          · exact ⟨0, 0, by simp [lbl, hp1, hq0, hp2, hq2]⟩
        · have hq1 : q.1.val ≠ 2 * j.val + 1 := fun h => hpq (Fin.ext (hp1.trans h.symm))
          cases hp2 : p.2
          · exact ⟨0, 0, by simp [lbl, hp1, hq0, hq1, hp2]⟩
          · exact ⟨0, 1, by simp [lbl, hp1, hq0, hq1, hp2]⟩
      · by_cases hq0 : q.1.val = 2 * j.val
        · cases hq2 : q.2
          · exact ⟨0, 0, by simp [lbl, hp0, hp1, hq0, hq2]⟩
          · exact ⟨1, 0, by simp [lbl, hp0, hp1, hq0, hq2]⟩
        · by_cases hq1 : q.1.val = 2 * j.val + 1
          · cases hq2 : q.2
            · exact ⟨0, 0, by simp [lbl, hp0, hp1, hq1, hq2]⟩
            · exact ⟨1, 0, by simp [lbl, hp0, hp1, hq1, hq2]⟩
          · exact ⟨0, 0, by simp [lbl, hp0, hp1, hq0, hq1]⟩
  · intro hall heq
    have hjlt : p.1.val / 2 < k := by dsimp only [k]; omega
    let j : Fin k := ⟨p.1.val / 2, hjlt⟩
    rcases hall j with ⟨hne, x₁, x₂, hlab⟩
    have hbn : p.2 ≠ q.2 := fun hb => hne (Prod.ext heq hb)
    have hpar : p.1.val = 2 * j.val ∨ p.1.val = 2 * j.val + 1 := by
      dsimp only [j]; omega
    have hq1_eq : q.1.val = p.1.val := congrArg Fin.val heq.symm
    rcases hpar with h0 | h1
    · cases hp2 : p.2 <;> cases hq2 : q.2
      · exact hbn (hp2.trans hq2.symm)
      · fin_cases x₁ <;> fin_cases x₂ <;> simp [lbl, hq1_eq, h0, hp2, hq2] at hlab
      · fin_cases x₁ <;> fin_cases x₂ <;> simp [lbl, hq1_eq, h0, hp2, hq2] at hlab
      · exact hbn (hp2.trans hq2.symm)
    · cases hp2 : p.2 <;> cases hq2 : q.2
      · exact hbn (hp2.trans hq2.symm)
      · fin_cases x₁ <;> fin_cases x₂ <;> simp [lbl, hq1_eq, h1, hp2, hq2] at hlab
      · fin_cases x₁ <;> fin_cases x₂ <;> simp [lbl, hq1_eq, h1, hp2, hq2] at hlab
      · exact hbn (hp2.trans hq2.symm)

/-- **Campaign 10 Theorem 4 — Constructive Sperner Upper Bound `θ_deg(K_{2m} - m K₂) ≤ q`:**
Whenever `q ≥ 1` and `m ≤ Nat.choose (2 * q - 1) (q - 1)` (`= ½ C(2q, q)`), the cocktail-party
graph `G_m = K_{2m} - m K₂` admits a hidden-`x` `q`-representation (`θ_deg(G_m) ≤ q`), establishing
the super-exponential separation `lgdim(G_m) = ⌈m/2⌉ = Ω(4^q / √q)` vs. `θ_deg(G_m) ≤ q`! -/
theorem cocktailParty_sperner_upper {q m : ℕ} (hq : 1 ≤ q)
    (hm : m ≤ Nat.choose (2 * q - 1) (q - 1)) :
    HasHiddenRep (cocktailParty m) q := by
  classical
  let fam := (Finset.univ : Finset (Fin (2 * q - 1))).powersetCard (q - 1)
  have hcard : fam.card = Nat.choose (2 * q - 1) (q - 1) := by simp [fam]
  obtain ⟨sub, hsub_le, hsub_card⟩ := Finset.exists_subset_card_eq (hcard ▸ hm)
  let e : Fin m ≃ {S // S ∈ sub} := (Fintype.equivFinOfCardEq (by simp [hsub_card])).symm
  let embFin : Fin (2 * q - 1) ↪ Fin (2 * q) :=
    ⟨fun x => ⟨x.val + 1, by omega⟩, fun x y h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega)⟩
  let z0 : Fin (2 * q) := ⟨0, by omega⟩
  let A : Fin m → Finset (Fin (2 * q)) := fun i => insert z0 ((e i).1.map embFin)
  let B : Fin m → Finset (Fin (2 * q)) := fun i => Finset.univ \ A i
  have hz0_not_map : ∀ i : Fin m, z0 ∉ (e i).1.map embFin := by
    intro i h
    rcases Finset.mem_map.mp h with ⟨x, _, hx⟩
    have := congrArg Fin.val hx
    simp [z0, embFin] at this
  have hA_card : ∀ i : Fin m, (A i).card = q := by
    intro i
    have hScard : (e i).1.card = q - 1 := (Finset.mem_powersetCard.mp (hsub_le (e i).2)).2
    rw [Finset.card_insert_of_notMem (hz0_not_map i), Finset.card_map, hScard]
    omega
  have hB_card : ∀ i : Fin m, (B i).card = q := by
    intro i
    dsimp only [B]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hA_card i]
    omega
  have hA_inj : Function.Injective A := by
    intro i j hAeq
    apply e.injective
    apply Subtype.ext
    ext x
    have hxmem : embFin x ∈ A i ↔ embFin x ∈ A j := by rw [hAeq]
    have hne0 : embFin x ≠ z0 := by
      intro h; have := congrArg Fin.val h; simp [z0, embFin] at this
    simpa [A, hne0] using hxmem
  let Sset : Fin m × Bool → Finset (Fin (2 * q)) := fun p => if p.2 = false then A p.1 else B p.1
  have hS_card : ∀ p : Fin m × Bool, (Sset p).card = q := by
    rintro ⟨i, b⟩; cases b <;> simp [Sset, hA_card, hB_card]
  let eqvS : ∀ p : Fin m × Bool, {z : Fin (2 * q) // z ∈ Sset p} ≃ Fin q := fun p =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card p])
  let f : Fin q → (Fin m × Bool) → Fin (2 * q) := fun x p => ((eqvS p).symm x).1
  have hf_mem : ∀ p (z : Fin (2 * q)), (∃ x : Fin q, f x p = z) ↔ z ∈ Sset p := by
    intro p z
    constructor
    · rintro ⟨x, rfl⟩; exact ((eqvS p).symm x).2
    · intro hz; exact ⟨eqvS p ⟨z, hz⟩, by simp [f]⟩
  refine ⟨Fin (2 * q), f, fun p qv hpq => ?_⟩
  have hinter_iff : (∃ x₁ x₂ : Fin q, f x₁ p = f x₂ qv) ↔ (Sset p ∩ Sset qv).Nonempty := by
    constructor
    · rintro ⟨x₁, x₂, heq⟩
      exact ⟨f x₁ p, Finset.mem_inter.mpr
        ⟨(hf_mem p _).1 ⟨x₁, rfl⟩, (hf_mem qv _).1 ⟨x₂, heq.symm⟩⟩⟩
    · rintro ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hzp, hzq⟩
      rcases (hf_mem p z).2 hzp with ⟨x₁, hx₁⟩
      rcases (hf_mem qv z).2 hzq with ⟨x₂, hx₂⟩
      exact ⟨x₁, x₂, hx₁.trans hx₂.symm⟩
  rw [hinter_iff]
  rcases p with ⟨i, bp⟩; rcases qv with ⟨j, bq⟩
  simp only [cocktailParty, Sset]
  constructor
  · intro hij
    cases bp <;> cases bq
    · exact ⟨z0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
    · have hne : A i ≠ A j := fun h => hij (hA_inj h)
      have hnsub : ¬ A i ⊆ A j := fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub (by rw [hA_card i, hA_card j]))
      obtain ⟨z, hzi, hzj⟩ := Finset.not_subset.mp hnsub
      exact ⟨z, Finset.mem_inter.mpr ⟨hzi, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzj⟩⟩⟩
    · have hne : A j ≠ A i := fun h => hij (hA_inj h).symm
      have hnsub : ¬ A j ⊆ A i := fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub (by rw [hA_card i, hA_card j]))
      obtain ⟨z, hzj, hzi⟩ := Finset.not_subset.mp hnsub
      exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzi⟩, hzj⟩⟩
    · by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint (B i) (B j) := Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hsub_er : B i ∪ B j ⊆ Finset.univ.erase z0 := by
        intro z hz
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hzz
        subst hzz
        rcases Finset.mem_union.mp hz with h | h
        · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
        · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
      have hle := Finset.card_le_card hsub_er
      rw [Finset.card_union_of_disjoint hdisj, hB_card i, hB_card j,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
      omega
  · rintro ⟨z, hz⟩ hij
    subst hij
    rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
    cases bp <;> cases bq
    · exact hpq rfl
    · exact (Finset.mem_sdiff.mp h2).2 h1
    · exact (Finset.mem_sdiff.mp h1).2 h2
    · exact hpq rfl

end ZeroErrorCapacityTrichotomy

/-! ============================================================================
    SECTION 3: CAMPAIGN 7 · THEOREMS 1 & 2
    `GL₃` Mixed-Characteristic Milnor Fiber Product, `R_reg` vs `R_split`,
    Nilpotence Index `ν = 15`, Gorenstein Restoration & Exact 2-Periodic
    Matrix Factorization `(T³, Ψ)`
    ============================================================================ -/

section GL3BasicStratumSeam

/-- Exact 12-dimensional regular tame frame `𝔽₃`-algebra `R_reg` for `GL₃` at `(ℓ = 3, q ∈ {4, 7}, m = 3)`.
Basis order:
`c0 = 1`, `c1 = c₃`, `c2 = c₃²`, `c3 = c₃³`, `c4 = c₂`, `c5 = c₂ c₃`, `c6 = c₂ c₃² (= -c₃⁴)`,
`c7 = c₂²`, `c8 = c₁`, `c9 = c₁ c₃`, `c10 = c₁ c₂`, `c11 = c₁²`.
The torus-invisible basic-stratum kernel `K = R_reg · c₃³` is spanned by coordinates `(c3, c6)`. -/
@[ext]
structure RReg where
  c0 : ZMod 3
  c1 : ZMod 3
  c2 : ZMod 3
  c3 : ZMod 3
  c4 : ZMod 3
  c5 : ZMod 3
  c6 : ZMod 3
  c7 : ZMod 3
  c8 : ZMod 3
  c9 : ZMod 3
  c10 : ZMod 3
  c11 : ZMod 3
  deriving DecidableEq

namespace RReg

def zero : RReg := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def one : RReg := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def add (x y : RReg) : RReg :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3,
   x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7,
   x.c8 + y.c8, x.c9 + y.c9, x.c10 + y.c10, x.c11 + y.c11⟩

def neg (x : RReg) : RReg :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5,
   -x.c6, -x.c7, -x.c8, -x.c9, -x.c10, -x.c11⟩

def sub (x y : RReg) : RReg :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3,
   x.c4 - y.c4, x.c5 - y.c5, x.c6 - y.c6, x.c7 - y.c7,
   x.c8 - y.c8, x.c9 - y.c9, x.c10 - y.c10, x.c11 - y.c11⟩

def smulF3 (a : ZMod 3) (x : RReg) : RReg :=
  ⟨a * x.c0, a * x.c1, a * x.c2, a * x.c3, a * x.c4, a * x.c5,
   a * x.c6, a * x.c7, a * x.c8, a * x.c9, a * x.c10, a * x.c11⟩

/-- Exact Gröbner-reduced multiplication in `R_reg`. Notice that coordinates `c3` and `c6`
(spanning `K = R_reg · c₃³`) NEVER appear in any of the other 10 coordinates, so dropping
`(c3, c6)` is automatically a ring homomorphism onto `R_split`! -/
def mul (x y : RReg) : RReg where
  c0 := x.c0 * y.c0
  c1 := x.c0 * y.c1 + x.c1 * y.c0
  c2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  c3 := x.c0 * y.c3 + x.c1 * y.c2 - x.c1 * y.c11 + x.c2 * y.c1 + x.c3 * y.c0
        - x.c4 * y.c10 + x.c4 * y.c11 - x.c7 * y.c8 - x.c8 * y.c7 - x.c8 * y.c9
        + x.c8 * y.c10 - x.c8 * y.c11 - x.c9 * y.c8 - x.c10 * y.c4 + x.c10 * y.c8
        - x.c11 * y.c1 + x.c11 * y.c4 - x.c11 * y.c8
  c4 := x.c0 * y.c4 + x.c4 * y.c0
  c5 := x.c0 * y.c5 + x.c1 * y.c4 - x.c1 * y.c11 + x.c4 * y.c1 - x.c4 * y.c10
        + x.c5 * y.c0 - x.c7 * y.c8 - x.c8 * y.c7 - x.c8 * y.c9 - x.c9 * y.c8
        - x.c10 * y.c4 - x.c11 * y.c1
  c6 := x.c0 * y.c6 - x.c1 * y.c3 + x.c1 * y.c5 + x.c1 * y.c9 - x.c1 * y.c10
        + x.c1 * y.c11 - x.c2 * y.c2 + x.c2 * y.c4 + x.c2 * y.c8 - x.c3 * y.c1
        + x.c4 * y.c2 + x.c4 * y.c7 - x.c4 * y.c9 + x.c4 * y.c10 - x.c4 * y.c11
        + x.c5 * y.c1 - x.c5 * y.c8 + x.c6 * y.c0 + x.c7 * y.c4 + x.c7 * y.c8
        + x.c7 * y.c11 + x.c8 * y.c2 - x.c8 * y.c5 + x.c8 * y.c7 + x.c8 * y.c9
        - x.c8 * y.c10 + x.c8 * y.c11 + x.c9 * y.c1 - x.c9 * y.c4 + x.c9 * y.c8
        + x.c9 * y.c11 - x.c10 * y.c1 + x.c10 * y.c4 - x.c10 * y.c8 + x.c10 * y.c10
        + x.c11 * y.c1 - x.c11 * y.c4 + x.c11 * y.c7 + x.c11 * y.c8 + x.c11 * y.c9
  c7 := x.c0 * y.c7 + x.c4 * y.c4 - x.c4 * y.c11 + x.c7 * y.c0
        - x.c8 * y.c10 - x.c10 * y.c8 - x.c11 * y.c4
  c8 := x.c0 * y.c8 + x.c8 * y.c0
  c9 := x.c0 * y.c9 + x.c1 * y.c8 + x.c4 * y.c11 + x.c8 * y.c1
        + x.c8 * y.c10 + x.c9 * y.c0 + x.c10 * y.c8 + x.c11 * y.c4
  c10 := x.c0 * y.c10 + x.c4 * y.c8 + x.c8 * y.c4 + x.c10 * y.c0
  c11 := x.c0 * y.c11 + x.c8 * y.c8 + x.c11 * y.c0

instance : Zero RReg := ⟨zero⟩
instance : One RReg := ⟨one⟩
instance : Add RReg := ⟨add⟩
instance : Neg RReg := ⟨neg⟩
instance : Sub RReg := ⟨sub⟩
instance : Mul RReg := ⟨mul⟩
instance : SMul (ZMod 3) RReg := ⟨smulF3⟩

/-- Standard `𝔽₃`-basis of `R_reg`. -/
def basis : Fin 12 → RReg
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
  | 8 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
  | 9 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
  | 10 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
  | 11 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩

def coord (x : RReg) : Fin 12 → ZMod 3
  | 0 => x.c0
  | 1 => x.c1
  | 2 => x.c2
  | 3 => x.c3
  | 4 => x.c4
  | 5 => x.c5
  | 6 => x.c6
  | 7 => x.c7
  | 8 => x.c8
  | 9 => x.c9
  | 10 => x.c10
  | 11 => x.c11

instance : AddCommGroup RReg where
  add_assoc := fun a b c => by ext <;> exact add_assoc _ _ _
  zero_add := fun a => by ext <;> exact zero_add _
  add_zero := fun a => by ext <;> exact add_zero _
  add_comm := fun a b => by ext <;> exact add_comm _ _
  neg_add_cancel := fun a => by ext <;> exact neg_add_cancel _
  sub_eq_add_neg := fun a b => by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module (ZMod 3) RReg where
  one_smul := fun x => by ext <;> exact one_mul _
  mul_smul := fun a b x => by ext <;> exact mul_assoc _ _ _
  smul_zero := fun a => by ext <;> exact mul_zero _
  smul_add := fun a x y => by ext <;> exact mul_add _ _ _
  add_smul := fun a b x => by ext <;> exact add_mul _ _ _
  zero_smul := fun x => by ext <;> exact zero_mul _

theorem smul_mul_assoc_f3 (a : ZMod 3) (x y : RReg) : (a • x) * y = a • (x * y) := by
  show mul (smulF3 a x) y = smulF3 a (mul x y)
  ext <;> simp [mul, smulF3] <;> ring

theorem mul_smul_comm_f3 (a : ZMod 3) (x y : RReg) : x * (a • y) = a • (x * y) := by
  show mul x (smulF3 a y) = smulF3 a (mul x y)
  ext <;> simp [mul, smulF3] <;> ring

theorem left_distrib_rreg (x y z : RReg) : x * (y + z) = x * y + x * z := by
  show mul x (add y z) = add (mul x y) (mul x z)
  ext <;> simp [mul, add] <;> ring

theorem right_distrib_rreg (x y z : RReg) : (x + y) * z = x * z + y * z := by
  show mul (add x y) z = add (mul x z) (mul y z)
  ext <;> simp [mul, add] <;> ring

theorem zero_mul_rreg (x : RReg) : 0 * x = 0 := by
  show mul zero x = zero
  ext <;> simp [mul, zero]

theorem mul_zero_rreg (x : RReg) : x * 0 = 0 := by
  show mul x zero = zero
  ext <;> simp [mul, zero]

theorem sum_fin12 {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

theorem eq_sum_basis (x : RReg) : x = ∑ i : Fin 12, coord x i • basis i := by
  rw [sum_fin12]
  ext <;> simp [coord, basis, (show ∀ a y, a • y = smulF3 a y from fun _ _ => rfl),
    (show ∀ a b : RReg, a + b = add a b from fun _ _ => rfl), smulF3, add]

theorem mul_sum_rreg {ι : Type*} (s : Finset ι) (x : RReg) (f : ι → RReg) :
    x * ∑ i ∈ s, f i = ∑ i ∈ s, x * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul_zero_rreg]
  | insert a s ha ih => rw [Finset.sum_insert ha, left_distrib_rreg, ih, Finset.sum_insert ha]

theorem sum_mul_rreg {ι : Type*} (s : Finset ι) (f : ι → RReg) (y : RReg) :
    (∑ i ∈ s, f i) * y = ∑ i ∈ s, f i * y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_mul_rreg]
  | insert a s ha ih => rw [Finset.sum_insert ha, right_distrib_rreg, ih, Finset.sum_insert ha]

/-- The three ring generators `c₁, c₂, c₃ ∈ R_reg`. -/
def c1g : RReg := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
def c2g : RReg := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
def c3g : RReg := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Sparse multiplication by `c₁` in `R_reg`. -/
def mulC1 (y : RReg) : RReg :=
  ⟨0, 0, 0, -y.c7 - y.c9 + y.c10 - y.c11, 0, -y.c7 - y.c9,
   y.c2 - y.c5 + y.c7 + y.c9 - y.c10 + y.c11, -y.c10, y.c0, y.c1 + y.c10, y.c4, y.c8⟩

/-- Sparse multiplication by `c₂` in `R_reg`. -/
def mulC2 (y : RReg) : RReg :=
  ⟨0, 0, 0, -y.c10 + y.c11, y.c0, y.c1 - y.c10,
   y.c2 + y.c7 - y.c9 + y.c10 - y.c11, y.c4 - y.c11, 0, y.c11, y.c8, 0⟩

/-- Sparse multiplication by `c₃` in `R_reg`. -/
def mulC3 (y : RReg) : RReg :=
  ⟨0, y.c0, y.c1, y.c2 - y.c11, 0, y.c4 - y.c11,
   -y.c3 + y.c5 + y.c9 - y.c10 + y.c11, 0, 0, y.c8, 0, 0⟩

theorem c1g_mul_eq (y : RReg) : c1g * y = mulC1 y := by
  show mul c1g y = mulC1 y; ext <;> dsimp [c1g, mul, mulC1] <;> ring

theorem c2g_mul_eq (y : RReg) : c2g * y = mulC2 y := by
  show mul c2g y = mulC2 y; ext <;> dsimp [c2g, mul, mulC2] <;> ring

theorem c3g_mul_eq (y : RReg) : c3g * y = mulC3 y := by
  show mul c3g y = mulC3 y; ext <;> dsimp [c3g, mul, mulC3] <;> ring

theorem mulC1_assoc (x y : RReg) : mul (mulC1 x) y = mulC1 (mul x y) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  ext
  all_goals dsimp [mul, mulC1]
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · linear_combination (-x.c10 * y.c4) * h3
  · ring
  · ring
  · ring
  · ring
  · ring

theorem mulC2_assoc (x y : RReg) : mul (mulC2 x) y = mulC2 (mul x y) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  ext
  all_goals dsimp [mul, mulC2]
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · linear_combination (x.c10 * y.c8 + x.c4 * y.c11 + x.c8 * y.c10) * h3
  · ring
  · ring
  · ring
  · ring
  · ring

theorem mulC3_assoc (x y : RReg) : mul (mulC3 x) y = mulC3 (mul x y) := by
  ext <;> dsimp [mul, mulC3] <;> ring

/-- Fast generator-induction proof of full associativity `(x * y) * z = x * (y * z)` in `R_reg`. -/
theorem mul_assoc_rreg (x y z : RReg) : (x * y) * z = x * (y * z) := by
  let P (a : RReg) : Prop := ∀ u v : RReg, (a * u) * v = a * (u * v)
  have hP_one : P one := fun u v => by
    have hone : ∀ w : RReg, one * w = w := fun w => by show mul one w = w; ext <;> simp [mul, one]
    rw [hone, hone]
  have hP_add : ∀ {a b}, P a → P b → P (a + b) := fun {a b} ha hb u v => by
    rw [right_distrib_rreg, right_distrib_rreg, right_distrib_rreg, ha u v, hb u v]
  have hP_smul : ∀ (s : ZMod 3) {a}, P a → P (s • a) := fun s {a} ha u v => by
    rw [smul_mul_assoc_f3, smul_mul_assoc_f3, smul_mul_assoc_f3, ha u v]
  have hP_mul : ∀ {a b}, P a → P b → P (a * b) := fun {a b} ha hb u v => by
    rw [ha b u, ha (b * u) v, hb u v, ← ha b (u * v)]
  have hP_c1 : P c1g := fun u v => by
    rw [c1g_mul_eq, c1g_mul_eq]; exact mulC1_assoc u v
  have hP_c2 : P c2g := fun u v => by
    rw [c2g_mul_eq, c2g_mul_eq]; exact mulC2_assoc u v
  have hP_c3 : P c3g := fun u v => by
    rw [c3g_mul_eq, c3g_mul_eq]; exact mulC3_assoc u v
  have hP_basis : ∀ i : Fin 12, P (basis i) := by
    intro i
    fin_cases i
    · exact hP_one
    · exact hP_c3
    · change P (basis 2); rw [show basis 2 = c3g * c3g by decide]; exact hP_mul hP_c3 hP_c3
    · change P (basis 3); rw [show basis 3 = c3g * (c3g * c3g) by decide]
      exact hP_mul hP_c3 (hP_mul hP_c3 hP_c3)
    · exact hP_c2
    · change P (basis 5); rw [show basis 5 = c2g * c3g by decide]; exact hP_mul hP_c2 hP_c3
    · change P (basis 6); rw [show basis 6 = c2g * (c3g * c3g) by decide]
      exact hP_mul hP_c2 (hP_mul hP_c3 hP_c3)
    · change P (basis 7); rw [show basis 7 = c2g * c2g by decide]; exact hP_mul hP_c2 hP_c2
    · exact hP_c1
    · change P (basis 9); rw [show basis 9 = c1g * c3g by decide]; exact hP_mul hP_c1 hP_c3
    · change P (basis 10); rw [show basis 10 = c1g * c2g by decide]; exact hP_mul hP_c1 hP_c2
    · change P (basis 11); rw [show basis 11 = c1g * c1g by decide]; exact hP_mul hP_c1 hP_c1
  have hP_all : P x := by
    rw [eq_sum_basis x, sum_fin12]
    exact hP_add (hP_add (hP_add (hP_add (hP_add (hP_add (hP_add (hP_add (hP_add (hP_add
      (hP_add (hP_smul _ (hP_basis 0)) (hP_smul _ (hP_basis 1)))
      (hP_smul _ (hP_basis 2))) (hP_smul _ (hP_basis 3)))
      (hP_smul _ (hP_basis 4))) (hP_smul _ (hP_basis 5)))
      (hP_smul _ (hP_basis 6))) (hP_smul _ (hP_basis 7)))
      (hP_smul _ (hP_basis 8))) (hP_smul _ (hP_basis 9)))
      (hP_smul _ (hP_basis 10))) (hP_smul _ (hP_basis 11))
  exact hP_all y z

instance : CommRing RReg where
  left_distrib := left_distrib_rreg
  right_distrib := right_distrib_rreg
  zero_mul := zero_mul_rreg
  mul_zero := mul_zero_rreg
  one_mul := fun x => by show mul one x = x; ext <;> simp [mul, one]
  mul_one := fun x => by show mul x one = x; ext <;> simp [mul, one]
  mul_comm := fun x y => by show mul x y = mul y x; ext <;> simp [mul] <;> ring
  mul_assoc := mul_assoc_rreg
  natCast := fun n => (n : ZMod 3) • one
  natCast_zero := by change ((0 : ℕ) : ZMod 3) • one = 0; simp
  natCast_succ := fun n => by
    change ((n + 1 : ℕ) : ZMod 3) • one = (n : ZMod 3) • one + one
    rw [Nat.cast_succ, add_smul, one_smul]
  intCast := fun n => (n : ZMod 3) • one
  intCast_ofNat := fun n => by
    change ((Int.ofNat n : ℤ) : ZMod 3) • one = (n : ZMod 3) • one
    simp
  intCast_negSucc := fun n => by
    change ((Int.negSucc n : ℤ) : ZMod 3) • one = -(((n + 1 : ℕ) : ZMod 3) • one)
    rw [Int.cast_negSucc, neg_smul]

/-- The `3 × 3` companion inertia matrix `T = S - I` over `R_reg` (charpoly `Z³ + c₁ Z² + c₂ Z + c₃`). -/
def TMat : Matrix (Fin 3) (Fin 3) RReg :=
  !![0, 0, -c3g;
     1, 0, -c2g;
     0, 1, -c1g]

/-- The explicit rank-18 matrix-factorization partner `Ψ(T)` of Campaign 7 Theorem 2(3):
`Ψ(T) = -c₁ T + (c₂ + c₂ c₃ - c₃³ + c₃²) I₃ + c₃² (T² - T)`. -/
def PsiMat : Matrix (Fin 3) (Fin 3) RReg :=
  (-c1g) • TMat +
  (c2g + c2g * c3g - c3g ^ 3 + c3g ^ 2) • (1 : Matrix (Fin 3) (Fin 3) RReg) +
  (c3g ^ 2) • (TMat ^ 2 - TMat)

/-- Concrete evaluated matrices for instant kernel checking. -/
def T2Val : Matrix (Fin 3) (Fin 3) RReg :=
  !![⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩;
     ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩;
     ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1⟩]

def T3Val : Matrix (Fin 3) (Fin 3) RReg :=
  !![⟨0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 2, 2, 0, 0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 2, 0, 0, 1, 2, 0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 2, 0, 1, 0, 0, 2, 0, 0, 0, 2, 0⟩]

def T6Val : Matrix (Fin 3) (Fin 3) RReg :=
  !![⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0⟩, ⟨0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩]

def PsiVal : Matrix (Fin 3) (Fin 3) RReg :=
  !![⟨0, 0, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0⟩;
     ⟨0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0⟩, ⟨0, 0, 1, 2, 1, 1, 2, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 0⟩;
     ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0⟩, ⟨0, 0, 1, 2, 1, 1, 0, 0, 0, 0, 0, 1⟩]

def S2Val : Matrix (Fin 3) (Fin 3) RReg :=
  !![⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩;
     ⟨2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩;
     ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0⟩, ⟨1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 1⟩]

def S4Val : Matrix (Fin 3) (Fin 3) RReg :=
  !![⟨1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 2, 2, 0, 0, 1, 0, 0⟩, ⟨0, 2, 1, 1, 0, 2, 2, 0, 0, 0, 0, 0⟩;
     ⟨1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 2, 0, 2, 0, 0, 1, 2, 0, 0, 1, 0⟩, ⟨0, 0, 0, 2, 2, 2, 1, 2, 0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 1⟩, ⟨1, 2, 0, 1, 2, 0, 2, 0, 0, 0, 2, 1⟩, ⟨1, 2, 0, 1, 0, 0, 2, 1, 2, 2, 2, 0⟩]

def S7Val : Matrix (Fin 3) (Fin 3) RReg :=
  !![⟨1, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 0⟩, ⟨0, 0, 0, 2, 0, 1, 0, 0, 0, 2, 0, 0⟩, ⟨0, 2, 2, 1, 0, 1, 2, 0, 0, 0, 0, 0⟩;
     ⟨1, 1, 1, 0, 1, 2, 1, 0, 0, 0, 2, 0⟩, ⟨1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 2, 0⟩, ⟨0, 0, 0, 1, 2, 1, 0, 1, 0, 0, 0, 0⟩;
     ⟨0, 0, 0, 0, 1, 2, 0, 1, 1, 2, 0, 2⟩, ⟨1, 1, 1, 2, 1, 2, 1, 0, 0, 0, 1, 2⟩, ⟨1, 1, 1, 2, 0, 0, 1, 2, 2, 1, 1, 0⟩]

theorem c3g_sq_eq : c3g ^ 2 = ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  rw [sq]; decide

theorem c3g_cube_eq : c3g ^ 3 = ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  rw [pow_succ, c3g_sq_eq]; decide

theorem c3g_pow_four_eq : c3g ^ 4 = ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0⟩ := by
  rw [pow_succ, c3g_cube_eq]; decide

theorem c1g_sq_eq : c1g ^ 2 = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩ := by
  rw [sq]; decide

theorem c1g_cube_eq : c1g ^ 3 = ⟨0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0⟩ := by
  rw [pow_succ, c1g_sq_eq]; decide

theorem TMat_sq_eq : TMat ^ 2 = T2Val := by
  rw [sq]
  funext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_three]; decide)

theorem TMat_cube_eq : TMat ^ 3 = T3Val := by
  rw [pow_succ, TMat_sq_eq]
  funext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_three]; decide)

theorem TMat_pow_six_eq : TMat ^ 6 = T6Val := by
  have h : (6 : ℕ) = 3 + 3 := rfl
  rw [h, pow_add, TMat_cube_eq]
  funext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_three]; decide)

theorem PsiMat_eq : PsiMat = PsiVal := by
  unfold PsiMat; rw [TMat_sq_eq, c3g_cube_eq, c3g_sq_eq]
  funext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]; decide)

/-- Exact verification that `R_reg` satisfies the defining tame-frame characteristic-polynomial
equation `charpoly((I + T)^q - I) = charpoly(T)` for BOTH `q = 4` and `q = 7`! -/
theorem gl3_defining_charpoly_q4_and_q7 :
    let check (q : ℕ) : Prop :=
      let F := (1 + TMat) ^ q - 1
      (-F.trace = c1g) ∧
      (F 0 0 * F 1 1 - F 0 1 * F 1 0 + F 0 0 * F 2 2 - F 0 2 * F 2 0 +
       F 1 1 * F 2 2 - F 1 2 * F 2 1 = c2g) ∧
      (-(F 0 0 * (F 1 1 * F 2 2 - F 1 2 * F 2 1) -
         F 0 1 * (F 1 0 * F 2 2 - F 1 2 * F 2 0) +
         F 0 2 * (F 1 0 * F 2 1 - F 1 1 * F 2 0)) = c3g)
    check 4 ∧ check 7 := by
  have hS2 : (1 + TMat) ^ 2 = S2Val := by
    rw [sq]
    funext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_three]; decide)
  have hS4 : (1 + TMat) ^ 4 = S4Val := by
    have : (4 : ℕ) = 2 + 2 := rfl
    rw [this, pow_add, hS2]
    funext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_three]; decide)
  have hS7 : (1 + TMat) ^ 7 = S7Val := by
    have : (7 : ℕ) = 4 + 2 + 1 := rfl
    rw [this, pow_add, pow_add, pow_one, hS4, hS2]
    funext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_three]; decide)
  dsimp only
  rw [hS4, hS7]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_three]
    decide
  · simp only [Matrix.sub_apply, Matrix.one_apply]; decide
  · have hm0 : (S4Val - 1) 1 1 * (S4Val - 1) 2 2 - (S4Val - 1) 1 2 * (S4Val - 1) 2 1 =
        ⟨0, 0, 1, 1, 1, 0, 2, 0, 0, 1, 0, 0⟩ := by
      simp only [Matrix.sub_apply, Matrix.one_apply]; decide
    have hm1 : (S4Val - 1) 1 0 * (S4Val - 1) 2 2 - (S4Val - 1) 1 2 * (S4Val - 1) 2 0 =
        ⟨0, 2, 1, 1, 0, 1, 2, 0, 2, 0, 2, 0⟩ := by
      simp only [Matrix.sub_apply, Matrix.one_apply]; decide
    have hm2 : (S4Val - 1) 1 0 * (S4Val - 1) 2 1 - (S4Val - 1) 1 1 * (S4Val - 1) 2 0 =
        ⟨1, 1, 1, 1, 1, 1, 2, 1, 0, 2, 0, 1⟩ := by
      simp only [Matrix.sub_apply, Matrix.one_apply]; decide
    rw [hm0, hm1, hm2]
    simp only [Matrix.sub_apply, Matrix.one_apply]; decide
  · simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_three]
    decide
  · simp only [Matrix.sub_apply, Matrix.one_apply]; decide
  · have hm0 : (S7Val - 1) 1 1 * (S7Val - 1) 2 2 - (S7Val - 1) 1 2 * (S7Val - 1) 2 1 =
        ⟨0, 0, 1, 1, 1, 0, 2, 0, 0, 2, 0, 0⟩ := by
      simp only [Matrix.sub_apply, Matrix.one_apply]; decide
    have hm1 : (S7Val - 1) 1 0 * (S7Val - 1) 2 2 - (S7Val - 1) 1 2 * (S7Val - 1) 2 0 =
        ⟨0, 1, 2, 1, 0, 1, 0, 0, 2, 0, 1, 0⟩ := by
      simp only [Matrix.sub_apply, Matrix.one_apply]; decide
    have hm2 : (S7Val - 1) 1 0 * (S7Val - 1) 2 1 - (S7Val - 1) 1 1 * (S7Val - 1) 2 0 =
        ⟨1, 2, 0, 1, 2, 2, 1, 1, 0, 2, 0, 2⟩ := by
      simp only [Matrix.sub_apply, Matrix.one_apply]; decide
    rw [hm0, hm1, hm2]
    simp only [Matrix.sub_apply, Matrix.one_apply]; decide

/-- **Campaign 7 Theorem 1(3) — Exact Scalar Transfer `T⁹ = -c₃³ I₃`:**
The `3m`-th power `T⁹` acts as the pure scalar matrix `-c₃³ I₃` landing inside `K = R_reg · c₃³`. -/
theorem gl3_T_pow_nine :
    TMat ^ 9 = (-c3g ^ 3) • (1 : Matrix (Fin 3) (Fin 3) RReg) := by
  have h9 : (9 : ℕ) = 6 + 3 := rfl
  rw [h9, pow_add, TMat_pow_six_eq, TMat_cube_eq, c3g_cube_eq]
  funext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_three]; decide)

theorem gl3_T_pow_twelve :
    TMat ^ 12 = (c3g ^ 4) • (1 : Matrix (Fin 3) (Fin 3) RReg) := by
  have h12 : (12 : ℕ) = 9 + 3 := rfl
  rw [h12, pow_add, gl3_T_pow_nine, TMat_cube_eq, c3g_cube_eq, c3g_pow_four_eq]
  funext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_three]; decide)

/-- **Campaign 7 Theorem 1(3) — Exact Nilpotence Index `ν(X₃) = 15 = 5m`:**
`T¹⁴ = c₃⁴ E₃,₁ ≠ 0` and `T¹⁵ = 0` over `R_reg`! -/
theorem gl3_T_pow_fourteen_ne_zero : TMat ^ 14 ≠ 0 := by
  have h14 : (14 : ℕ) = 12 + 2 := rfl
  rw [h14, pow_add, gl3_T_pow_twelve, TMat_sq_eq, c3g_pow_four_eq]
  intro h
  have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) RReg => M 2 0) h
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
    Fin.sum_univ_three] at h20
  revert h20; decide

theorem gl3_T_pow_fifteen_eq_zero : TMat ^ 15 = 0 := by
  have h15 : (15 : ℕ) = 12 + 3 := rfl
  rw [h15, pow_add, gl3_T_pow_twelve, TMat_cube_eq, c3g_pow_four_eq]
  funext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
      Fin.sum_univ_three]; decide)

/-- **Campaign 7 Theorem 1(2) — Exact Basic-Seam Trace Activation:**
`tr(T³) = -c₁³ = c₃³(1 + c₃) ≠ 0` in `R_reg`, generating the entire torus-invisible kernel `K`! -/
theorem gl3_trace_T_cube :
    (TMat ^ 3).trace = -c1g ^ 3 ∧
    (TMat ^ 3).trace = c3g ^ 3 * (1 + c3g) ∧
    (TMat ^ 3).trace ≠ 0 := by
  rw [TMat_cube_eq, c1g_cube_eq, c3g_cube_eq]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  decide

/-- **Campaign 7 Theorem 2(3a) — Exact 2-Periodic Matrix Factorization Identities:**
`T³ · Ψ = 0` and `Ψ · T³ = 0` identically in `Matrix (Fin 3) (Fin 3) R_reg`! -/
theorem gl3_matrix_factorization_zero :
    TMat ^ 3 * PsiMat = 0 ∧ PsiMat * TMat ^ 3 = 0 := by
  rw [TMat_cube_eq, PsiMat_eq]
  constructor <;> (funext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three]; decide))

/-- **Campaign 7 Theorem 2(3b) — Gorenstein Restoration on `R_reg` (`dim Soc(R_reg) = 1`):**
An element `x ∈ R_reg` is killed by the maximal ideal `(c₁, c₂, c₃)` if and only if
`x` is an `𝔽₃`-scalar multiple of the unique socle generator `c₃⁴ ∈ K`! -/
theorem gl3_gorenstein_socle_reg (x : RReg) :
    (c1g * x = 0 ∧ c2g * x = 0 ∧ c3g * x = 0) ↔ ∃ a : ZMod 3, x = a • c3g ^ 4 := by
  have hc34 : c3g ^ 4 = ⟨0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0⟩ := by
    rw [c3g_pow_four_eq]; decide
  rw [hc34]
  have hz : (0 : RReg) = zero := rfl
  have hs : ∀ a y, a • y = smulF3 a y := fun _ _ => rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [c1g_mul_eq] at h1
    rw [c2g_mul_eq] at h2
    rw [c3g_mul_eq] at h3
    have hx0 : x.c0 = 0 := by
      simpa [hz, mulC1, zero] using congrArg RReg.c8 h1
    have hx8 : x.c8 = 0 := by
      simpa [hz, mulC1, zero] using congrArg RReg.c11 h1
    have hx4 : x.c4 = 0 := by
      simpa [hz, mulC1, zero] using congrArg RReg.c10 h1
    have hx1 : x.c1 = 0 := by
      simpa [hz, mulC3, zero] using congrArg RReg.c2 h3
    have hx11 : x.c11 = 0 :=
      neg_eq_zero.mp (by simpa [hz, mulC2, zero, hx4] using congrArg RReg.c7 h2)
    have hx10 : x.c10 = 0 := by
      simpa [hz, mulC1, zero, hx1] using congrArg RReg.c9 h1
    have hx2 : x.c2 = 0 := by
      simpa [hz, mulC3, zero, hx11] using congrArg RReg.c3 h3
    have h79_sub : x.c7 - x.c9 = 0 := by
      simpa [hz, mulC2, zero, hx2, hx10, hx11] using congrArg RReg.c6 h2
    have h79_add : -x.c7 - x.c9 = 0 := by
      simpa [hz, mulC1, zero] using congrArg RReg.c5 h1
    have hx7 : x.c7 = 0 := by
      have hsum : (x.c7 - x.c9) - (-x.c7 - x.c9) = 0 := by rw [h79_sub, h79_add, sub_zero]
      have h2 : (2 : ZMod 3) * x.c7 = 0 := by
        calc (2 : ZMod 3) * x.c7 = (x.c7 - x.c9) - (-x.c7 - x.c9) := by ring
          _ = 0 := hsum
      have h2inv : (2 : ZMod 3) * 2 = 1 := by decide
      calc x.c7 = 1 * x.c7 := (one_mul _).symm
        _ = ((2 : ZMod 3) * 2) * x.c7 := by rw [h2inv]
        _ = 2 * (2 * x.c7) := mul_assoc _ _ _
        _ = 2 * 0 := by rw [h2]
        _ = 0 := mul_zero _
    have hx9 : x.c9 = 0 := by
      have : x.c7 = x.c9 := sub_eq_zero.mp h79_sub
      rw [← this, hx7]
    have hx5 : x.c5 = 0 :=
      neg_eq_zero.mp (by simpa [hz, mulC1, zero, hx2, hx7, hx9, hx10, hx11] using congrArg RReg.c6 h1)
    have hx3 : x.c3 = 0 :=
      neg_eq_zero.mp (by simpa [hz, mulC3, zero, hx5, hx9, hx10, hx11] using congrArg RReg.c6 h3)
    refine ⟨-x.c6, ?_⟩
    ext <;> simp [hx0, hx1, hx2, hx3, hx4, hx5, hx7, hx8, hx9, hx10, hx11, hs, smulF3]
  · rintro ⟨a, rfl⟩
    rw [c1g_mul_eq, c2g_mul_eq, c3g_mul_eq]
    refine ⟨?_, ?_, ?_⟩ <;>
    · ext <;> simp [hz, hs, mulC1, mulC2, mulC3, smulF3, zero]

/-- Explicit sparse contracting homotopy `S₁ : V_{R_reg} → V_{R_reg}` (`nnz = 72`). -/
def homotopyS1 (v : Fin 3 → RReg) : Fin 3 → RReg
  | 0 => {
      c0 := -(v 2).c8
      c1 := -(v 1).c5 + (v 2).c7
      c2 := -(v 0).c3 + (v 1).c2 + (v 1).c5 + (v 2).c3 - (v 2).c5 - (v 2).c7 - (v 2).c9
      c3 := (v 0).c6 - (v 1).c2 - (v 1).c3 - (v 1).c6 - (v 2).c3 + (v 2).c5 + (v 2).c6
      c4 := (v 1).c2 + (v 1).c5 + (v 1).c9 - (v 2).c1 + (v 2).c3 - (v 2).c5 - (v 2).c7 - (v 2).c9 - (v 2).c10
      c5 := -(v 0).c3 - (v 1).c3 + (v 1).c5 + (v 2).c3 + (v 2).c6 - (v 2).c7 - (v 2).c9
      c6 := 0
      c7 := -(v 0).c3 + (v 1).c2 + (v 1).c5 + (v 1).c6 + (v 2).c2 - (v 2).c5 - (v 2).c7 - (v 2).c9
      c8 := -(v 2).c4 - (v 2).c11
      c9 := (v 0).c3 - (v 1).c5 - (v 1).c6 - (v 2).c2 - (v 2).c5 + (v 2).c7 + (v 2).c9
      c10 := -(v 1).c5 + (v 2).c9
      c11 := -(v 1).c9
    }
  | 1 => {
      c0 := -(v 2).c4
      c1 := -(v 1).c2
      c2 := -(v 1).c2 - (v 1).c3 - (v 2).c3 + (v 2).c5
      c3 := 0
      c4 := (v 1).c5 + (v 2).c7 - (v 2).c9
      c5 := 0
      c6 := 0
      c7 := 0
      c8 := -(v 1).c2 - (v 1).c5 - (v 1).c9 - (v 2).c1 - (v 2).c3 + (v 2).c5 + (v 2).c7 + (v 2).c9
      c9 := 0
      c10 := 0
      c11 := 0
    }
  | 2 => {
      c0 := -(v 2).c1
      c1 := -(v 2).c2
      c2 := 0
      c3 := 0
      c4 := 0
      c5 := 0
      c6 := 0
      c7 := 0
      c8 := 0
      c9 := 0
      c10 := 0
      c11 := 0
    }

/-- Explicit sparse contracting homotopy `S₂ : V_{R_reg} → V_{R_reg}` (`nnz = 73`). -/
def homotopyS2 (v : Fin 3 → RReg) : Fin 3 → RReg
  | 0 => {
      c0 := (v 2).c2 - (v 2).c4 - (v 2).c8
      c1 := -(v 1).c7 - (v 1).c9 - (v 2).c10
      c2 := -(v 1).c7 - (v 1).c9 - (v 1).c10 - (v 1).c11 - (v 2).c3 - (v 2).c6 + (v 2).c7 + (v 2).c8 + (v 2).c9
      c3 := 0
      c4 := -(v 1).c10 - (v 2).c4 - (v 2).c11
      c5 := (v 1).c3 + (v 1).c6 - (v 1).c7 - (v 1).c9 - (v 1).c10 - (v 1).c11 - (v 2).c5 + (v 2).c8 - (v 2).c11
      c6 := 0
      c7 := -(v 0).c6 - (v 1).c3 - (v 1).c10 + (v 2).c3 - (v 2).c5 + (v 2).c8 - (v 2).c11
      c8 := -(v 1).c11
      c9 := (v 0).c6 + (v 1).c3 + (v 1).c5 + (v 1).c10 - (v 2).c3 + (v 2).c5 - (v 2).c7 + (v 2).c9 + (v 2).c11
      c10 := -(v 1).c7 + (v 1).c9 + (v 2).c3 - (v 2).c4 - (v 2).c5 - (v 2).c9 - (v 2).c10
      c11 := (v 1).c3 - (v 1).c5 - (v 1).c9 + (v 2).c4 + (v 2).c8
    }
  | 1 => {
      c0 := -(v 2).c8
      c1 := -(v 2).c7 - (v 2).c9
      c2 := 0
      c3 := 0
      c4 := -(v 2).c10
      c5 := 0
      c6 := 0
      c7 := -(v 2).c4 + (v 2).c5
      c8 := (v 2).c4 - (v 2).c11
      c9 := 0
      c10 := (v 2).c7
      c11 := (v 1).c7 + (v 1).c9 + (v 2).c3 - (v 2).c4 - (v 2).c5 - (v 2).c9 + (v 2).c10
    }
  | 2 => {
      c0 := (v 2).c4
      c1 := 0
      c2 := 0
      c3 := 0
      c4 := 0
      c5 := 0
      c6 := 0
      c7 := 0
      c8 := 0
      c9 := 0
      c10 := 0
      c11 := 0
    }

/-- `𝔽₃`-linear map `T³` acting on the 36-dimensional module `V_{R_reg} = Fin 3 → RReg`. -/
def T3Lin : (Fin 3 → RReg) →ₗ[ZMod 3] (Fin 3 → RReg) where
  toFun v := (TMat ^ 3).mulVec v
  map_add' u v := Matrix.mulVec_add _ u v
  map_smul' a v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, RingHom.id_apply,
      smul_add, mul_smul_comm_f3]

/-- `𝔽₃`-linear map `Ψ` acting on the 36-dimensional module `V_{R_reg} = Fin 3 → RReg`. -/
def PsiLin : (Fin 3 → RReg) →ₗ[ZMod 3] (Fin 3 → RReg) where
  toFun v := PsiMat.mulVec v
  map_add' u v := Matrix.mulVec_add _ u v
  map_smul' a v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, RingHom.id_apply,
      smul_add, mul_smul_comm_f3]

def S1Lin : (Fin 3 → RReg) →ₗ[ZMod 3] (Fin 3 → RReg) where
  toFun := homotopyS1
  map_add' u v := by
    funext i; fin_cases i <;> ext <;>
      simp [homotopyS1, (show ∀ a b : RReg, a + b = add a b from fun _ _ => rfl), add] <;> ring
  map_smul' a v := by
    funext i; fin_cases i <;> ext <;>
      simp [homotopyS1, (show ∀ c x, c • x = smulF3 c x from fun _ _ => rfl), smulF3] <;> ring

def S2Lin : (Fin 3 → RReg) →ₗ[ZMod 3] (Fin 3 → RReg) where
  toFun := homotopyS2
  map_add' u v := by
    funext i; fin_cases i <;> ext <;>
      simp [homotopyS2, (show ∀ a b : RReg, a + b = add a b from fun _ _ => rfl), add] <;> ring
  map_smul' a v := by
    funext i; fin_cases i <;> ext <;>
      simp [homotopyS2, (show ∀ c x, c • x = smulF3 c x from fun _ _ => rfl), smulF3] <;> ring

/-- Standard 36-element `𝔽₃`-basis of `V_{R_reg} = Fin 3 → RReg`. -/
def stdVec (i : Fin 3) (k : Fin 12) : Fin 3 → RReg :=
  fun j => if j = i then basis k else 0

theorem vec_eq_sum_stdVec (v : Fin 3 → RReg) :
    v = ∑ i : Fin 3, ∑ k : Fin 12, coord (v i) k • stdVec i k := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, stdVec]
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp [← eq_sum_basis]

private theorem gl3_homotopy_h1_0 (v : Fin 3 → RReg) :
    (PsiVal.mulVec (homotopyS2 v) + homotopyS1 (T3Val.mulVec v)) 0 = v 0 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hadd : ∀ a b : RReg, a + b = add a b := fun _ _ => rfl
  have hmul : ∀ a b : RReg, a * b = mul a b := fun _ _ => rfl
  ext
  all_goals
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      T3Val, PsiVal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      homotopyS1, homotopyS2, hadd, hmul, add, mul,
      zero_mul, one_mul, add_zero, zero_add]
  · linear_combination (-(v 0).c0) * h3
  · linear_combination (-(v 0).c1) * h3
  · linear_combination (-(v 0).c2 + (v 2).c2 - (v 2).c4 - (v 2).c8) * h3
  · linear_combination (-2*(v 0).c10 + 2*(v 0).c11 - (v 0).c3 + 2*(v 0).c9 + (v 1).c1 + (v 1).c10 - (v 1).c11 + (v 1).c3 - (v 1).c4 - (v 1).c5 + (v 1).c7 + (v 1).c8 - 2*(v 1).c9 - (v 2).c3 + (v 2).c4 + (v 2).c5 - 3*(v 2).c8 + (v 2).c9) * h3
  · linear_combination (-(v 0).c4 - (v 2).c0 + (v 2).c2 - (v 2).c4 - (v 2).c8) * h3
  · linear_combination (-(v 0).c5 + (v 1).c7 - (v 1).c9 - (v 2).c1 + (v 2).c2 - (v 2).c3 + (v 2).c5 - (v 2).c8 + (v 2).c9) * h3
  · linear_combination (-(v 0).c6 - (v 1).c10 - (v 1).c3 + (v 1).c9 - (v 2).c11 + (v 2).c3 - (v 2).c4 - (v 2).c5 + (v 2).c7) * h3
  · linear_combination ((v 0).c7 - (v 1).c3 + (v 1).c5 + (v 1).c9 + (v 2).c11 - (v 2).c8) * h3
  · linear_combination (-(v 0).c8 - (v 1).c0) * h3
  · linear_combination ((v 0).c9 + (v 1).c10 + (v 1).c3 - (v 1).c5 - (v 1).c9 + (v 2).c8) * h3
  · linear_combination ((v 0).c10 + (v 1).c11 + 2*(v 2).c8) * h3
  · linear_combination (-(v 0).c11 - (v 1).c8) * h3

private theorem gl3_homotopy_h1_1 (v : Fin 3 → RReg) :
    (PsiVal.mulVec (homotopyS2 v) + homotopyS1 (T3Val.mulVec v)) 1 = v 1 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hadd : ∀ a b : RReg, a + b = add a b := fun _ _ => rfl
  have hmul : ∀ a b : RReg, a * b = mul a b := fun _ _ => rfl
  ext
  all_goals
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      T3Val, PsiVal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      homotopyS1, homotopyS2, hadd, hmul, add, mul,
      zero_mul, one_mul, add_zero, zero_add]
  · linear_combination (-(v 1).c0) * h3
  · linear_combination (-(v 1).c1) * h3
  · linear_combination (-(v 1).c2 - (v 2).c0 - (v 2).c8) * h3
  · linear_combination (-(v 1).c3 - (v 1).c7 + (v 1).c9 - (v 2).c10 + (v 2).c3 - (v 2).c4 - (v 2).c5 - 2*(v 2).c8 - 2*(v 2).c9) * h3
  · linear_combination (-2*(v 0).c10 - 2*(v 1).c11 - 3*(v 2).c8) * h3
  · linear_combination (-(v 1).c5 - (v 2).c8 - (v 2).c9) * h3
  · linear_combination (-(v 1).c6 + (v 1).c7 - (v 1).c9 - (v 2).c3 + (v 2).c4 + 2*(v 2).c5 + 2*(v 2).c9) * h3
  · linear_combination (-(v 1).c9 - (v 2).c3 + (v 2).c4 + (v 2).c5 + (v 2).c9) * h3
  · linear_combination (-(v 1).c8 - (v 2).c0) * h3
  · linear_combination (-(v 1).c7 - (v 2).c10 + (v 2).c3 - (v 2).c4 - (v 2).c5 - (v 2).c9) * h3
  · linear_combination (-(v 1).c10 - (v 2).c11) * h3
  · linear_combination (-(v 1).c11) * h3

private theorem gl3_homotopy_h1_2 (v : Fin 3 → RReg) :
    (PsiVal.mulVec (homotopyS2 v) + homotopyS1 (T3Val.mulVec v)) 2 = v 2 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hadd : ∀ a b : RReg, a + b = add a b := fun _ _ => rfl
  have hmul : ∀ a b : RReg, a * b = mul a b := fun _ _ => rfl
  ext
  all_goals
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      T3Val, PsiVal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      homotopyS1, homotopyS2, hadd, hmul, add, mul,
      zero_mul, one_mul, add_zero, zero_add]
  · linear_combination (-(v 2).c0) * h3
  · linear_combination (-(v 2).c1) * h3
  · linear_combination (-(v 2).c8) * h3
  · linear_combination (-(v 1).c7 - (v 1).c9 - (v 2).c10 - (v 2).c3 + 2*(v 2).c4) * h3
  · linear_combination ((v 2).c4 - (v 2).c5) * h3
  · linear_combination ((v 1).c7 + (v 1).c9 - (v 2).c11 + (v 2).c3 - (v 2).c4 - (v 2).c7 - (v 2).c8 - (v 2).c9) * h3
  · linear_combination (-(v 2).c7) * h3
  · linear_combination (-(v 2).c8) * h3
  · linear_combination (-(v 2).c9) * h3
  · linear_combination (-(v 2).c10) * h3
  · linear_combination (-(v 2).c11 + (v 2).c4) * h3

private theorem gl3_homotopy_h2_0 (v : Fin 3 → RReg) :
    (T3Val.mulVec (homotopyS1 v) + homotopyS2 (PsiVal.mulVec v)) 0 = v 0 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hadd : ∀ a b : RReg, a + b = add a b := fun _ _ => rfl
  have hmul : ∀ a b : RReg, a * b = mul a b := fun _ _ => rfl
  ext
  all_goals
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      T3Val, PsiVal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      homotopyS1, homotopyS2, hadd, hmul, add, mul,
      zero_mul, one_mul, add_zero, zero_add]
  · ring
  · linear_combination (-(v 0).c1 - (v 1).c4 - (v 2).c8) * h3
  · linear_combination (-(v 0).c1 - (v 0).c4 - (v 0).c8 - (v 1).c4 - (v 1).c8 - (v 2).c0) * h3
  · linear_combination (-(v 0).c3 + (v 1).c2 + (v 1).c5 + (v 1).c9 + (v 2).c3 - (v 2).c5 - (v 2).c7 - (v 2).c9) * h3
  · linear_combination (-(v 0).c4 - (v 1).c8 - (v 2).c0) * h3
  · linear_combination (-(v 0).c5 + 2*(v 1).c0 + (v 1).c2 + (v 1).c5 + (v 1).c7 - (v 1).c8 + 2*(v 1).c9 - 2*(v 2).c1 + (v 2).c3 - (v 2).c5 - (v 2).c7 - (v 2).c9) * h3
  · linear_combination (-(v 0).c6 - (v 1).c9 - (v 2).c1 - (v 2).c2 + (v 2).c3 - (v 2).c5) * h3
  · linear_combination (-(v 0).c10 + (v 0).c11 - (v 0).c4 + (v 0).c9 + (v 1).c1 + (v 1).c10 - (v 1).c11 - (v 1).c8 - (v 2).c0 + (v 2).c4 - (v 2).c8) * h3
  · linear_combination (-(v 0).c8) * h3
  · linear_combination ((v 0).c10 - (v 0).c11 + (v 0).c4 - (v 0).c7 - 2*(v 0).c9 + (v 1).c0 + (v 1).c11 + (v 1).c8 + (v 2).c0 - 2*(v 2).c4 + (v 2).c8) * h3
  · linear_combination ((v 0).c1 + (v 0).c10 - (v 1).c4) * h3
  · linear_combination (-(v 0).c11 + (v 1).c0 + (v 2).c0) * h3

private theorem gl3_homotopy_h2_1 (v : Fin 3 → RReg) :
    (T3Val.mulVec (homotopyS1 v) + homotopyS2 (PsiVal.mulVec v)) 1 = v 1 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hadd : ∀ a b : RReg, a + b = add a b := fun _ _ => rfl
  have hmul : ∀ a b : RReg, a * b = mul a b := fun _ _ => rfl
  ext
  all_goals
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      T3Val, PsiVal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      homotopyS1, homotopyS2, hadd, hmul, add, mul,
      zero_mul, one_mul, add_zero, zero_add]
  · linear_combination (-(v 1).c0) * h3
  · linear_combination (-(v 1).c1 - (v 2).c4) * h3
  · linear_combination (-(v 1).c2) * h3
  · linear_combination (-(v 1).c2 - (v 1).c3 - (v 1).c9 - (v 2).c1 - (v 2).c3 + (v 2).c5) * h3
  · linear_combination (-(v 1).c4 - (v 2).c8) * h3
  · linear_combination ((v 2).c7 - (v 2).c9) * h3
  · linear_combination (-2*(v 0).c3 + 2*(v 1).c2 + 2*(v 1).c5 + (v 1).c6 + (v 1).c9 + 2*(v 2).c2 + (v 2).c3 - (v 2).c5 - 2*(v 2).c7 - 2*(v 2).c9) * h3
  · linear_combination ((v 1).c2 + (v 1).c5 - (v 1).c7 + (v 1).c9 - (v 2).c1 - (v 2).c10 + (v 2).c3 - (v 2).c5 - (v 2).c7 - (v 2).c9) * h3
  · linear_combination (-(v 1).c8) * h3
  · linear_combination (-(v 1).c2 - (v 1).c5 - 2*(v 1).c9 - (v 2).c1 - (v 2).c3 + (v 2).c5 + (v 2).c7 + (v 2).c9) * h3
  · linear_combination (-(v 1).c10 - (v 2).c11 - (v 2).c4) * h3
  · linear_combination ((v 0).c1 - (v 1).c11 + (v 1).c4) * h3

private theorem gl3_homotopy_h2_2 (v : Fin 3 → RReg) :
    (T3Val.mulVec (homotopyS1 v) + homotopyS2 (PsiVal.mulVec v)) 2 = v 2 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hadd : ∀ a b : RReg, a + b = add a b := fun _ _ => rfl
  have hmul : ∀ a b : RReg, a * b = mul a b := fun _ _ => rfl
  ext
  all_goals
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      T3Val, PsiVal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      homotopyS1, homotopyS2, hadd, hmul, add, mul,
      zero_mul, one_mul, add_zero, zero_add]
  · linear_combination (-(v 2).c1) * h3
  · linear_combination (-(v 2).c2) * h3
  · linear_combination ((v 1).c9 + (v 2).c5) * h3
  · linear_combination (-(v 2).c4) * h3
  · linear_combination (-(v 1).c2 + (v 2).c5) * h3
  · linear_combination (-(v 1).c9 - (v 2).c1 + (v 2).c2 - (v 2).c3 - (v 2).c5 - (v 2).c6) * h3
  · linear_combination ((v 1).c5 - (v 2).c9) * h3
  · linear_combination (-(v 2).c8) * h3
  · linear_combination (-(v 1).c5 + (v 2).c7) * h3
  · linear_combination (-2*(v 2).c1 - (v 2).c10) * h3
  · linear_combination (-(v 2).c11 - (v 2).c4) * h3

theorem gl3_homotopy_identities (v : Fin 3 → RReg) :
    PsiLin (S2Lin v) + S1Lin (T3Lin v) = v ∧
    T3Lin (S1Lin v) + S2Lin (PsiLin v) = v := by
  constructor
  · change PsiMat.mulVec (homotopyS2 v) + homotopyS1 ((TMat ^ 3).mulVec v) = v
    rw [TMat_cube_eq, PsiMat_eq]
    funext i; fin_cases i
    · exact gl3_homotopy_h1_0 v
    · exact gl3_homotopy_h1_1 v
    · exact gl3_homotopy_h1_2 v
  · change (TMat ^ 3).mulVec (homotopyS1 v) + homotopyS2 (PsiMat.mulVec v) = v
    rw [TMat_cube_eq, PsiMat_eq]
    funext i; fin_cases i
    · exact gl3_homotopy_h2_0 v
    · exact gl3_homotopy_h2_1 v
    · exact gl3_homotopy_h2_2 v

/-- **Campaign 7 Theorem 2(3c) — Full Exactness of the 2-Periodic Resolution on `V_{R_reg}` (`dim 36`):**
`ker(T³) = im(Ψ)` AND `ker(Ψ) = im(T³)` identically! -/
theorem gl3_exact_ker_T3_eq_range_Psi :
    LinearMap.ker T3Lin = LinearMap.range PsiLin := by
  ext v
  constructor
  · intro hv
    rw [LinearMap.mem_ker] at hv
    have hid := (gl3_homotopy_identities v).1
    rw [hv, map_zero, add_zero] at hid
    exact ⟨S2Lin v, hid⟩
  · rintro ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    change (TMat ^ 3).mulVec (PsiMat.mulVec w) = 0
    rw [Matrix.mulVec_mulVec, gl3_matrix_factorization_zero.1, Matrix.zero_mulVec]

theorem gl3_exact_ker_Psi_eq_range_T3 :
    LinearMap.ker PsiLin = LinearMap.range T3Lin := by
  ext v
  constructor
  · intro hv
    rw [LinearMap.mem_ker] at hv
    have hid := (gl3_homotopy_identities v).2
    rw [hv, map_zero, add_zero] at hid
    exact ⟨S1Lin v, hid⟩
  · rintro ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    change PsiMat.mulVec ((TMat ^ 3).mulVec w) = 0
    rw [Matrix.mulVec_mulVec, gl3_matrix_factorization_zero.2, Matrix.zero_mulVec]

end RReg

/-- Exact 10-dimensional proper-parabolic quotient `R_split = R_reg / K` (dropping `c3 = c₃³`
and `c6 = c₂ c₃²`). -/
@[ext]
structure RSplit where
  c0 : ZMod 3
  c1 : ZMod 3
  c2 : ZMod 3
  c4 : ZMod 3
  c5 : ZMod 3
  c7 : ZMod 3
  c8 : ZMod 3
  c9 : ZMod 3
  c10 : ZMod 3
  c11 : ZMod 3
  deriving DecidableEq

namespace RSplit

/-- Quotient projection `R_reg → R_split`. -/
def pi (x : RReg) : RSplit :=
  ⟨x.c0, x.c1, x.c2, x.c4, x.c5, x.c7, x.c8, x.c9, x.c10, x.c11⟩

/-- Linear section `R_split → R_reg` setting `c3 = c6 = 0`. -/
def lift (a : RSplit) : RReg :=
  ⟨a.c0, a.c1, a.c2, 0, a.c4, a.c5, 0, a.c7, a.c8, a.c9, a.c10, a.c11⟩

theorem pi_lift (a : RSplit) : pi (lift a) = a := rfl

def mul (a b : RSplit) : RSplit := pi (lift a * lift b)

instance : Zero RSplit := ⟨pi 0⟩
instance : One RSplit := ⟨pi 1⟩
instance : Add RSplit := ⟨fun a b => pi (lift a + lift b)⟩
instance : Neg RSplit := ⟨fun a => pi (-lift a)⟩
instance : Sub RSplit := ⟨fun a b => pi (lift a - lift b)⟩
instance : Mul RSplit := ⟨mul⟩

theorem pi_mul (x y : RReg) : pi (x * y) = pi x * pi y := by
  ext <;> rfl

theorem pi_add (x y : RReg) : pi (x + y) = pi x + pi y := rfl
theorem pi_neg (x : RReg) : pi (-x) = -pi x := rfl
theorem pi_sub (x y : RReg) : pi (x - y) = pi x - pi y := rfl

instance : CommRing RSplit where
  add_assoc := fun a b c => by ext <;> exact add_assoc _ _ _
  zero_add := fun a => by ext <;> exact zero_add _
  add_zero := fun a => by ext <;> exact add_zero _
  add_comm := fun a b => by ext <;> exact add_comm _ _
  neg_add_cancel := fun a => by ext <;> exact neg_add_cancel _
  sub_eq_add_neg := fun a b => by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib := fun a b c => by
    rw [← pi_lift a, ← pi_lift b, ← pi_lift c, ← pi_add, ← pi_mul, ← pi_mul, ← pi_mul,
      ← pi_add, left_distrib]
  right_distrib := fun a b c => by
    rw [← pi_lift a, ← pi_lift b, ← pi_lift c, ← pi_add, ← pi_mul, ← pi_mul, ← pi_mul,
      ← pi_add, right_distrib]
  zero_mul := fun a => by
    change pi 0 * a = pi 0
    rw [← pi_lift a, ← pi_mul, zero_mul]
  mul_zero := fun a => by
    change a * pi 0 = pi 0
    rw [← pi_lift a, ← pi_mul, mul_zero]
  one_mul := fun a => by
    change pi 1 * a = a
    rw [← pi_lift a, ← pi_mul, one_mul]
  mul_one := fun a => by
    change a * pi 1 = a
    rw [← pi_lift a, ← pi_mul, mul_one]
  mul_comm := fun a b => by
    rw [← pi_lift a, ← pi_lift b, ← pi_mul, ← pi_mul, mul_comm]
  mul_assoc := fun a b c => by
    rw [← pi_lift a, ← pi_lift b, ← pi_lift c, ← pi_mul, ← pi_mul, ← pi_mul, ← pi_mul, mul_assoc]
  natCast := fun n => pi (n : RReg)
  natCast_zero := by change pi ((0 : ℕ) : RReg) = pi 0; rw [Nat.cast_zero]
  natCast_succ := fun n => by
    change pi ((n + 1 : ℕ) : RReg) = pi (n : RReg) + pi 1
    rw [Nat.cast_succ, pi_add]
  intCast := fun n => pi (n : RReg)
  intCast_ofNat := fun n => by
    change pi ((Int.ofNat n : ℤ) : RReg) = pi (n : RReg)
    simp
  intCast_negSucc := fun n => by
    change pi ((Int.negSucc n : ℤ) : RReg) = -pi ((n + 1 : ℕ) : RReg)
    rw [Int.cast_negSucc, pi_neg]

/-- Surjective quotient ring homomorphism `π_split : R_reg ↠ R_split`. -/
def piHom : RReg →+* RSplit where
  toFun := pi
  map_one' := rfl
  map_mul' := pi_mul
  map_zero' := rfl
  map_add' := pi_add

theorem piHom_surjective : Function.Surjective piHom := fun a => ⟨lift a, pi_lift a⟩

/-- Companion matrix `T_split` on the proper-parabolic ring `R_split = R_reg / K`. -/
def TSplit : Matrix (Fin 3) (Fin 3) RSplit := RReg.TMat.map piHom

/-- **Campaign 7 Theorem 1(3) & Theorem 2(2) — Exact Proper-Parabolic Ceiling on `R_split`:**
On `R_split = R_reg / K`, `T_split⁹ = 0` (`ν ≤ 9 = 3m`) and `tr(T_split³) = 0` identically! -/
theorem gl3_split_ceiling :
    TSplit ^ 9 = 0 ∧ (TSplit ^ 3).trace = 0 := by
  have hmap_mul : ∀ A B : Matrix (Fin 3) (Fin 3) RReg,
      A.map piHom * B.map piHom = (A * B).map piHom := by
    intro A B; funext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  have hmap_pow : ∀ k : ℕ, TSplit ^ k = (RReg.TMat ^ k).map piHom := by
    intro k
    induction k with
    | zero => funext i j; fin_cases i <;> fin_cases j <;> rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, TSplit, hmap_mul]
  rw [hmap_pow 9, hmap_pow 3, RReg.gl3_T_pow_nine, RReg.c3g_cube_eq, RReg.TMat_cube_eq]
  constructor
  · funext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply]; decide)
  · simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, Fin.sum_univ_three]; decide

/-- **Campaign 7 Theorem 2(2) — Failure of Gorensteinness on `R_split` (`dim Soc(R_split) ≥ 3`):**
The three linearly independent elements `s₁ = c₃²`, `s₂ = c₂ c₃`, `s₃ = c₁ c₃ - c₂²` in `R_split`
ALL lie in `Soc(R_split)` (annihilated by `c₁, c₂, c₃`), proving `R_split` is NOT Gorenstein! -/
theorem gl3_non_gorenstein_split :
    let c1s := pi RReg.c1g
    let c2s := pi RReg.c2g
    let c3s := pi RReg.c3g
    let s1 := c3s ^ 2
    let s2 := c2s * c3s
    let s3 := c1s * c3s - c2s ^ 2
    (c1s * s1 = 0 ∧ c2s * s1 = 0 ∧ c3s * s1 = 0) ∧
    (c1s * s2 = 0 ∧ c2s * s2 = 0 ∧ c3s * s2 = 0) ∧
    (c1s * s3 = 0 ∧ c2s * s3 = 0 ∧ c3s * s3 = 0) ∧
    (∀ a b d : ZMod 3,
      (pi (a • 1) * s1 + pi (b • 1) * s2 + pi (d • 1) * s3 = 0) →
        a = 0 ∧ b = 0 ∧ d = 0) := by
  dsimp only
  have hs1 : pi RReg.c3g ^ 2 = ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ := by rw [sq]; decide
  have hs2 : pi RReg.c2g * pi RReg.c3g = ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩ := by decide
  have hs3 : pi RReg.c1g * pi RReg.c3g - pi RReg.c2g ^ 2 = ⟨0, 0, 0, 0, 0, 2, 0, 1, 0, 0⟩ := by
    rw [sq]; decide
  rw [hs1, hs2, hs3]
  refine ⟨by decide, by decide, by decide, by decide⟩

end RSplit

/-- **Campaign 7 Theorem 1(2) — Exact 2-Term Basic-Stratum Gluing Complex `G_basic = [Λ --(·3)--> Λ]`:**
The finite gluing ring `Λ = ℤ₃[π]/(π³) ≅ (ℤ/9ℤ) ⊕ (ℤ/3ℤ) π` has exact cardinality `27`,
`H⁰(G_basic) = Λ[3]` has cardinality `9 = |𝔽₃²|`, and `3Λ` has cardinality `3`
(so `|H¹(G_basic)| = |Λ / 3Λ| = 27 / 3 = 9 = |𝔽₃²|`). -/
theorem gl3_basic_gluing_complex_counts :
    Fintype.card (ZMod 9 × ZMod 3) = 27 ∧
    (Finset.univ.filter (fun p : ZMod 9 × ZMod 3 => (3 * p.1, 3 * p.2) = (0, 0))).card = 9 ∧
    ((Finset.univ : Finset (ZMod 9 × ZMod 3)).image (fun p => (3 * p.1, 3 * p.2))).card = 3 := by
  decide

end GL3BasicStratumSeam

/-! ============================================================================
    SECTION 4: CAMPAIGN 9 · THEOREMS B1, B2 & B3
    Furstenberg Multi-Parameter `p = 23` Quadratic-Field Norm Identity,
    Order Integrality in `ℤ[√-23]`, Permutation `ℓ₁` Bounds &
    General Overdetermined Left-Nullvector Quadratic Floor Theorem
    ============================================================================ -/

section FurstenbergMultiParam

open scoped Matrix

/-- Exact degree-11 polynomial `P(r)` in `2 α_r = P(r) + Q(r) √(-23)` where
`α_r = ∏_{a ∈ H} (r - ξ₂₃ᵃ)` (`H = ⟨2, 3⟩ mod 23`). -/
def furstenbergP {R : Type*} [CommRing R] (r : R) : R :=
  2 * r ^ 11 + r ^ 10 - 5 * r ^ 9 - 8 * r ^ 8 - 7 * r ^ 7 - 4 * r ^ 6 +
  4 * r ^ 5 + 7 * r ^ 4 + 8 * r ^ 3 + 5 * r ^ 2 - r - 2

/-- Exact degree-10 polynomial `Q(r)` in `2 α_r = P(r) + Q(r) √(-23)`. -/
def furstenbergQ {R : Type*} [CommRing R] (r : R) : R :=
  -r ^ 10 - r ^ 9 + r ^ 7 + 2 * r ^ 6 + 2 * r ^ 5 + r ^ 4 - r ^ 2 - r

/-- **Campaign 9 Theorem B1(1a) — Universal Cyclotomic Quadratic-Field Norm Identity (`p = 23`):**
Over ANY commutative ring `R` and for EVERY `r ∈ R`,
`(r - 1) * (P(r)² + 23 * Q(r)²) = 4 * (r²³ - 1)`,
equivalently `N_{ℚ(√-23)/ℚ}(α_r) = Φ₂₃(r) = (r²³ - 1) / (r - 1)`. -/
theorem furstenberg_p23_norm_identity {R : Type*} [CommRing R] (r : R) :
    (r - 1) * (furstenbergP r ^ 2 + 23 * furstenbergQ r ^ 2) = 4 * (r ^ 23 - 1) := by
  unfold furstenbergP furstenbergQ
  ring

/-- **Campaign 9 Theorem B1(1b) — All-Integer Order Integrality `α_r ∈ ℤ[√-23]`:**
For EVERY integer `r ∈ ℤ`, BOTH `P(r)` and `Q(r)` are EVEN integers (`2 ∣ P(r)` and `2 ∣ Q(r)`),
proving `α_r = A(r) + B(r) √(-23)` lies in the order `ℤ[√-23]` with NO half-integer denominator! -/
theorem furstenberg_p23_even_integrality (r : ℤ) :
    (2 : ℤ) ∣ furstenbergP r ∧ (2 : ℤ) ∣ furstenbergQ r := by
  have hpar : Even r ∨ Odd r := Int.even_or_odd r
  rcases hpar with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · constructor
    · refine ⟨2048 * k ^ 11 + 512 * k ^ 10 - 1280 * k ^ 9 - 1024 * k ^ 8 - 448 * k ^ 7 -
        128 * k ^ 6 + 64 * k ^ 5 + 56 * k ^ 4 + 32 * k ^ 3 + 10 * k ^ 2 - k - 1, ?_⟩
      unfold furstenbergP; ring
    · refine ⟨-512 * k ^ 10 - 256 * k ^ 9 + 64 * k ^ 7 + 64 * k ^ 6 + 32 * k ^ 5 +
        8 * k ^ 4 - 2 * k ^ 2 - k, ?_⟩
      unfold furstenbergQ; ring
  · constructor
    · refine ⟨2048 * k ^ 11 + 11776 * k ^ 10 + 29440 * k ^ 9 + 41216 * k ^ 8 + 33856 * k ^ 7 +
        13984 * k ^ 6 - 1104 * k ^ 5 - 4784 * k ^ 4 - 2668 * k ^ 3 - 690 * k ^ 2 - 69 * k, ?_⟩
      unfold furstenbergP; ring
    · refine ⟨-512 * k ^ 10 - 2816 * k ^ 9 - 6912 * k ^ 8 - 9920 * k ^ 7 - 9120 * k ^ 6 -
        5488 * k ^ 5 - 2080 * k ^ 4 - 420 * k ^ 3 - 10 * k ^ 2 + 11 * k + 1, ?_⟩
      unfold furstenbergQ; ring

/-- Exact integer order-norm identity `(r - 1) * (A(r)² + 23 B(r)²) = r²³ - 1` for EVERY `r ∈ ℤ`,
together with exact table verification at `r ∈ {2, 3, 4, 5, 7}`! -/
theorem furstenberg_p23_order_norm (r : ℤ) :
    (r - 1) * ((furstenbergP r / 2) ^ 2 + 23 * (furstenbergQ r / 2) ^ 2) = r ^ 23 - 1 := by
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := furstenberg_p23_even_integrality r
  have hA' : furstenbergP r / 2 = A := by rw [hA]; omega
  have hB' : furstenbergQ r / 2 = B := by rw [hB]; omega
  have hid := furstenberg_p23_norm_identity r
  rw [hA, hB] at hid
  rw [hA', hB']
  have h4 : 4 * ((r - 1) * (A ^ 2 + 23 * B ^ 2)) = 4 * (r ^ 23 - 1) := by
    calc 4 * ((r - 1) * (A ^ 2 + 23 * B ^ 2))
        = (r - 1) * ((2 * A) ^ 2 + 23 * (2 * B) ^ 2) := by ring
      _ = 4 * (r ^ 23 - 1) := hid
  exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h4

theorem furstenberg_p23_table_witnesses :
    (furstenbergP (2 : ℤ) / 2 = -160 ∧ furstenbergQ (2 : ℤ) / 2 = -603) ∧
    (furstenbergP (3 : ℤ) / 2 = 123005 ∧ furstenbergQ (3 : ℤ) / 2 = -37266) ∧
    (furstenbergP (4 : ℤ) / 2 = 3738789 ∧ furstenbergQ (4 : ℤ) / 2 = -641930) ∧
    (furstenbergP (5 : ℤ) / 2 = 46969934 ∧ furstenbergQ (5 : ℤ) / 2 = -5801265) ∧
    (furstenbergP (7 : ℤ) / 2 = 1991546955 ∧ furstenbergQ (7 : ℤ) / 2 = -160867028) := by
  norm_num [furstenbergP, furstenbergQ]

/-- **Campaign 9 Part II §1 — Unit-Circle & Conjugation-Orbit Identity for `f_r(z) = (r - z)/(r - z̄)`:**
For any `r : ℝ` and `z : ℂ` with `(r : ℂ) - starRingEnd ℂ z ≠ 0`:
1. `Complex.normSq ((r - z) / (r - conj z)) = 1`;
2. `f_r(z) * f_r(conj z) = 1` (so every conjugation-invariant orbit has `∏ f_r(z) = 1` for all `r`). -/
theorem furstenberg_fr_unit_and_conj (r : ℝ) (z : ℂ)
    (h1 : (r : ℂ) - starRingEnd ℂ z ≠ 0) (h2 : (r : ℂ) - z ≠ 0) :
    Complex.normSq (((r : ℂ) - z) / ((r : ℂ) - starRingEnd ℂ z)) = 1 ∧
    (((r : ℂ) - z) / ((r : ℂ) - starRingEnd ℂ z)) *
    (((r : ℂ) - starRingEnd ℂ z) / ((r : ℂ) - z)) = 1 := by
  constructor
  · rw [map_div₀]
    have hconj : starRingEnd ℂ ((r : ℂ) - z) = (r : ℂ) - starRingEnd ℂ z := by
      simp
    have hns : Complex.normSq ((r : ℂ) - starRingEnd ℂ z) = Complex.normSq ((r : ℂ) - z) := by
      rw [← hconj, Complex.normSq_conj]
    rw [hns]
    have hne0 : Complex.normSq ((r : ℂ) - z) ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr h2)
    exact div_self hne0
  · rw [div_mul_div_comm, mul_comm ((r : ℂ) - z), div_self (mul_ne_zero h1 h2)]

/-- **Campaign 9 Theorem B2(2) — Permutation-Invariant `ℓ₁` Lower Bounds:**
For any permutation `σ` of a finite type `ι` and any perturbation `δ : ι → ℝ`,
`∑ |δ (σ i) - 2 δ i| ≥ ∑ |δ i|` and `∑ |δ (σ i) - 3 δ i| ≥ 2 ∑ |δ i|`. -/
theorem perm_l1_lower_two {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (δ : ι → ℝ) :
    ∑ i : ι, |δ i| ≤ ∑ i : ι, |δ (σ i) - 2 * δ i| := by
  have hcomp : ∑ i : ι, |δ (σ i)| = ∑ i : ι, |δ i| :=
    Equiv.sum_comp σ (fun i => |δ i|)
  have hpt : ∀ i : ι, 2 * |δ i| - |δ (σ i)| ≤ |δ (σ i) - 2 * δ i| := by
    intro i
    have h1 := abs_sub_abs_le_abs_sub (2 * δ i) (δ (σ i))
    rw [abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    exact h1
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcomp] at hsum
  linarith

theorem perm_l1_lower_three {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (δ : ι → ℝ) :
    2 * ∑ i : ι, |δ i| ≤ ∑ i : ι, |δ (σ i) - 3 * δ i| := by
  have hcomp : ∑ i : ι, |δ (σ i)| = ∑ i : ι, |δ i| :=
    Equiv.sum_comp σ (fun i => |δ i|)
  have hpt : ∀ i : ι, 3 * |δ i| - |δ (σ i)| ≤ |δ (σ i) - 3 * δ i| := by
    intro i
    have h1 := abs_sub_abs_le_abs_sub (3 * δ i) (δ (σ i))
    rw [abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
    exact h1
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcomp] at hsum
  linarith

/-- `ℓ₁` norm `∑ |c_i|` on a finite index type. -/
def l1Norm {ι : Type*} [Fintype ι] (c : ι → ℝ) : ℝ := ∑ i : ι, |c i|

/-- Squared `ℓ₂` norm `∑ δ_j²` on a finite index type. -/
def l2NormSq {ι : Type*} [Fintype ι] (δ : ι → ℝ) : ℝ := ∑ j : ι, δ j ^ 2

/-- **Campaign 9 Theorem B3 — General Overdetermined Left-Nullvector Quadratic Floor (Multiplicative):**
Let `J : Matrix κ μ ℝ`, let `c : κ → ℝ` be ANY left nullvector (`Jᵀ *ᵥ c = 0`), and suppose
`Θ₁ + J *ᵥ δ + Q = 0` with `∀ i, |Q i| ≤ C₂ * ‖δ‖₂²`. Then unconditionally:
`|c ⬝ᵥ Θ₁| ≤ C₂ * ‖c‖₁ * ‖δ‖₂²`! -/
theorem overdetermined_left_nullvector_floor_mul {κ μ : Type*} [Fintype κ] [Fintype μ]
    (J : Matrix κ μ ℝ) (c Θ₁ Q : κ → ℝ) (δ : μ → ℝ) (C₂ : ℝ)
    (hnull : Jᵀ.mulVec c = 0)
    (heq : Θ₁ + J.mulVec δ + Q = 0)
    (hQ : ∀ i : κ, |Q i| ≤ C₂ * l2NormSq δ) :
    |dotProduct c Θ₁| ≤ C₂ * l1Norm c * l2NormSq δ := by
  have hkill : dotProduct c (J.mulVec δ) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hnull, zero_dotProduct]
  have hdot0 : dotProduct c Θ₁ + dotProduct c (J.mulVec δ) + dotProduct c Q = 0 := by
    have := congrArg (dotProduct c) heq
    rw [dotProduct_add, dotProduct_add, dotProduct_zero] at this
    exact this
  rw [hkill, add_zero] at hdot0
  have hθ_eq : dotProduct c Θ₁ = -dotProduct c Q := eq_neg_of_add_eq_zero_left hdot0
  rw [hθ_eq, abs_neg]
  calc |dotProduct c Q|
      = |∑ i : κ, c i * Q i| := rfl
    _ ≤ ∑ i : κ, |c i * Q i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : κ, |c i| * |Q i| := by simp_rw [abs_mul]
    _ ≤ ∑ i : κ, |c i| * (C₂ * l2NormSq δ) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hQ i) (abs_nonneg _)
    _ = (∑ i : κ, |c i|) * (C₂ * l2NormSq δ) := (Finset.sum_mul _ _ _).symm
    _ = C₂ * l1Norm c * l2NormSq δ := by unfold l1Norm; ring

/-- **Campaign 9 Theorem B3 — General Overdetermined Left-Nullvector Quadratic Floor (Explicit Lower Bound):**
Under the hypotheses of `overdetermined_left_nullvector_floor_mul`, whenever `0 < C₂` and
`c ⬝ᵥ Θ₁ ≠ 0`, we automatically have `0 < ‖c‖₁` and the strictly positive unconditional floor
`0 < |c ⬝ᵥ Θ₁| / (C₂ * ‖c‖₁) ≤ ‖δ‖₂²`! -/
theorem overdetermined_left_nullvector_floor_div {κ μ : Type*} [Fintype κ] [Fintype μ]
    (J : Matrix κ μ ℝ) (c Θ₁ Q : κ → ℝ) (δ : μ → ℝ) (C₂ : ℝ)
    (hnull : Jᵀ.mulVec c = 0)
    (heq : Θ₁ + J.mulVec δ + Q = 0)
    (hQ : ∀ i : κ, |Q i| ≤ C₂ * l2NormSq δ)
    (hC₂ : 0 < C₂) (hne : dotProduct c Θ₁ ≠ 0) :
    0 < |dotProduct c Θ₁| / (C₂ * l1Norm c) ∧
    |dotProduct c Θ₁| / (C₂ * l1Norm c) ≤ l2NormSq δ := by
  have hmul := overdetermined_left_nullvector_floor_mul J c Θ₁ Q δ C₂ hnull heq hQ
  have hl1_nonneg : 0 ≤ l1Norm c := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hl1_pos : 0 < l1Norm c := by
    by_contra hle
    push Not at hle
    have hl1_zero : l1Norm c = 0 := le_antisymm hle hl1_nonneg
    have hci : ∀ i : κ, c i = 0 := fun i => by
      have h0 : |c i| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (c j))).mp hl1_zero i (Finset.mem_univ i)
      exact abs_eq_zero.mp h0
    apply hne
    unfold dotProduct
    exact Finset.sum_eq_zero fun i _ => by simp [hci i]
  have hden_pos : 0 < C₂ * l1Norm c := mul_pos hC₂ hl1_pos
  constructor
  · exact div_pos (abs_pos.mpr hne) hden_pos
  · exact (div_le_iff₀ hden_pos).2 (by linarith)

/-- **Campaign 9 Theorem B3 — Automatic Left-Nullvector Existence Whenever `K > m` (e.g. `K = 12 > 11`):**
For ANY `K × m` real matrix `J` with `m < K`, there exists a nonzero left nullvector
`c : Fin K → ℝ` (`c ≠ 0`) satisfying `Jᵀ *ᵥ c = 0`! -/
theorem exists_left_nullvector_of_gt {K m : ℕ} (hgt : m < K) (J : Matrix (Fin K) (Fin m) ℝ) :
    ∃ c : Fin K → ℝ, c ≠ 0 ∧ Jᵀ.mulVec c = 0 := by
  let L : (Fin K → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.mulVecLin Jᵀ
  have hrank : Module.finrank ℝ (LinearMap.ker L) + Module.finrank ℝ (LinearMap.range L) = K := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [Module.finrank_fin_fun] at h
    omega
  have hrle : Module.finrank ℝ (LinearMap.range L) ≤ m := by
    have h := Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_fin_fun] at h
    exact h
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨c, hc_ne, LinearMap.mem_ker.mp hc_mem⟩

/-- **Campaign 9 Theorem B3 — Multi-Cover Eigenspace Factorization & Uniform-in-`k` `S₂` Floor:**
On ANY `k`-fold cover `T_{mk}` (`δ : Fin m × Fin k → ℝ`) where the linearized phase response
factors through the `m`-dimensional eigenspace sums `S(δ)_a = ∑_b δ_{a,b}`, ANY left nullvector
`c ∈ ker(Jᵀ)` annihilates the ENTIRE `mk`-dimensional linearized perturbation simultaneously
for ALL `k ≥ 1`, and for `k`-scaled holonomy `k • Θ₁ + L(δ) + Q = 0` with `|Q_r| ≤ C₂ ‖δ‖₂²`,
yields the uniform-in-`k` normalized `S₂` floor:
`(1 / (m * k)) ‖δ‖₂² ≥ |c ⬝ᵥ Θ₁| / (m * C₂ * ‖c‖₁)`! -/
theorem eigenspace_factorization_overdetermined {K m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (J : Matrix (Fin K) (Fin m) ℝ) (c Θ₁ Q : Fin K → ℝ) (δ : Fin m × Fin k → ℝ) (C₂ : ℝ)
    (hnull : Jᵀ.mulVec c = 0)
    (heq : (k : ℝ) • Θ₁ + J.mulVec (fun a : Fin m => ∑ b : Fin k, δ (a, b)) + Q = 0)
    (hQ : ∀ r : Fin K, |Q r| ≤ C₂ * l2NormSq δ)
    (hC₂ : 0 < C₂) (hne : dotProduct c Θ₁ ≠ 0) :
    |dotProduct c Θ₁| / ((m : ℝ) * C₂ * l1Norm c) ≤ l2NormSq δ / ((m : ℝ) * (k : ℝ)) := by
  -- Define the lifted K × (m × k) Jacobian J_lift r (a, b) = J r a
  let Jlift : Matrix (Fin K) (Fin m × Fin k) ℝ := fun r p => J r p.1
  have hnull_lift : Jliftᵀ.mulVec c = 0 := funext fun ⟨a, _⟩ => congrFun hnull a
  have hmul_eq : Jlift.mulVec δ = J.mulVec (fun a : Fin m => ∑ b : Fin k, δ (a, b)) := by
    ext r
    simp only [Jlift, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
  have heq_lift : (k : ℝ) • Θ₁ + Jlift.mulVec δ + Q = 0 := by
    rw [hmul_eq]; exact heq
  have hdot_scale : dotProduct c ((k : ℝ) • Θ₁) = (k : ℝ) * dotProduct c Θ₁ :=
    dotProduct_smul (k : ℝ) c Θ₁
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hne_k : dotProduct c ((k : ℝ) • Θ₁) ≠ 0 := by
    rw [hdot_scale]; exact mul_ne_zero (ne_of_gt hk_pos) hne
  have hfloor := (overdetermined_left_nullvector_floor_div Jlift c ((k : ℝ) • Θ₁) Q δ C₂
    hnull_lift heq_lift hQ hC₂ hne_k).2
  rw [hdot_scale, abs_mul, abs_of_pos hk_pos] at hfloor
  have hl1_pos : 0 < l1Norm c := by
    have hl1_nn : 0 ≤ l1Norm c := Finset.sum_nonneg fun i _ => abs_nonneg _
    by_contra hle; push Not at hle
    have h0 : l1Norm c = 0 := le_antisymm hle hl1_nn
    apply hne
    unfold dotProduct
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : |c i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (c j))).mp h0 i (Finset.mem_univ i)
    simp [abs_eq_zero.mp hi]
  have h1 : (k : ℝ) * |dotProduct c Θ₁| ≤ C₂ * l1Norm c * l2NormSq δ := by
    have := (div_le_iff₀ (mul_pos hC₂ hl1_pos)).1 hfloor
    linarith
  rw [div_le_div_iff₀ (mul_pos (mul_pos hm_pos hC₂) hl1_pos) (mul_pos hm_pos hk_pos)]
  nlinarith

end FurstenbergMultiParam

end ArchitectureOfWalls.Wave2
