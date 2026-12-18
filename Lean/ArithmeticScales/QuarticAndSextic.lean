import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Smooth Plane Quartics and Sextics: Radical-Saving Parametrizations

This module formalizes the unconditional algebraic core of Sections 43--49 of
*Making Scale an Arithmetic Coordinate: Moving Lattices, Radical Savings, and Forced Operations*:
- The plane geometric Galois root-order classification `(d, m) ∈ {(4, 2), (4, 4), (6, 2)}`
  (Corollary 43.3).
- The critical-root radical saving endpoint identity (Theorem 44.1).
- The smooth plane quartic parametrization `x^4 + y^4 - z^4 = w^4` from the elliptic pencil
  `E_t : t X^3 - Y^3 + (t^3 X - Y) V^2 = 0` and its Weierstrass models (Section 45, Eqs. (75)--(78)).
- The exact specialization at `t = 2`, short Weierstrass discriminant `-449452800 ≠ 0`,
  `2P = (313/4, -275/8)` with non-integral short abscissa `57/4 ∉ ℤ` (Lemma 45.1),
  and the explicit addition example `P, 2P, P + 2P` (Example 46.2).
- The smooth plane sextic parametrization `x^6 + y^6 - z^6 = w^2` from the diagonal cubic pencil
  `2 t x^3 + (t^2 - 1) y^3 + (t^2 + 1) z^3 = 0` and the exact tangent-step identities on
  any diagonal cubic (Section 48, Eq. (83)).
-/

namespace ArithmeticScales

/-- **Corollary 43.3 (Plane Galois root-order classification).**
For smooth plane boundaries of degree `d > 3`, a nontrivial geometric Galois power cover of
order `m ≥ 2` satisfies `m ∣ d` and `m * (d - 3) ≤ d` if and only if
`(d, m) ∈ {(4, 2), (4, 4), (6, 2)}`. -/
theorem plane_galois_root_orders_classification (d m : ℕ) (hd : 3 < d) (hm : 2 ≤ m) :
    (m ∣ d ∧ m * (d - 3) ≤ d) ↔
      (d = 4 ∧ m = 2) ∨ (d = 4 ∧ m = 4) ∨ (d = 6 ∧ m = 2) := by
  constructor
  · rintro ⟨hdiv, hineq⟩
    have h2 : 2 * (d - 3) ≤ d := le_trans (Nat.mul_le_mul_right (d - 3) hm) hineq
    have hd_le : d ≤ 6 := by omega
    have hm_le : m ≤ d := Nat.le_of_dvd (by omega) hdiv
    interval_cases d
    · -- d = 4
      interval_cases m <;> simp_all
    · -- d = 5
      interval_cases m <;> simp_all
    · -- d = 6
      interval_cases m <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **Theorem 44.1 (Critical-root radical saving endpoint).**
When `m * c = d` (`m > 0`), the elementary upper bound `r ≤ w` and `m * w ≤ d * h + C`
together with the Vojta lower bound `c * h - ε ≤ r` squeeze the logarithmic radical `r`
within `max ε (C / m)` of `c * h`. -/
theorem critical_root_saving_endpoint {d n m : ℕ} {h r w ε C : ℝ}
    (hm : (0 : ℝ) < m)
    (hcrit : (m : ℝ) * ((d : ℝ) - n - 1) = d)
    (hlow : ((d : ℝ) - n - 1) * h - ε ≤ r)
    (hmid : r ≤ w)
    (hup : (m : ℝ) * w ≤ (d : ℝ) * h + C) :
    |r - ((d : ℝ) - n - 1) * h| ≤ max ε (C / m) := by
  have hw_le : w ≤ ((d : ℝ) - n - 1) * h + C / m := by
    have h1 : (m : ℝ) * w ≤ (m : ℝ) * (((d : ℝ) - n - 1) * h + C / m) := by
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm
      calc
        (m : ℝ) * w ≤ (d : ℝ) * h + C := hup
        _ = (m : ℝ) * ((d : ℝ) - n - 1) * h + C := by rw [hcrit]
        _ = (m : ℝ) * (((d : ℝ) - n - 1) * h + C / m) := by field_simp [hm_ne]
    exact le_of_mul_le_mul_left h1 hm
  rw [abs_le]
  constructor
  · have : -max ε (C / m) ≤ -ε := by linarith [le_max_left ε (C / m)]
    linarith
  · have : C / m ≤ max ε (C / m) := le_max_right ε (C / m)
    linarith

/-- **Section 45, Eqs. (75)--(77) (Quartic elliptic-pencil parametrization).**
Every point `(X, Y, V)` on the plane cubic `E_t : t X^3 - Y^3 + (t^3 X - Y) V^2 = 0`
maps via `(x, y, z, w) = (X + t V, Y - V, X - t V, Y + V)` to a solution of
`x^4 + y^4 - z^4 = w^4` obeying the parameter relation `x - z = t * (w - y)`. -/
theorem quartic_pencil_parametrization {R : Type*} [CommRing R]
    (t X Y V : R) (hE : t * X ^ 3 - Y ^ 3 + (t ^ 3 * X - Y) * V ^ 2 = 0) :
    let x := X + t * V
    let y := Y - V
    let z := X - t * V
    let w := Y + V
    x ^ 4 + y ^ 4 - z ^ 4 = w ^ 4 ∧ x - z = t * (w - y) := by
  dsimp only
  constructor
  · have hdiff :
        (X + t * V) ^ 4 + (Y - V) ^ 4 - (X - t * V) ^ 4 - (Y + V) ^ 4 =
          8 * V * (t * X ^ 3 - Y ^ 3 + (t ^ 3 * X - Y) * V ^ 2) := by ring
    rw [hE, mul_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  · ring

/-- **Section 45, Eq. (78) (Weierstrass model of the quartic pencil).**
With `Z = t^3 X - Y ≠ 0`, `A = t^9 - t`, `U = A X / Z`, and `B = A V / Z`, the cubic
`t X^3 - Y^3 + (t^3 X - Y) V^2 = 0` implies the Weierstrass equation
`B^2 = U^3 - 3 t^6 U^2 + 3 t^3 A U - A^2`. -/
theorem quartic_weierstrass_model {K : Type*} [Field K]
    (t X Y V : K)
    (hZ : t ^ 3 * X - Y ≠ 0)
    (hE : t * X ^ 3 - Y ^ 3 + (t ^ 3 * X - Y) * V ^ 2 = 0) :
    let Z := t ^ 3 * X - Y
    let A := t ^ 9 - t
    let U := A * X / Z
    let B := A * V / Z
    B ^ 2 = U ^ 3 - 3 * t ^ 6 * U ^ 2 + 3 * t ^ 3 * A * U - A ^ 2 := by
  dsimp only
  set Z : K := t ^ 3 * X - Y with hZdef
  have hY : Y = t ^ 3 * X - Z := by
    rw [hZdef]
    ring
  have hVZ : V ^ 2 * Z = (t ^ 9 - t) * X ^ 3 - 3 * t ^ 6 * X ^ 2 * Z + 3 * t ^ 3 * X * Z ^ 2 - Z ^ 3 := by
    have h1 : t * X ^ 3 - (t ^ 3 * X - Z) ^ 3 + Z * V ^ 2 = 0 := by
      rw [← hY]
      exact hE
    linear_combination h1
  have hZ' : Z ≠ 0 := hZ
  field_simp [hZ']
  have h2 : (t ^ 9 - t) ^ 2 * (V ^ 2 * Z) =
      (t ^ 9 - t) ^ 2 * ((t ^ 9 - t) * X ^ 3 - 3 * t ^ 6 * X ^ 2 * Z + 3 * t ^ 3 * X * Z ^ 2 - Z ^ 3) :=
    congrArg ((t ^ 9 - t) ^ 2 * ·) hVZ
  linear_combination h2

/-- **Section 49 (Short Weierstrass reduction and nonconstant `j`-invariant).**
Translating `U = U' + t^6` reduces the quartic Weierstrass cubic to
`U'^3 - 3 t^4 U' - t^2 (t^8 + 1)`, with discriminant `-16 t^6 (t^8 - 1)^2` (up to factor `27`). -/
theorem quartic_short_weierstrass_shift {R : Type*} [CommRing R] (t U' : R) :
    let A := t ^ 9 - t
    let U := U' + t ^ 6
    U ^ 3 - 3 * t ^ 6 * U ^ 2 + 3 * t ^ 3 * A * U - A ^ 2 =
      U' ^ 3 - 3 * t ^ 4 * U' - t ^ 2 * (t ^ 8 + 1) := by
  dsimp only
  ring

/-- **Lemma 45.1 (Smooth specialization at `t = 2` and non-integral abscissa of `2P`).**
At `t = 2`, the Weierstrass equation is `B^2 = U^3 - 192 U^2 + 12240 U - 260100`, the point
`P = (85, 85)` lies on the curve, shifting `U = U' + 64` gives the short integral model
`B^2 = U'^3 - 48 U' - 1028` with nonzero discriminant `-449452800`, and `2P = (313/4, -275/8)`
has short abscissa `57/4 ∉ ℤ`. -/
theorem quartic_t2_base_point_and_double :
    let a : ℚ := -192
    let b : ℚ := 12240
    let c : ℚ := -260100
    let U : ℚ := 85
    let B : ℚ := 85
    let lam : ℚ := (3 * U ^ 2 + 2 * a * U + b) / (2 * B)
    let U2 : ℚ := lam ^ 2 - a - 2 * U
    let B2 : ℚ := lam * (U - U2) - B
    B ^ 2 = U ^ 3 + a * U ^ 2 + b * U + c ∧
    lam = 15 / 2 ∧
    U2 = 313 / 4 ∧
    B2 = -275 / 8 ∧
    B2 ^ 2 = (U2 - 64) ^ 3 - 48 * (U2 - 64) - 1028 ∧
    (-16 : ℤ) * (4 * (-48) ^ 3 + 27 * (-1028) ^ 2) = -449452800 ∧
    ∀ k : ℤ, (k : ℚ) ≠ U2 - 64 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro k hk
  have h1 : (k : ℚ) = 57 / 4 := by
    linarith [hk]
  have h2 : (4 * k : ℤ) = 57 := by
    have hq : ((4 * k : ℤ) : ℚ) = (57 : ℚ) := by
      push_cast
      linarith [h1]
    exact_mod_cast hq
  omega

/-- **Example 46.2 (Exact elliptic addition `P + 2P` with erased fourth roots).**
At `t = 2`, the three primitive triples `[3 : 1 : -1]` (`w = 3`), `[76 : 1203 : 1176]` (`w = 653`),
and `[-2061283 : 1584749 : 2219449]` (`w = -555617`) all lie on `x^4 + y^4 - z^4 = w^4`
and satisfy the linear parameter relation `x - z = 2 (w - y)`. -/
theorem quartic_t2_addition_example :
    ((3 : ℤ) ^ 4 + 1 ^ 4 - (-1) ^ 4 = 3 ^ 4 ∧ (3 : ℤ) - (-1) = 2 * (3 - 1)) ∧
    ((76 : ℤ) ^ 4 + 1203 ^ 4 - 1176 ^ 4 = 653 ^ 4 ∧ (76 : ℤ) - 1176 = 2 * (653 - 1203)) ∧
    ((-2061283 : ℤ) ^ 4 + 1584749 ^ 4 - 2219449 ^ 4 = (-555617) ^ 4 ∧
      (-2061283 : ℤ) - 2219449 = 2 * (-555617 - 1584749)) := by
  norm_num

/-- **Section 48, Eq. (83) (Sextic double-plane parametrization).**
Every point `(x, y, z)` on the diagonal cubic `2 t x^3 + (t^2 - 1) y^3 + (t^2 + 1) z^3 = 0`
yields `w = x^3 + t (y^3 + z^3)` satisfying `w^2 = x^6 + y^6 - z^6`. -/
theorem sextic_diagonal_cubic_parametrization {R : Type*} [CommRing R]
    (t x y z : R) (hC : 2 * t * x ^ 3 + (t ^ 2 - 1) * y ^ 3 + (t ^ 2 + 1) * z ^ 3 = 0) :
    (x ^ 3 + t * (y ^ 3 + z ^ 3)) ^ 2 = x ^ 6 + y ^ 6 - z ^ 6 := by
  have hdiff :
      (x ^ 3 + t * (y ^ 3 + z ^ 3)) ^ 2 - (x ^ 6 + y ^ 6 - z ^ 6) =
        (y ^ 3 + z ^ 3) * (2 * t * x ^ 3 + (t ^ 2 - 1) * y ^ 3 + (t ^ 2 + 1) * z ^ 3) := by
    ring
  rw [hC, mul_zero] at hdiff
  exact sub_eq_zero.mp hdiff

/-- **Section 48 (Base-change section on the sextic pencil).**
After the base change `t = (1 - s^3) / (1 + s^3)` (`1 + s^3 ≠ 0`), the rational section
`P = [s : 1 : s]` lies on the diagonal cubic `2 t x^3 + (t^2 - 1) y^3 + (t^2 + 1) z^3 = 0`. -/
theorem sextic_base_change_section {K : Type*} [Field K] (s : K) (hs : 1 + s ^ 3 ≠ 0) :
    let t := (1 - s ^ 3) / (1 + s ^ 3)
    2 * t * s ^ 3 + (t ^ 2 - 1) * 1 ^ 3 + (t ^ 2 + 1) * s ^ 3 = 0 := by
  dsimp only
  field_simp [hs]
  ring

/-- **Section 48 (Residual tangent step on a diagonal cubic: tangent equation).**
For any diagonal cubic `A x^3 + B y^3 + C z^3 = 0` with `(U, V, W) = (A x^3, B y^3, C z^3)`,
the residual point `(x', y', z') = (x (V - W), y (W - U), z (U - V))` lies on the tangent
line `A x^2 x' + B y^2 y' + C z^2 z' = 0`. -/
theorem diagonal_cubic_tangent_step_on_tangent {R : Type*} [CommRing R]
    (A B C x y z : R) :
    let U := A * x ^ 3
    let V := B * y ^ 3
    let W := C * z ^ 3
    let x' := x * (V - W)
    let y' := y * (W - U)
    let z' := z * (U - V)
    A * x ^ 2 * x' + B * y ^ 2 * y' + C * z ^ 2 * z' = 0 := by
  dsimp only
  ring

/-- **Section 48 (Residual tangent step on a diagonal cubic: cubic equation).**
If `A x^3 + B y^3 + C z^3 = 0`, then the residual tangent point
`(x', y', z') = (x (V - W), y (W - U), z (U - V))` again lies on `A x'^3 + B y'^3 + C z'^3 = 0`. -/
theorem diagonal_cubic_tangent_step_on_cubic {R : Type*} [CommRing R]
    (A B C x y z : R) (hC : A * x ^ 3 + B * y ^ 3 + C * z ^ 3 = 0) :
    let U := A * x ^ 3
    let V := B * y ^ 3
    let W := C * z ^ 3
    let x' := x * (V - W)
    let y' := y * (W - U)
    let z' := z * (U - V)
    A * x' ^ 3 + B * y' ^ 3 + C * z' ^ 3 = 0 := by
  dsimp only
  set U := A * x ^ 3
  set V := B * y ^ 3
  set W := C * z ^ 3
  have hsum : U + V + W = 0 := hC
  have hid :
      A * (x * (V - W)) ^ 3 + B * (y * (W - U)) ^ 3 + C * (z * (U - V)) ^ 3 =
        U * (V - W) ^ 3 + V * (W - U) ^ 3 + W * (U - V) ^ 3 := by
    simp only [U, V, W]
    ring
  rw [hid]
  have hfact :
      U * (V - W) ^ 3 + V * (W - U) ^ 3 + W * (U - V) ^ 3 =
        (U + V + W) * (U - V) * (V - W) * (W - U) := by
    ring
  rw [hfact, hsum]
  ring

end ArithmeticScales
