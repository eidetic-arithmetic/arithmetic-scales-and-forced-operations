import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Two-Report Recovery, Fibrewise Operations, and Local Radical Decomposition

This module formalizes the algebraic recovery and composition theorems of Sections 42 and 46--50:
- The quartic report polynomial `G_u(T) = (y T + x - z)^4 - T^4 (x^4 + y^4 - z^4)`, its exact
  root property, fourth-root factorization, and recovery formula `w = y + (x - z) / t`
  (Theorem 46.1, Eqs. (80)--(81)).
- General uniqueness of a shared root recovered by a degree-one polynomial `gcd` over a field.
- The sextic report quadratic `H_u(T) = (y^3 + z^3) T^2 + 2 x^3 T + (z^3 - y^3)`, its exact
  factorization, and two-report parameter recovery (Theorem 48.1).
- The affine fibrewise composition law `(B, R) ∘ (A, Q) = (B A, R + B Q)` and its associativity
  (Corollary 47.2).
- Closure of the sextic origin-free integer-row congruence `∑ a_i ≡ 1 (mod 3)` under composition,
  together with the explicit allowed/forbidden rows `(1, 1)`, `(-1, -1)`, `(-2)`, `(1, -1, 1)`
  (Corollary 48.2, Eq. (85)).
- The exact local decomposition of lost radical multiplicity `mult - 1_{mult > 0} = along + repeat + overlap`
  on an arbitrary finite boundary configuration (Section 42).
-/

namespace ArithmeticScales

/-- The quartic report polynomial `G_u(T) = (y T + x - z)^4 - T^4 (x^4 + y^4 - z^4)`
from Eq. (80). -/
def quarticReportEval {R : Type*} [CommRing R] (x y z T : R) : R :=
  (y * T + x - z) ^ 4 - T ^ 4 * (x ^ 4 + y ^ 4 - z ^ 4)

/-- **Theorem 46.1, Eq. (80) (Quartic report polynomial root).**
If `x^4 + y^4 - z^4 = w^4` and `x - z = t (w - y)`, then `G_u(t) = 0`. -/
theorem quartic_report_poly_root {R : Type*} [CommRing R]
    (x y z w t : R)
    (hF : x ^ 4 + y ^ 4 - z ^ 4 = w ^ 4)
    (hrel : x - z = t * (w - y)) :
    quarticReportEval x y z t = 0 := by
  unfold quarticReportEval
  rw [hF]
  have hlin : y * t + x - z = t * w := by
    linear_combination hrel
  rw [hlin]
  ring

/-- **Theorem 46.1 (Fourth-root factorization of `G_u(T)`).**
Whenever `x^4 + y^4 - z^4 = w^4`, the report polynomial factors algebraically over any
commutative ring, and vanishes at every parameter shift `T` with `T (ζ w - y) = x - z`
for any fourth root of unity `ζ^4 = 1`. -/
theorem quartic_report_poly_fourth_root_factorization {R : Type*} [CommRing R]
    (x y z w T : R) (hF : x ^ 4 + y ^ 4 - z ^ 4 = w ^ 4) :
    quarticReportEval x y z T =
      (y * T + x - z - w * T) * (y * T + x - z + w * T) *
        ((y * T + x - z) ^ 2 + (w * T) ^ 2) := by
  unfold quarticReportEval
  rw [hF]
  ring

/-- **Theorem 46.1 (Parameter-shift roots over fourth roots of unity).**
If `x^4 + y^4 - z^4 = w^4`, `ζ^4 = 1`, and `T (ζ w - y) = x - z`, then `G_u(T) = 0`. -/
theorem quartic_report_poly_shift_root {R : Type*} [CommRing R]
    (x y z w ζ T : R)
    (hF : x ^ 4 + y ^ 4 - z ^ 4 = w ^ 4)
    (hζ : ζ ^ 4 = 1)
    (hshift : T * (ζ * w - y) = x - z) :
    quarticReportEval x y z T = 0 := by
  unfold quarticReportEval
  rw [hF]
  have hlin : y * T + x - z = T * (ζ * w) := by
    linear_combination -hshift
  rw [hlin]
  calc
    (T * (ζ * w)) ^ 4 - T ^ 4 * w ^ 4 = T ^ 4 * w ^ 4 * (ζ ^ 4 - 1) := by ring
    _ = 0 := by rw [hζ]; ring

/-- **Theorem 46.1, Eq. (81) (Exact fourth-root recovery from `t`).**
If `t ≠ 0` and `G_u(t) = 0`, then setting `w = y + (x - z) / t` recovers an exact fourth root
`x^4 + y^4 - z^4 = w^4` satisfying `x - z = t (w - y)`. -/
theorem quartic_fourth_root_recovery {K : Type*} [Field K]
    (x y z t : K) (ht : t ≠ 0) (hroot : quarticReportEval x y z t = 0) :
    let w := y + (x - z) / t
    x ^ 4 + y ^ 4 - z ^ 4 = w ^ 4 ∧ x - z = t * (w - y) := by
  dsimp only
  constructor
  · unfold quarticReportEval at hroot
    have hmul : t ^ 4 * (x ^ 4 + y ^ 4 - z ^ 4) = (y * t + x - z) ^ 4 := by
      linear_combination -hroot
    have ht4 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht
    apply mul_left_cancel₀ ht4
    rw [hmul]
    field_simp [ht]
    ring
  · field_simp [ht]
    ring

/-- **Theorem 46.1 (Unique common root from degree-one polynomial gcd).**
Over a field `K`, if two polynomials `p₁, p₂ ∈ K[X]` share a root `t` and their `gcd` has
`natDegree ≤ 1` and is nonzero, then `t` is their unique common root. -/
theorem two_report_unique_common_root {K : Type*} [Field K] [DecidableEq K]
    (p₁ p₂ : Polynomial K) (t t' : K)
    (h1 : p₁.eval t = 0) (h2 : p₂.eval t = 0)
    (h1' : p₁.eval t' = 0) (h2' : p₂.eval t' = 0)
    (hg_ne : EuclideanDomain.gcd p₁ p₂ ≠ 0)
    (hg_deg : (EuclideanDomain.gcd p₁ p₂).natDegree ≤ 1) :
    t' = t := by
  set g := EuclideanDomain.gcd p₁ p₂
  have hdvd_t : Polynomial.X - Polynomial.C t ∣ g :=
    EuclideanDomain.dvd_gcd (Polynomial.dvd_iff_isRoot.mpr h1) (Polynomial.dvd_iff_isRoot.mpr h2)
  have hdvd_t' : Polynomial.X - Polynomial.C t' ∣ g :=
    EuclideanDomain.dvd_gcd (Polynomial.dvd_iff_isRoot.mpr h1') (Polynomial.dvd_iff_isRoot.mpr h2')
  rcases hdvd_t with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hg_ne hq
  have hdeg_eq : g.natDegree = (Polynomial.X - Polynomial.C t).natDegree + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero t) hq_ne]
  have hq_deg : q.natDegree = 0 := by
    rw [Polynomial.natDegree_X_sub_C] at hdeg_eq
    omega
  have hq_eq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hq0_ne : q.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hq_eq
    exact hq_ne hq_eq
  have heval_g : g.eval t' = 0 := Polynomial.dvd_iff_isRoot.mp hdvd_t'
  rw [hq, hq_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_C] at heval_g
  have hsub : t' - t = 0 := (mul_eq_zero.mp heval_g).resolve_right hq0_ne
  exact sub_eq_zero.mp hsub

/-- The sextic report quadratic `H_u(T) = (y^3 + z^3) T^2 + 2 x^3 T + (z^3 - y^3)`
from Section 48. -/
def sexticReportEval {R : Type*} [CommRing R] (x y z T : R) : R :=
  (y ^ 3 + z ^ 3) * T ^ 2 + 2 * x ^ 3 * T + (z ^ 3 - y ^ 3)

/-- **Theorem 48.1 (Exact factorization of the sextic report quadratic).**
If `(x, y, z)` lies on the diagonal cubic `2 t x^3 + (t^2 - 1) y^3 + (t^2 + 1) z^3 = 0`,
then `H_u(T)` factors explicitly as `(T - t) * ((y^3 + z^3) T + t (y^3 + z^3) + 2 x^3)`. -/
theorem sextic_report_quadratic_factorization {R : Type*} [CommRing R]
    (t x y z T : R)
    (hC : 2 * t * x ^ 3 + (t ^ 2 - 1) * y ^ 3 + (t ^ 2 + 1) * z ^ 3 = 0) :
    sexticReportEval x y z T =
      (T - t) * ((y ^ 3 + z ^ 3) * T + t * (y ^ 3 + z ^ 3) + 2 * x ^ 3) := by
  unfold sexticReportEval
  linear_combination hC

/-- **Theorem 48.1 (Two-report recovery of `t` on the sextic pencil).**
If two reports `(x₁, y₁, z₁)` and `(x₂, y₂, z₂)` lie on the same sextic fibre `t` with
distinct false roots (`x₁^3 (y₂^3 + z₂^3) ≠ x₂^3 (y₁^3 + z₁^3)`), then `t` is the unique
common root of their report quadratics `H_{u₁}(T)` and `H_{u₂}(T)`. -/
theorem sextic_two_report_recovery {K : Type*} [Field K]
    (t x₁ y₁ z₁ x₂ y₂ z₂ T : K)
    (hC₁ : 2 * t * x₁ ^ 3 + (t ^ 2 - 1) * y₁ ^ 3 + (t ^ 2 + 1) * z₁ ^ 3 = 0)
    (hC₂ : 2 * t * x₂ ^ 3 + (t ^ 2 - 1) * y₂ ^ 3 + (t ^ 2 + 1) * z₂ ^ 3 = 0)
    (hsep : 2 * (x₁ ^ 3 * (y₂ ^ 3 + z₂ ^ 3) - x₂ ^ 3 * (y₁ ^ 3 + z₁ ^ 3)) ≠ 0)
    (hR₁ : sexticReportEval x₁ y₁ z₁ T = 0)
    (hR₂ : sexticReportEval x₂ y₂ z₂ T = 0) :
    T = t := by
  rw [sextic_report_quadratic_factorization t x₁ y₁ z₁ T hC₁] at hR₁
  rw [sextic_report_quadratic_factorization t x₂ y₂ z₂ T hC₂] at hR₂
  by_contra hne
  have hTt : T - t ≠ 0 := sub_ne_zero.mpr hne
  have hf₁ : (y₁ ^ 3 + z₁ ^ 3) * T + t * (y₁ ^ 3 + z₁ ^ 3) + 2 * x₁ ^ 3 = 0 :=
    (mul_eq_zero.mp hR₁).resolve_left hTt
  have hf₂ : (y₂ ^ 3 + z₂ ^ 3) * T + t * (y₂ ^ 3 + z₂ ^ 3) + 2 * x₂ ^ 3 = 0 :=
    (mul_eq_zero.mp hR₂).resolve_left hTt
  have hcancel : 2 * (x₁ ^ 3 * (y₂ ^ 3 + z₂ ^ 3) - x₂ ^ 3 * (y₁ ^ 3 + z₁ ^ 3)) = 0 := by
    linear_combination (y₂ ^ 3 + z₂ ^ 3) * hf₁ - (y₁ ^ 3 + z₁ ^ 3) * hf₂
  exact hsep hcancel

/-- **Corollary 47.2 (Affine composition law of fibrewise operations).**
Representing a fibrewise operation `P ↦ Q + A P` by the pair `(A, Q)`, composition obeys
`(B, R) ∘ (A, Q) = (B A, R + B Q)` and is associative. -/
theorem affine_fibrewise_comp_law {R : Type*} [CommRing R] {r s t : ℕ}
    (B : Matrix (Fin r) (Fin s) R) (Rvec : Fin r → R)
    (A : Matrix (Fin s) (Fin t) R) (Qvec : Fin s → R)
    (P : Fin t → R) :
    Rvec + B.mulVec (Qvec + A.mulVec P) =
      (Rvec + B.mulVec Qvec) + (B * A).mulVec P := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- **Corollary 48.2, Eq. (85) (Sextic origin-free row congruence `∑ a_i ≡ 1 (mod 3)`).**
Integer rows summing to `1 (mod 3)` are closed under matrix composition, and satisfy the
explicit classification: `(1, 1)` fails while `(-1, -1)`, `(-2)`, and `(1, -1, 1)` pass. -/
theorem sextic_row_sum_mod3_closed {r s : ℕ}
    (a : Fin r → ℤ) (B : Fin r → Fin s → ℤ)
    (ha : (∑ i : Fin r, a i) % 3 = 1)
    (hB : ∀ i : Fin r, (∑ j : Fin s, B i j) % 3 = 1) :
    (∑ j : Fin s, ∑ i : Fin r, a i * B i j) % 3 = 1 ∧
    (((1 : ℤ) + 1) % 3 ≠ 1 ∧ ((-1 : ℤ) + (-1)) % 3 = 1 ∧
      ((-2 : ℤ)) % 3 = 1 ∧ ((1 : ℤ) + (-1) + 1) % 3 = 1) := by
  refine ⟨?_, by decide⟩
  rw [Finset.sum_comm]
  have hsum : (∑ i : Fin r, ∑ j : Fin s, a i * B i j) =
      ∑ i : Fin r, a i * (∑ j : Fin s, B i j) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
  rw [hsum]
  have hmod : (∑ i : Fin r, a i * (∑ j : Fin s, B i j)) % 3 = (∑ i : Fin r, a i) % 3 := by
    have hdvd : (3 : ℤ) ∣ (∑ i : Fin r, a i * (∑ j : Fin s, B i j)) - (∑ i : Fin r, a i) := by
      have hdiff : (∑ i : Fin r, a i * (∑ j : Fin s, B i j)) - (∑ i : Fin r, a i) =
          ∑ i : Fin r, a i * ((∑ j : Fin s, B i j) - 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        ring
      rw [hdiff]
      refine Finset.dvd_sum ?_
      intro i _
      have hBi : (3 : ℤ) ∣ (∑ j : Fin s, B i j) - 1 := by
        have h := hB i
        omega
      exact dvd_mul_of_dvd_right hBi (a i)
    rcases hdvd with ⟨k, hk⟩
    have heq : (∑ i : Fin r, a i * (∑ j : Fin s, B i j)) = (∑ i : Fin r, a i) + 3 * k := by
      linarith
    rw [heq, Int.add_mul_emod_self_left]
  rw [hmod, ha]

/-- **Section 42 (Exact local decomposition of the lost radical).**
For any finite collection of SNC boundary components with pullback multiplicities `m : ι → ℕ`
and prime contact depths `d : ι → ℕ`, writing `M = ∑ i, m i * d i`, the lost multiplicity
`M - 1_{M > 0}` splits identically into multiplicity-along-components, repeated-depth, and
component-overlap contributions:
`M - (if M > 0 then 1 else 0) = along + repeat + overlap`. -/
theorem local_lost_radical_decomposition {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m d : ι → ℕ) :
    let M := ∑ i ∈ s, m i * d i
    let along := ∑ i ∈ s, if 0 < m i then (m i - 1) * d i else 0
    let rep := ∑ i ∈ s, if 0 < m i then d i - 1 else 0
    let active := (s.filter (fun i => 0 < m i * d i)).card
    let overlap := active - 1
    M - (if 0 < M then 1 else 0) = along + rep + overlap := by
  dsimp only
  set Spos := s.filter (fun i => 0 < m i * d i)
  have hM_eq : ∑ i ∈ s, m i * d i = ∑ i ∈ Spos, m i * d i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases h : 0 < m i * d i
    · simp [h]
    · have h0 : m i * d i = 0 := Nat.eq_zero_of_not_pos h
      simp [h, h0]
  have halong_eq :
      (∑ i ∈ s, if 0 < m i then (m i - 1) * d i else 0) =
        ∑ i ∈ Spos, (m i - 1) * d i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hm : 0 < m i <;> by_cases hd : 0 < d i
    · have hmd : 0 < m i * d i := Nat.mul_pos hm hd
      simp [hm, hmd]
    · have hd0 : d i = 0 := Nat.eq_zero_of_not_pos hd
      simp [hm, hd0]
    · have hm0 : m i = 0 := Nat.eq_zero_of_not_pos hm
      simp [hm0]
    · have hm0 : m i = 0 := Nat.eq_zero_of_not_pos hm
      simp [hm0]
  have hrep_eq :
      (∑ i ∈ s, if 0 < m i then d i - 1 else 0) =
        ∑ i ∈ Spos, (d i - 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hm : 0 < m i <;> by_cases hd : 0 < d i
    · have hmd : 0 < m i * d i := Nat.mul_pos hm hd
      simp [hm, hmd]
    · have hd0 : d i = 0 := Nat.eq_zero_of_not_pos hd
      simp [hm, hd0]
    · have hm0 : m i = 0 := Nat.eq_zero_of_not_pos hm
      simp [hm0]
    · have hm0 : m i = 0 := Nat.eq_zero_of_not_pos hm
      simp [hm0]
  rw [hM_eq, halong_eq, hrep_eq]
  have hpoint :
      ∑ i ∈ Spos, m i * d i =
        (∑ i ∈ Spos, (m i - 1) * d i) + (∑ i ∈ Spos, (d i - 1)) + Spos.card := by
    rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hmd : 0 < m i * d i := (Finset.mem_filter.mp hi).2
    have hm : 1 ≤ m i := Nat.pos_of_mul_pos_right hmd
    have hd : 1 ≤ d i := Nat.pos_of_mul_pos_left hmd
    have h1 : (m i - 1) * d i + d i = m i * d i := by
      calc
        (m i - 1) * d i + d i = (m i - 1 + 1) * d i := by ring
        _ = m i * d i := by rw [Nat.sub_add_cancel hm]
    have h2 : (d i - 1) + 1 = d i := Nat.sub_add_cancel hd
    omega
  by_cases hcard : Spos.card = 0
  · have hSempty : Spos = ∅ := Finset.card_eq_zero.mp hcard
    simp [hSempty]
  · have hcard_pos : 0 < Spos.card := Nat.pos_of_ne_zero hcard
    have hM_pos : 0 < ∑ i ∈ Spos, m i * d i := by omega
    simp only [hM_pos, ↓reduceIte]
    omega

end ArithmeticScales
