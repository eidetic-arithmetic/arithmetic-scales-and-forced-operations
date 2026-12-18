import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Single-Linear-Equation Congruence Descent and Smooth Hypersurface Bounds

This module formalizes the unconditional algebraic and arithmetic cores of Sections 27--38:
- Multivariate polynomial Taylor congruence modulo `q^2` for arbitrary `F ∈ ℤ[X_0, ..., X_{b-1}]`
  and the single-linear-equation half-depth congruence reduction (Lemma 27.1, Eqs. (44)--(45)).
- Lift independence and unit-pivot equivalence of the half-depth tangent lattice `Λ_p`
  via Euler's homogeneous identity (Lemma 27.1).
- Half-depth unique rational reconstruction and rank-one minor exclusion when `2 X^2 < q`
  (Proposition 30.1).
- The exact budget identity `2 A = B + P + P_o` (Eq. (49)) and extreme-branch rank exclusion
  (Theorem 28.1).
- The osculating-line finite-difference moment vanishing and nonvanishing identities
  `∑_{i=0}^j (-1)^i C(j, i) (x + i)^ℓ = 0` (`ℓ < j`) and `(-1)^j j!` (`ℓ = j`)
  (Theorem 29.1, Eq. (53)).
- The third-block Hessian bilinear defect identity on `g(t) = t^4 + t^2` (Section 31).
- The positive mixed degree cost inequality `k - (n + 1) ⌊k / d⌋ ≥ 1` for `d ≥ n + 2`, `k ≥ 1`
  (Section 38).
-/

namespace ArithmeticScales

/-- **Lemma 27.1 (Multivariate polynomial Taylor congruence modulo `q^2`).**
For every multivariate polynomial `F ∈ ℤ[X_0, ..., X_{b-1}]`, base point `a`, perturbation `w`,
and modulus `q`,
`F(a + q w) ≡ F(a) + q (∇F(a) · w) (mod q^2)`. -/
theorem mvPolynomial_taylor_mod_sq {b : ℕ} (F : MvPolynomial (Fin b) ℤ)
    (a w : Fin b → ℤ) (q : ℤ) :
    q ^ 2 ∣
      MvPolynomial.eval (fun j => a j + q * w j) F -
        (MvPolynomial.eval a F +
          q * ∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j F) * w j) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp
  | add p r hp hr =>
    have hsum :
        (∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j (p + r)) * w j) =
          (∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j p) * w j) +
          (∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j r) * w j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp [map_add, add_mul]
    have hrew :
        MvPolynomial.eval (fun j => a j + q * w j) (p + r) -
          (MvPolynomial.eval a (p + r) +
            q * ∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j (p + r)) * w j) =
        (MvPolynomial.eval (fun j => a j + q * w j) p -
          (MvPolynomial.eval a p +
            q * ∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j p) * w j)) +
        (MvPolynomial.eval (fun j => a j + q * w j) r -
          (MvPolynomial.eval a r +
            q * ∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j r) * w j)) := by
      rw [map_add, map_add, hsum]
      ring
    rw [hrew]
    exact dvd_add hp hr
  | mul_X p i hp =>
    rcases hp with ⟨K, hK⟩
    have hp_eval :
        MvPolynomial.eval (fun j => a j + q * w j) p =
          MvPolynomial.eval a p +
            q * (∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j p) * w j) +
            q ^ 2 * K := by
      linarith
    have hderiv :
        (∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * w j) =
          a i * (∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j p) * w j) +
          MvPolynomial.eval a p * w i := by
      have hterm :
          ∀ j : Fin b,
            MvPolynomial.eval a (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * w j =
              a i * (MvPolynomial.eval a (MvPolynomial.pderiv j p) * w j) +
              (if j = i then MvPolynomial.eval a p * w i else 0) := by
        intro j
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
        by_cases hji : j = i
        · subst hji
          simp [Pi.single_eq_same]
          ring
        · simp [Pi.single_eq_of_ne hji, hji]
          ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Finset.sum_ite_eq']
    refine ⟨K * a i +
      (∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j p) * w j) * w i +
      q * K * w i, ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, hp_eval, hderiv]
    ring

/-- **Lemma 27.1, Eq. (45) (Single-linear-equation congruence check from half-depth data).**
Suppose `q = p^k`, `m = p^(r - k)` with `q * m ∣ q^2` (i.e. `2k ≥ r`), and `F` is homogeneous
of degree `d ≥ 1` with `F(a) = q * f₀`. For any `z = t • a + q • w`:
1. The linear congruence `m ∣ (t * f₀ + ∇F(a) · w)` implies `(q * m) ∣ F(z)`.
2. Whenever `t` is coprime to `m` (unit pivot), `(q * m) ∣ F(z)` is **equivalent** to the
   single linear congruence `m ∣ (t * f₀ + ∇F(a) · w)`. -/
theorem half_depth_single_linear_congruence {b d : ℕ} (hd : 1 ≤ d)
    (F : MvPolynomial (Fin b) ℤ)
    (hHom : F.IsHomogeneous d)
    (a w : Fin b → ℤ) (q m t f₀ : ℤ)
    (hq_ne : q ≠ 0)
    (h2k : q * m ∣ q ^ 2)
    (hFa : MvPolynomial.eval a F = q * f₀) :
    let grad_dot := ∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j F) * w j
    let z := fun j => t * a j + q * w j
    (m ∣ t * f₀ + grad_dot → q * m ∣ MvPolynomial.eval z F) ∧
    (IsCoprime t m → (q * m ∣ MvPolynomial.eval z F ↔ m ∣ t * f₀ + grad_dot)) := by
  dsimp only
  have htaylor := mvPolynomial_taylor_mod_sq F (fun j => t * a j) w q
  have htaylor' :
      q * m ∣
        MvPolynomial.eval (fun j => t * a j + q * w j) F -
          (MvPolynomial.eval (fun j => t * a j) F +
            q * ∑ j : Fin b, MvPolynomial.eval (fun j => t * a j) (MvPolynomial.pderiv j F) * w j) :=
    dvd_trans h2k htaylor
  have heval_scale : MvPolynomial.eval (fun j => t * a j) F = t ^ d * MvPolynomial.eval a F := by
    change MvPolynomial.eval (t • a) F = t ^ d * MvPolynomial.eval a F
    exact hHom.eval_smul t a
  have hpderiv_scale :
      ∀ j : Fin b,
        MvPolynomial.eval (fun i => t * a i) (MvPolynomial.pderiv j F) =
          t ^ (d - 1) * MvPolynomial.eval a (MvPolynomial.pderiv j F) := by
    intro j
    have hHom' : (MvPolynomial.pderiv j F).IsHomogeneous (d - 1) :=
      hHom.pderiv
    change MvPolynomial.eval (t • a) (MvPolynomial.pderiv j F) =
      t ^ (d - 1) * MvPolynomial.eval a (MvPolynomial.pderiv j F)
    exact hHom'.eval_smul t a
  have hlin_eq :
      MvPolynomial.eval (fun j => t * a j) F +
        q * ∑ j : Fin b, MvPolynomial.eval (fun j => t * a j) (MvPolynomial.pderiv j F) * w j =
        q * (t ^ (d - 1) * (t * f₀ +
          ∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j F) * w j)) := by
    rw [heval_scale, hFa]
    simp_rw [hpderiv_scale]
    have hsum :
        (∑ j : Fin b, t ^ (d - 1) * MvPolynomial.eval a (MvPolynomial.pderiv j F) * w j) =
          t ^ (d - 1) * (∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j F) * w j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    rw [hsum]
    have hpow : t ^ d = t ^ (d - 1) * t := by
      cases d with
      | zero => omega
      | succ d' => simp [pow_succ]
    rw [hpow]
    ring
  rw [hlin_eq] at htaylor'
  have hiff_prod :
      q * m ∣ MvPolynomial.eval (fun j => t * a j + q * w j) F ↔
        m ∣ t ^ (d - 1) * (t * f₀ +
          ∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j F) * w j) := by
    have h1 :
        q * m ∣ MvPolynomial.eval (fun j => t * a j + q * w j) F ↔
          q * m ∣ q * (t ^ (d - 1) * (t * f₀ +
            ∑ j : Fin b, MvPolynomial.eval a (MvPolynomial.pderiv j F) * w j)) :=
      ⟨fun hF => by
          have hsub := dvd_sub hF htaylor'
          simpa using hsub,
       fun hL => by
          have hadd := dvd_add htaylor' hL
          simpa using hadd⟩
    rw [h1]
    exact mul_dvd_mul_iff_left hq_ne
  constructor
  · intro hlin
    exact hiff_prod.mpr (dvd_mul_of_dvd_right hlin _)
  · intro hcop
    rw [hiff_prod]
    constructor
    · intro hprod
      exact hcop.symm.pow_right.dvd_of_dvd_mul_left hprod
    · intro hlin
      exact dvd_mul_of_dvd_right hlin _

/-- **Lemma 27.1, Eq. (44) (Lift independence of the half-depth tangent lattice `Λ_p`).**
Given any lift `A = a + q w₀` satisfying Euler's relation `∇F(A) · A ≡ 0 (mod q m)` and
`f₀ + ∇F(a) · w₀ ≡ 0 (mod m)` (with `q m ∣ q^2`), the lattice condition
`∇F(A) · z ≡ 0 (mod q m)` on `z = t a + q w` is equivalent to the lift-independent linear
equation `t f₀ + ∇F(a) · w ≡ 0 (mod m)`. -/
theorem half_depth_lift_independence {b : ℕ}
    (gradA grada a w w₀ : Fin b → ℤ) (q m t f₀ : ℤ)
    (hq_ne : q ≠ 0)
    (h2k : q * m ∣ q ^ 2)
    (hgrad_mod : ∀ j : Fin b, q ∣ gradA j - grada j)
    (hEuler : q * m ∣ ∑ j : Fin b, gradA j * (a j + q * w₀ j))
    (hw₀ : m ∣ f₀ + ∑ j : Fin b, grada j * w₀ j) :
    (q * m ∣ ∑ j : Fin b, gradA j * (t * a j + q * w j)) ↔
      (m ∣ t * f₀ + ∑ j : Fin b, grada j * w j) := by
  have hdecomp :
      (∑ j : Fin b, gradA j * (t * a j + q * w j)) =
        t * (∑ j : Fin b, gradA j * (a j + q * w₀ j)) +
        q * (∑ j : Fin b, (gradA j - grada j) * (w j - t * w₀ j)) +
        q * (∑ j : Fin b, grada j * (w j - t * w₀ j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have h1 : q * m ∣ t * (∑ j : Fin b, gradA j * (a j + q * w₀ j)) := dvd_mul_of_dvd_right hEuler t
  have h2 : q * m ∣ q * (∑ j : Fin b, (gradA j - grada j) * (w j - t * w₀ j)) := by
    have hq_sum : q ∣ ∑ j : Fin b, (gradA j - grada j) * (w j - t * w₀ j) :=
      Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hgrad_mod j) _
    rcases hq_sum with ⟨K, hK⟩
    rw [hK]
    have : q * (q * K) = q ^ 2 * K := by ring
    rw [this]
    exact dvd_mul_of_dvd_left h2k K
  have h3 :
      (∑ j : Fin b, grada j * (w j - t * w₀ j)) =
        (t * f₀ + ∑ j : Fin b, grada j * w j) -
        t * (f₀ + ∑ j : Fin b, grada j * w₀ j) := by
    have hsub :
        (∑ j : Fin b, grada j * (w j - t * w₀ j)) =
          (∑ j : Fin b, grada j * w j) - t * (∑ j : Fin b, grada j * w₀ j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    rw [hsub]
    ring
  rw [hdecomp]
  have hsum12 : q * m ∣
      t * (∑ j : Fin b, gradA j * (a j + q * w₀ j)) +
      q * (∑ j : Fin b, (gradA j - grada j) * (w j - t * w₀ j)) := dvd_add h1 h2
  rw [dvd_add_right hsum12, mul_dvd_mul_iff_left hq_ne, h3]
  have htw₀ : m ∣ t * (f₀ + ∑ j : Fin b, grada j * w₀ j) := dvd_mul_of_dvd_right hw₀ t
  exact ⟨fun h => by simpa using dvd_add h htw₀, fun h => dvd_sub h htw₀⟩

/-- **Proposition 30.1 (Unique half-depth rational reconstruction).**
When `2 X^2 < q`, two fractions `u₁ / v₁` and `u₂ / v₂` with `|u_i|, |v_i| ≤ X` and
`u₁ v₂ ≡ u₂ v₁ (mod q)` must satisfy `u₁ v₂ = u₂ v₁`. -/
theorem half_depth_unique_rational_reconstruction
    (q X : ℕ) (u₁ v₁ u₂ v₂ : ℤ)
    (hq : 2 * X ^ 2 < q)
    (hu₁ : |u₁| ≤ X) (hv₁ : |v₁| ≤ X)
    (hu₂ : |u₂| ≤ X) (hv₂ : |v₂| ≤ X)
    (hmod : (q : ℤ) ∣ u₁ * v₂ - u₂ * v₁) :
    u₁ * v₂ = u₂ * v₁ := by
  have hbound : |u₁ * v₂ - u₂ * v₁| < (q : ℤ) := by
    have h1 : |u₁ * v₂| ≤ (X : ℤ) ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul hu₁ hv₂ (abs_nonneg v₂) (Int.natCast_nonneg X)
    have h2 : |u₂ * v₁| ≤ (X : ℤ) ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul hu₂ hv₁ (abs_nonneg v₁) (Int.natCast_nonneg X)
    have htri : |u₁ * v₂ - u₂ * v₁| ≤ |u₁ * v₂| + |u₂ * v₁| := abs_sub _ _
    have hqZ : 2 * (X : ℤ) ^ 2 < (q : ℤ) := by exact_mod_cast hq
    linarith
  have hzero : u₁ * v₂ - u₂ * v₁ = 0 := Int.eq_zero_of_abs_lt_dvd hmod hbound
  exact sub_eq_zero.mp hzero

/-- **Proposition 30.1 (Half-depth rank-one minor exclusion).**
In the range `2 X^2 < q`, any two vectors `z, z' ∈ ℤ^b` of max-norm at most `X` satisfying
the half-depth congruence `z ≡ z_i a (mod q)` and `z' ≡ z'_i a (mod q)` have all
`2 × 2` minors equal to zero, hence lie on a single rational line. -/
theorem half_depth_minor_rank_one {b : ℕ}
    (q X : ℕ) (i : Fin b) (a z z' : Fin b → ℤ)
    (hq : 2 * X ^ 2 < q)
    (hz : ∀ j, |z j| ≤ X) (hz' : ∀ j, |z' j| ≤ X)
    (hmod : ∀ j, (q : ℤ) ∣ z j - z i * a j)
    (hmod' : ∀ j, (q : ℤ) ∣ z' j - z' i * a j) :
    ∀ j l : Fin b, z j * z' l = z l * z' j := by
  intro j l
  have heq := half_depth_unique_rational_reconstruction q X (z j) (z l) (z' j) (z' l) hq
    (hz j) (hz l) (hz' j) (hz' l) (by
      have hid :
          z j * z' l - z' j * z l =
            (z j - z i * a j) * z' l - (z' j - z' i * a j) * z l +
            z i * a j * (z' l - z' i * a l) - z' i * a j * (z l - z i * a l) := by
        ring
      rw [hid]
      exact dvd_sub
        (dvd_add
          (dvd_sub (dvd_mul_of_dvd_left (hmod j) _) (dvd_mul_of_dvd_left (hmod' j) _))
          (dvd_mul_of_dvd_right (hmod' l) _))
        (dvd_mul_of_dvd_right (hmod l) _))
  linarith

/-- **Section 28, Eq. (49) (Exact budget identity `2 A = B + P + P_o`).**
For any finite set of requested primes `S` with depths `r : ℕ → ℕ` (`r p ≥ 2`), half-depths
`k p = (r p + 1) / 2`, and real loss `u`,
`2 * (u / 2 + ∑ k_p log p) = (u + ∑ (r_p - 1) log p) + ∑ log p + ∑_{r_p odd} log p`. -/
theorem budget_exact_identity_2A (S : Finset ℕ) (r : ℕ → ℕ) (w : ℕ → ℝ) (u : ℝ)
    (hr : ∀ p ∈ S, 2 ≤ r p) :
    let B := u + ∑ p ∈ S, ((r p - 1 : ℕ) : ℝ) * w p
    let A := u / 2 + ∑ p ∈ S, (((r p + 1) / 2 : ℕ) : ℝ) * w p
    let P := ∑ p ∈ S, w p
    let Po := ∑ p ∈ S.filter (fun p => r p % 2 = 1), w p
    2 * A = B + P + Po := by
  dsimp only
  have hPo :
      (∑ p ∈ S.filter (fun p => r p % 2 = 1), w p) =
        ∑ p ∈ S, ((r p % 2 : ℕ) : ℝ) * w p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro p _
    by_cases hodd : r p % 2 = 1
    · simp [hodd]
    · have heven : r p % 2 = 0 := by omega
      simp [heven]
  rw [hPo, mul_add, Finset.mul_sum]
  have hsum :
      (∑ p ∈ S, 2 * ((((r p + 1) / 2 : ℕ) : ℝ) * w p)) =
        (∑ p ∈ S, ((r p - 1 : ℕ) : ℝ) * w p) +
        (∑ p ∈ S, w p) +
        (∑ p ∈ S, ((r p % 2 : ℕ) : ℝ) * w p) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro p hp
    have hrp := hr p hp
    have hnat : 2 * ((r p + 1) / 2) = (r p - 1) + 1 + r p % 2 := by omega
    have hreal : (2 : ℝ) * (((r p + 1) / 2 : ℕ) : ℝ) =
        ((r p - 1 : ℕ) : ℝ) + 1 + ((r p % 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith [congrArg (· * w p) hreal]
  linarith

/-- **Theorem 28.1 (Extreme-branch rank exclusion inequality).**
The condition `(s - 1) * b > 2 * s` excludes rank `2` in every dimension `b ≥ 5` (`n ≥ 4`)
and rank `3` in dimension `b = 4` (`n = 3`). -/
theorem extreme_branch_rank_exclusion :
    (∀ b : ℕ, 5 ≤ b → 2 * 2 < (2 - 1) * b) ∧ (2 * 3 < (3 - 1) * 4) := by
  constructor
  · intro b hb; omega
  · decide

/-- Forward difference operator `Δ_j(f)(x) = ∑_{i=0}^j (-1)^i C(j, i) f(x + i)` used in
the osculating-line moment system of Theorem 29.1, Eq. (53). -/
def fwdDiff (j : ℕ) (f : ℤ → ℤ) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ i * (Nat.choose j i : ℤ) * f (x + i)

lemma fwdDiff_succ (j : ℕ) (f : ℤ → ℤ) (x : ℤ) :
    fwdDiff (j + 1) f x = fwdDiff j f x - fwdDiff j f (x + 1) := by
  unfold fwdDiff
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
  have hsplit :
      (∑ i ∈ Finset.range (j + 1),
          (-1 : ℤ) ^ (i + 1) * (Nat.choose (j + 1) (i + 1) : ℤ) * f (x + ((i + 1 : ℕ) : ℤ))) =
        (∑ i ∈ Finset.range (j + 1),
          (-1 : ℤ) ^ (i + 1) * (Nat.choose j (i + 1) : ℤ) * f (x + ((i + 1 : ℕ) : ℤ))) +
        (∑ i ∈ Finset.range (j + 1),
          (-1 : ℤ) ^ (i + 1) * (Nat.choose j i : ℤ) * f (x + ((i + 1 : ℕ) : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  rw [hsplit]
  have hfirst :
      (∑ i ∈ Finset.range (j + 1),
          (-1 : ℤ) ^ (i + 1) * (Nat.choose j (i + 1) : ℤ) * f (x + ((i + 1 : ℕ) : ℤ))) +
        f x =
      ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ i * (Nat.choose j i : ℤ) * f (x + i) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
  have hsecond :
      (∑ i ∈ Finset.range (j + 1),
          (-1 : ℤ) ^ (i + 1) * (Nat.choose j i : ℤ) * f (x + ((i + 1 : ℕ) : ℤ))) =
      -(∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ i * (Nat.choose j i : ℤ) * f (x + 1 + i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hidx : x + ((i + 1 : ℕ) : ℤ) = x + 1 + (i : ℤ) := by push_cast; ring
    rw [hidx, pow_succ]
    ring
  linarith

lemma fwdDiff_linear (j : ℕ) (c : ℤ) (f g : ℤ → ℤ) (x : ℤ) :
    fwdDiff j (fun y => c * f y + g y) x = c * fwdDiff j f x + fwdDiff j g x := by
  unfold fwdDiff
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

lemma fwdDiff_sum {α : Type*} (s : Finset α) (j : ℕ) (F : α → ℤ → ℤ) (x : ℤ) :
    fwdDiff j (fun y => ∑ a ∈ s, F a y) x = ∑ a ∈ s, fwdDiff j (F a) x := by
  unfold fwdDiff
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- **Theorem 29.1, Eq. (53) (Osculating-line moment vanishing and leading factorial).**
For all `j, ℓ : ℕ` and `x : ℤ`, the finite-difference moments
`∑_{i=0}^j (-1)^i C(j, i) (x + i)^ℓ` vanish identically for `ℓ < j` and equal
`(-1)^j j!` for `ℓ = j` (proving exact contact order `j + 1` in Theorem 29.1). -/
theorem osculating_line_moment_identity (j : ℕ) :
    (∀ ℓ < j, ∀ x : ℤ, fwdDiff j (fun y => y ^ ℓ) x = 0) ∧
    (∀ x : ℤ, fwdDiff j (fun y => y ^ j) x = (-1 : ℤ) ^ j * (Nat.factorial j : ℤ)) := by
  induction j with
  | zero =>
    constructor
    · intro ℓ hℓ; omega
    · intro x
      simp [fwdDiff]
  | succ j ih =>
    rcases ih with ⟨ih_lt, ih_eq⟩
    have hdiff_pow : ∀ (m : ℕ) (y : ℤ),
        y ^ m - (y + 1) ^ m =
          -∑ r ∈ Finset.range m, (Nat.choose m r : ℤ) * y ^ r := by
      intro m y
      have hbin : (y + 1) ^ m = ∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℤ) * y ^ r := by
        rw [add_pow]
        refine Finset.sum_congr rfl ?_
        intro r _
        simp [mul_comm]
      rw [hbin, Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_mul]
      ring
    have hstep : ∀ (m : ℕ) (x : ℤ),
        fwdDiff (j + 1) (fun y => y ^ m) x =
          -∑ r ∈ Finset.range m, (Nat.choose m r : ℤ) * fwdDiff j (fun y => y ^ r) x := by
      intro m x
      rw [fwdDiff_succ]
      have hsub : fwdDiff j (fun y => y ^ m) x - fwdDiff j (fun y => y ^ m) (x + 1) =
          fwdDiff j (fun y => y ^ m - (y + 1) ^ m) x := by
        unfold fwdDiff
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        have hidx : x + 1 + (i : ℤ) = x + (i : ℤ) + 1 := by ring
        rw [hidx]
        ring
      rw [hsub]
      simp_rw [hdiff_pow]
      have hneg : fwdDiff j (fun y => -∑ r ∈ Finset.range m, (Nat.choose m r : ℤ) * y ^ r) x =
          -fwdDiff j (fun y => ∑ r ∈ Finset.range m, (Nat.choose m r : ℤ) * y ^ r) x := by
        unfold fwdDiff
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        ring
      rw [hneg, fwdDiff_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro r _
      unfold fwdDiff
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    constructor
    · intro ℓ hℓ x
      rw [hstep ℓ x]
      have hzero :
          (∑ r ∈ Finset.range ℓ, (Nat.choose ℓ r : ℤ) * fwdDiff j (fun y => y ^ r) x) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro r hr
        have hr_lt : r < j := by
          have := Finset.mem_range.mp hr
          omega
        rw [ih_lt r hr_lt x, mul_zero]
      rw [hzero, neg_zero]
    · intro x
      rw [hstep (j + 1) x, Finset.sum_range_succ]
      have hzero :
          (∑ r ∈ Finset.range j, (Nat.choose (j + 1) r : ℤ) * fwdDiff j (fun y => y ^ r) x) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro r hr
        rw [ih_lt r (Finset.mem_range.mp hr) x, mul_zero]
      rw [hzero, zero_add, ih_eq x, Nat.choose_succ_self_right, Nat.factorial_succ]
      push_cast
      rw [pow_succ]
      ring

/-- **Section 31, Proposition 31.2 (Third-block Hessian bilinear defect).**
For `g(t) = t^4 + t^2`, the parallelogram second difference
`g(t + q a) + g(t + q b) - g(t) - g(t + q (a + b))` is divisible by `q^2`, and its quotient
modulo `q` equals `-(12 t^2 + 2) a b` (recovering the Hessian bilinear form on tangent steps). -/
theorem third_block_hessian_defect (q t a b : ℤ) :
    let g : ℤ → ℤ := fun u => u ^ 4 + u ^ 2
    let defect := g (t + q * a) + g (t + q * b) - g t - g (t + q * (a + b))
    ∃ K : ℤ, defect = q ^ 2 * (-(12 * t ^ 2 + 2) * a * b + q * K) := by
  dsimp only
  refine ⟨-(12 * t * a * b * (a + b) + q * a * b * (4 * a ^ 2 + 6 * a * b + 4 * b ^ 2)), ?_⟩
  ring

/-- **Section 38 (Positive mixed degree cost).**
For every dimension `n ≥ 2`, degree `d ≥ n + 2`, and positive integer `k ≥ 1`,
`k - (n + 1) * (k / d) ≥ 1`. -/
theorem positive_mixed_degree_cost (n d k : ℕ) (hd : n + 2 ≤ d) (hk : 1 ≤ k) :
    1 ≤ k - (n + 1) * (k / d) := by
  have hd_pos : 0 < d := by omega
  have hdiv : d * (k / d) ≤ k := Nat.mul_div_le k d
  by_cases hq : k / d = 0
  · rw [hq, mul_zero, Nat.sub_zero]
    exact hk
  · have hq_pos : 1 ≤ k / d := Nat.pos_of_ne_zero hq
    have hmul : (n + 1) * (k / d) + (k / d) ≤ d * (k / d) := by
      have : (n + 1) + 1 ≤ d := by omega
      calc
        (n + 1) * (k / d) + (k / d) = ((n + 1) + 1) * (k / d) := by ring
        _ ≤ d * (k / d) := Nat.mul_le_mul_right (k / d) this
    omega

end ArithmeticScales
