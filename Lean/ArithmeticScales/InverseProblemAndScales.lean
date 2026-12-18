import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-!
# Inverse Problem, Three-Puncture Discontinuity, and Scale-Coordinate Identities

This module formalizes the unconditional algebraic, arithmetic, and real-analytic cores of
Sections 2, 7, 18, 20, and 24:
- Scale-coordinate turning-price identity `|det(u, w - c u)| / ‖u‖^2 = t^3` and lift invariance
  (Section 2).
- Six puncture permutations sharing the exact same value `|x y (x + y)|` (Section 7).
- The square-cover odd-prime-support identity `x₂ y₂ (x₂ - y₂) = -4 a b (a - b)^2 (a + b)^2`
  (Example 18.2).
- The Mersenne-exponent gcd identity `gcd(2^a - 1, 2^b - 1) = 2^{gcd(a, b)} - 1` and the
  inclusion-exclusion union degree `22` for `(6, 10, 15)` (Section 20).
- Exact integer and reciprocal values `W(n) = n`, `W(1/n) = 1` and formal proof of
  **discontinuity at every positive rational height ratio** `n / m` for the three-puncture
  joint-radical optimum `W` (Section 20 and Corollary 20.1).
- Exact projection-height elimination equivalence for five rows of rank two (Section 24).
-/

namespace ArithmeticScales

/-- **Section 2 (2D turning-price identity and lift invariance).**
For `t > 0`, `u = (1/t, 0)`, `w = (0, t^2)`, and any integral shift `c`, the turning price
`|det(u, w - c u)| / ‖u‖^2` equals `t^3` identically. -/
theorem turning_price_2d_lift_invariant (t c : ℝ) (ht : 0 < t) :
    let u₁ : ℝ := 1 / t
    let u₂ : ℝ := 0
    let w₁ : ℝ := 0 - c * u₁
    let w₂ : ℝ := t ^ 2 - c * u₂
    |u₁ * w₂ - u₂ * w₁| / (u₁ ^ 2 + u₂ ^ 2) = t ^ 3 := by
  dsimp only
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hdet : 1 / t * (t ^ 2 - c * 0) - 0 * (0 - c * (1 / t)) = t := by
    field_simp [ht_ne]
    ring
  rw [hdet, abs_of_pos ht]
  field_simp [ht_ne]
  ring

/-- **Section 7 (Six puncture permutations share one radical).**
The six `S₃`-permutations of `{0, ∞, -1}` acting on `(x, y)` preserve `|x y (x + y)|`
identically. -/
theorem six_puncture_permutations_invariant (x y : ℤ) :
    let val : ℤ × ℤ → ℤ := fun p => |p.1 * p.2 * (p.1 + p.2)|
    val (y, x) = val (x, y) ∧
    val (x, -x - y) = val (x, y) ∧
    val (-x - y, x) = val (x, y) ∧
    val (y, -x - y) = val (x, y) ∧
    val (-x - y, y) = val (x, y) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · congr 1; ring
  · rw [show x * (-x - y) * (x + (-x - y)) = x * y * (x + y) by ring]
  · rw [show (-x - y) * x * ((-x - y) + x) = x * y * (x + y) by ring]
  · rw [show y * (-x - y) * (y + (-x - y)) = x * y * (x + y) by ring]
  · rw [show (-x - y) * y * ((-x - y) + y) = x * y * (x + y) by ring]

/-- **Example 18.2 (Two squares spending the exact same odd primes).**
With `(x₁, y₁) = (a^2, b^2)` and `(x₂, y₂) = ((a - b)^2, (a + b)^2)`, both cubic values
`x₁ y₁ (x₁ - y₁)` and `x₂ y₂ (x₂ - y₂)` factor over the exact same four factors
`a, b, a - b, a + b` (up to `-4`), so every odd prime divides one iff it divides the other. -/
theorem square_cover_odd_radical_identity (a b : ℤ) :
    let x₁ := a ^ 2
    let y₁ := b ^ 2
    let x₂ := (a - b) ^ 2
    let y₂ := (a + b) ^ 2
    x₁ * y₁ * (x₁ - y₁) = a ^ 2 * b ^ 2 * (a - b) * (a + b) ∧
    x₂ * y₂ * (x₂ - y₂) = -4 * a * b * (a - b) ^ 2 * (a + b) ^ 2 ∧
    ∀ p : ℕ, Nat.Prime p → p ≠ 2 →
      ((p : ℤ) ∣ x₁ * y₁ * (x₁ - y₁) ↔ (p : ℤ) ∣ x₂ * y₂ * (x₂ - y₂)) := by
  dsimp only
  have h1 : a ^ 2 * b ^ 2 * (a ^ 2 - b ^ 2) = a ^ 2 * b ^ 2 * (a - b) * (a + b) := by ring
  have h2 : (a - b) ^ 2 * (a + b) ^ 2 * ((a - b) ^ 2 - (a + b) ^ 2) =
      -4 * a * b * (a - b) ^ 2 * (a + b) ^ 2 := by ring
  refine ⟨h1, h2, ?_⟩
  intro p hp hp2
  rw [h1, h2]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hndvd4 : ¬ ((p : ℤ) ∣ -4) := by
    intro hd
    have h4 : (p : ℤ) ∣ 4 := by
      have : (4 : ℤ) = -(-4) := by norm_num
      rw [this]
      exact dvd_neg.mpr hd
    have h4N : p ∣ 4 := Int.ofNat_dvd.mp h4
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4N)
    have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    exact hp2 hp_eq
  constructor
  · intro hd
    rcases hpZ.dvd_or_dvd hd with hd1 | hapb
    · rcases hpZ.dvd_or_dvd hd1 with hd2 | hamb
      · rcases hpZ.dvd_or_dvd hd2 with ha2 | hb2
        · have ha : (p : ℤ) ∣ a := hpZ.dvd_of_dvd_pow ha2
          have : -4 * a * b * (a - b) ^ 2 * (a + b) ^ 2 =
              a * (-4 * b * (a - b) ^ 2 * (a + b) ^ 2) := by ring
          rw [this]; exact dvd_mul_of_dvd_left ha _
        · have hb : (p : ℤ) ∣ b := hpZ.dvd_of_dvd_pow hb2
          have : -4 * a * b * (a - b) ^ 2 * (a + b) ^ 2 =
              b * (-4 * a * (a - b) ^ 2 * (a + b) ^ 2) := by ring
          rw [this]; exact dvd_mul_of_dvd_left hb _
      · have : -4 * a * b * (a - b) ^ 2 * (a + b) ^ 2 =
            (a - b) * (-4 * a * b * (a - b) * (a + b) ^ 2) := by ring
        rw [this]; exact dvd_mul_of_dvd_left hamb _
    · have : -4 * a * b * (a - b) ^ 2 * (a + b) ^ 2 =
          (a + b) * (-4 * a * b * (a - b) ^ 2 * (a + b)) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hapb _
  · intro hd
    rcases hpZ.dvd_or_dvd hd with hd1 | hapb2
    · rcases hpZ.dvd_or_dvd hd1 with hd2 | hamb2
      · rcases hpZ.dvd_or_dvd hd2 with hd3 | hb
        · rcases hpZ.dvd_or_dvd hd3 with h4 | ha
          · exact absurd h4 hndvd4
          · have : a ^ 2 * b ^ 2 * (a - b) * (a + b) =
                a * (a * b ^ 2 * (a - b) * (a + b)) := by ring
            rw [this]; exact dvd_mul_of_dvd_left ha _
        · have : a ^ 2 * b ^ 2 * (a - b) * (a + b) =
              b * (a ^ 2 * b * (a - b) * (a + b)) := by ring
          rw [this]; exact dvd_mul_of_dvd_left hb _
      · have hamb : (p : ℤ) ∣ a - b := hpZ.dvd_of_dvd_pow hamb2
        have : a ^ 2 * b ^ 2 * (a - b) * (a + b) =
            (a - b) * (a ^ 2 * b ^ 2 * (a + b)) := by ring
        rw [this]; exact dvd_mul_of_dvd_left hamb _
    · have hapb : (p : ℤ) ∣ a + b := hpZ.dvd_of_dvd_pow hapb2
      exact dvd_mul_of_dvd_right hapb _

/-- **Section 20 (Mersenne-exponent gcd identity).**
For all `a, b : ℕ`, `gcd(2^a - 1, 2^b - 1) = 2^{gcd(a, b)} - 1`. -/
theorem mersenne_gcd_identity (a b : ℕ) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
  induction a, b using Nat.gcd.induction with
  | H0 b =>
    simp
  | H1 a b ha ih =>
    have hdvd : ∀ q : ℕ, 2 ^ a - 1 ∣ (2 ^ a) ^ q - 1 := by
      intro q
      induction q with
      | zero => simp
      | succ q ihq =>
        rcases ihq with ⟨m, hm⟩
        refine ⟨(2 ^ a) ^ q + m, ?_⟩
        have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
        have h2 : 1 ≤ (2 ^ a) ^ q := Nat.one_le_pow _ _ (by positivity)
        have h3 : 1 ≤ (2 ^ a) ^ (q + 1) := Nat.one_le_pow _ _ (by positivity)
        zify [h1, h2, h3] at hm ⊢
        rw [pow_succ]
        nlinarith
    rcases hdvd (b / a) with ⟨k, hk⟩
    have hsplit : 2 ^ b - 1 = (2 ^ (b % a) - 1) + (2 ^ (b % a) * k) * (2 ^ a - 1) := by
      have hdiv : b = b % a + a * (b / a) := (Nat.mod_add_div b a).symm
      have hpow1 : 1 ≤ 2 ^ (b % a) := Nat.one_le_pow _ _ (by decide)
      have hpow2 : 1 ≤ (2 ^ a) ^ (b / a) := Nat.one_le_pow _ _ (by positivity)
      have hpowb : 2 ^ b = 2 ^ (b % a) * (2 ^ a) ^ (b / a) := by
        conv_lhs => rw [hdiv, pow_add, pow_mul]
      have hmul : (2 ^ (b % a) * k) * (2 ^ a - 1) = 2 ^ (b % a) * ((2 ^ a) ^ (b / a) - 1) := by
        calc
          (2 ^ (b % a) * k) * (2 ^ a - 1) = 2 ^ (b % a) * ((2 ^ a - 1) * k) := by ring
          _ = 2 ^ (b % a) * ((2 ^ a) ^ (b / a) - 1) := by rw [← hk]
      rw [hmul]
      zify [hpow1, hpow2, show 1 ≤ 2 ^ b from Nat.one_le_pow _ _ (by decide)] at hpowb ⊢
      linarith
    have hgcd_step : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = Nat.gcd (2 ^ (b % a) - 1) (2 ^ a - 1) := by
      rw [hsplit, Nat.gcd_comm, Nat.gcd_add_mul_right_left]
    rw [hgcd_step, ih, ← Nat.gcd_rec]

/-- **Section 20 (Inclusion-exclusion union degree for `(6, 10, 15)`).**
The inclusion-exclusion cost of the three power readings `u^6, u^10, u^15` equals `22`. -/
theorem power_intersection_union_degree_22 :
    (6 + 10 + 15 : ℤ) - Nat.gcd 6 10 - Nat.gcd 6 15 - Nat.gcd 10 15 +
      Nat.gcd 6 (Nat.gcd 10 15) = 22 := by
  decide

/-- **Section 20 & Corollary 20.1 (Exact values at integers and reciprocals).**
If `W : ℝ → ℝ` satisfies `max 1 r ≤ W r` for all `r > 0` and
`W (n / m) ≤ 1 + n / m - 1 / m` for all positive integers `n, m`, then
`W n = n` and `W (1 / n) = 1` for every `n ≥ 1`. -/
theorem three_puncture_exact_integers_and_reciprocals (W : ℝ → ℝ)
    (hlow : ∀ r : ℝ, 0 < r → max 1 r ≤ W r)
    (hup : ∀ n m : ℕ, 0 < n → 0 < m → W ((n : ℝ) / m) ≤ 1 + (n : ℝ) / m - 1 / m) :
    (∀ n : ℕ, 1 ≤ n → W (n : ℝ) = n) ∧
    (∀ n : ℕ, 1 ≤ n → W (1 / (n : ℝ)) = 1) := by
  constructor
  · intro n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h1 : (n : ℝ) ≤ W (n : ℝ) := le_trans (le_max_right 1 (n : ℝ)) (hlow n hpos)
    have h2 : W (n : ℝ) ≤ (n : ℝ) := by
      have hu := hup n 1 (by omega) (by omega)
      simp at hu
      linarith
    linarith
  · intro n hn
    have hpos : (0 : ℝ) < 1 / (n : ℝ) := by
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact div_pos one_pos this
    have h1 : (1 : ℝ) ≤ W (1 / (n : ℝ)) := le_trans (le_max_left 1 _) (hlow _ hpos)
    have h2 : W (1 / (n : ℝ)) ≤ 1 := by
      have hu := hup 1 n (by omega) (by omega)
      simp only [Nat.cast_one] at hu
      linarith
    linarith

/-- **Section 20 & Corollary 20.1 (Discontinuity at every positive rational height ratio).**
If `W : ℝ → ℝ` equals `1 + r` at every irrational `r > 0` and satisfies
`W (n / m) ≤ 1 + n / m - 1 / m` at a positive rational `r₀ = n / m`, then `W` is
**discontinuous** at `r₀`. -/
theorem three_puncture_discontinuous_at_every_positive_rational (W : ℝ → ℝ)
    (hirr : ∀ r : ℝ, 0 < r → Irrational r → W r = 1 + r)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hdrop : W ((n : ℝ) / m) ≤ 1 + (n : ℝ) / m - 1 / m) :
    ¬ ContinuousAt W ((n : ℝ) / m) := by
  intro hcont
  set r₀ : ℝ := (n : ℝ) / m
  have hr₀_pos : 0 < r₀ := div_pos (by exact_mod_cast hn) (by exact_mod_cast hm)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  set ε : ℝ := 1 / (2 * (m : ℝ))
  have hε_pos : 0 < ε := by positivity
  rw [Metric.continuousAt_iff] at hcont
  rcases hcont ε hε_pos with ⟨δ, hδ_pos, hδ⟩
  set δ' : ℝ := min δ (min r₀ ε)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (lt_min hr₀_pos hε_pos)
  obtain ⟨r, hr_irr, hr_gt, hr_lt⟩ := exists_irrational_btwn (show r₀ < r₀ + δ' by linarith)
  have hr_pos : 0 < r := lt_trans hr₀_pos hr_gt
  have hdist : dist r r₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)]
    have hle : δ' ≤ δ := min_le_left _ _
    linarith
  have hWdist : dist (W r) (W r₀) < ε := hδ hdist
  rw [hirr r hr_pos hr_irr, Real.dist_eq] at hWdist
  have hgap : (1 : ℝ) / m < 1 + r - W r₀ := by
    linarith
  have hle_abs : 1 + r - W r₀ ≤ |1 + r - W r₀| := le_abs_self _
  have hε_lt : ε < (1 : ℝ) / m := by
    dsimp only [ε]
    have : (1 : ℝ) / (2 * (m : ℝ)) = ((1 : ℝ) / m) / 2 := by ring
    rw [this]
    exact half_lt_self (div_pos one_pos hm_pos)
  linarith

/-- **Section 24 (Projection-height elimination for five rows of rank two).**
For any real profile `v : Fin 5 → ℝ`, there exists a threshold `t` with `v i ≤ t` for all `i`
and `∑ i, (t - v i) ≤ 2 t` if and only if `∑ i, v i ≥ 3 * max_i v i`. -/
theorem projection_height_elimination_equiv (v : Fin 5 → ℝ) :
    (∃ t : ℝ, (∀ i : Fin 5, v i ≤ t) ∧ (∑ i : Fin 5, (t - v i)) ≤ 2 * t) ↔
      (∀ i : Fin 5, 3 * v i ≤ ∑ j : Fin 5, v j) := by
  have hsum : ∀ t : ℝ, (∑ i : Fin 5, (t - v i)) = 5 * t - ∑ i : Fin 5, v i := by
    intro t
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  constructor
  · rintro ⟨t, hle, hsum_le⟩ i
    rw [hsum] at hsum_le
    have hti : v i ≤ t := hle i
    linarith
  · intro hmax
    let S := Finset.univ.image v
    have hSne : S.Nonempty := ⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩
    let t := S.max' hSne
    refine ⟨t, ?_, ?_⟩
    · intro i
      exact Finset.le_max' S (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
    · rw [hsum]
      have ht_mem : t ∈ S := Finset.max'_mem S hSne
      rcases Finset.mem_image.mp ht_mem with ⟨i₀, _, hi₀⟩
      have := hmax i₀
      linarith

end ArithmeticScales
