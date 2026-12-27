import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bridge Theorem B: Four-Site Gauge Operator `Δ₄`, Exact Kernel `ker(Δ₄) = Gₙ` & General-`n` Parseval-Schur Identity

**Authors:** Jason Gray and Nick Etz (formalized in Lean 4.36.0 with AI assistance).
**Source:** *The Architecture of Walls*, Chapter 5 §5.2 (Bridge Theorem B).

For EVERY `n ≥ 4` and any strictly ordered field `F` (in particular `ℝ` and `ℚ`), we prove
by completely elementary algebraic sum expansions (no representation theory required):
1. `gauge_mem_kerDelta4`: Every additive site-calibration gauge `M_{ij} = φ_i + φ_j` (`i ≠ j`)
   lies in `ker(Δ₄)` (valid for all `n` over any commutative ring).
2. `gaugeProj` / `gaugePerp`: Exact closed-form orthogonal projection onto `Gₙ` and `Gₙ⊥` for
   all `n ≥ 3`, with `rowSum (gaugePerp M) i = 0` and exact orthogonality to `Gₙ`.
3. `parseval_schur_ordered`: Exact general-`n` Parseval-Schur identity on ordered distinct
   quadruples for all `n ≥ 4`:
   `∑_{distinct (a,b,c,d)} (Δ₄ M a b c d)² = 4 (n - 1)(n - 2) ‖M - Π_{Gₙ} M‖_F²`.
4. `kerDelta4_iff_inGauge`: Exact kernel characterization **`ker(Δ₄) = Gₙ`** for ALL `n ≥ 4`!
5. `parseval_schur_unordered`: Exact general-`n` unordered 4-subset / 3-pairings Parseval-Schur
   identity for ALL `n ≥ 4`:
   `∑_{a < b < c < d} ∑_{3 pairings} (Δ₄ M)² = (n - 1)(n - 2) ‖M - Π_{Gₙ} M‖_edge²`.
6. `parseval_n4`: Exact `n = 4` specialization:
   `∑_{3 pairings} (Δ₄ M)² = 6 ‖M - Π_{G₄} M‖_edge²`.
7. `schur_complement_instability`: Exact completion-of-the-square coupled instability lift
   (Bridge Theorem B(3)).
-/

namespace ArchitectureOfWalls.BridgeB

/-! ### Definitions: `Sym₀`, Additive Gauge `Gₙ`, and Four-Site Operator `Δ₄` -/

/-- A matrix `M : Fin n → Fin n → F` lies in `Sym₀(Fⁿ)` if it is symmetric with zero diagonal. -/
def IsSymZero {n : ℕ} {F : Type*} [Zero F] (M : Fin n → Fin n → F) : Prop :=
  (∀ i j, M i j = M j i) ∧ (∀ i, M i i = 0)

/-- The additive site-calibration gauge matrix `Φ(φ)_{ij} = (1 - δ_{ij})(φ_i + φ_j)`. -/
def gaugeMatrix {n : ℕ} {F : Type*} [Zero F] [Add F] (φ : Fin n → F) : Fin n → Fin n → F :=
  fun i j => if i = j then 0 else φ i + φ j

/-- `M` lies in the additive site-calibration gauge subspace `Gₙ`. -/
def InGauge {n : ℕ} {F : Type*} [Zero F] [Add F] (M : Fin n → Fin n → F) : Prop :=
  ∃ φ : Fin n → F, ∀ i j, i ≠ j → M i j = φ i + φ j

/-- Four-site alternating gauge operator `(Δ₄ M)(a,b,c,d) = (M_{ab} + M_{cd}) - (M_{ac} + M_{bd})`. -/
def delta4 {n : ℕ} {F : Type*} [Add F] [Sub F] (M : Fin n → Fin n → F)
    (a b c d : Fin n) : F :=
  (M a b + M c d) - (M a c + M b d)

/-- `M` lies in `ker(Δ₄)` if `Δ₄ M` vanishes on every pairwise-distinct 4-tuple. -/
def InKerDelta4 {n : ℕ} {F : Type*} [Add F] [Sub F] [Zero F] (M : Fin n → Fin n → F) : Prop :=
  ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    delta4 M a b c d = 0

/-- Sum of squared `Δ₄` over the 3 unordered pairs of complementary matchings of `{a, b, c, d}`. -/
def threePairingsSq {n : ℕ} {F : Type*} [Add F] [Sub F] [Pow F ℕ]
    (M : Fin n → Fin n → F) (a b c d : Fin n) : F :=
  ((M a b + M c d) - (M a c + M b d)) ^ 2 +
  ((M a b + M c d) - (M a d + M b c)) ^ 2 +
  ((M a c + M b d) - (M a d + M b c)) ^ 2

/-- Squared Frobenius norm `∑_{i,j} M_{ij}²`. -/
def frobSq {n : ℕ} {F : Type*} [AddCommMonoid F] [Pow F ℕ] (M : Fin n → Fin n → F) : F :=
  ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2

/-- Squared edge norm `‖M‖_edge² = ∑_{i < j} M_{ij}²`. -/
def edgeNormSq {n : ℕ} {F : Type*} [AddCommMonoid F] [Pow F ℕ] (M : Fin n → Fin n → F) : F :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), M i j ^ 2

/-- Row sum `r_i(M) = ∑_j M_{ij}`. -/
def rowSum {n : ℕ} {F : Type*} [AddCommMonoid F] (M : Fin n → Fin n → F) (i : Fin n) : F :=
  ∑ j : Fin n, M i j

/-- Total sum `T(M) = ∑_i ∑_j M_{ij}`. -/
def totalSum {n : ℕ} {F : Type*} [AddCommMonoid F] (M : Fin n → Fin n → F) : F :=
  ∑ i : Fin n, rowSum M i

/-- Nested sum over all pairwise-distinct ordered quadruples `(a, b, c, d)` in `Fin n`. -/
def distinctQuadSum {n : ℕ} {F : Type*} [AddCommMonoid F]
    (f : Fin n → Fin n → Fin n → Fin n → F) : F :=
  ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
    ∑ c ∈ (Finset.univ.erase a).erase b,
      ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
        f a b c d

/-- Forward inclusion `Gₙ ⊆ ker(Δ₄)` valid for ALL `n` over ANY commutative ring. -/
theorem gauge_mem_kerDelta4 {n : ℕ} {F : Type*} [CommRing F]
    (M : Fin n → Fin n → F) (hG : InGauge M) : InKerDelta4 M := by
  rcases hG with ⟨φ, hφ⟩
  intro a b c d hab hac _ _ hbd hcd
  unfold delta4
  rw [hφ a b hab, hφ c d hcd, hφ a c hac, hφ b d hbd]
  ring

theorem delta4_sub_gauge {n : ℕ} {F : Type*} [CommRing F]
    (M : Fin n → Fin n → F) (φ : Fin n → F)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    delta4 (fun i j => M i j - gaugeMatrix φ i j) a b c d = delta4 M a b c d := by
  unfold delta4 gaugeMatrix
  simp only [hab, hac, hbd, hcd, ↓reduceIte]
  ring

theorem frobSq_eq_two_mul_edgeNormSq {n : ℕ} {F : Type*} [CommRing F]
    (M : Fin n → Fin n → F) (hM : IsSymZero M) :
    frobSq M = 2 * edgeNormSq M := by
  unfold frobSq edgeNormSq
  have hsplit : ∀ i : Fin n,
      (∑ j : Fin n, M i j ^ 2) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), M i j ^ 2) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), M i j ^ 2) := by
    intro i
    have hpt : ∀ j : Fin n,
        M i j ^ 2 =
        (if i < j then M i j ^ 2 else 0) + (if j < i then M i j ^ 2 else 0) := by
      intro j
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
        simp [hlt, hnot]
      · simp [hM.2 i]
      · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
        simp [hgt, hnot]
    rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), M i j ^ 2) =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), M i j ^ 2) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : j < i
    · simp [h, hM.1 i j]
    · simp [h]
  rw [hswap, two_mul]

/-! ### Exact Closed-Form Orthogonal Projection onto `Gₙ` and `Gₙ⊥` (`n ≥ 3`) -/

section OrthogonalProjection

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Closed-form gauge potential `φ_i(M) = (r_i - T / (2(n - 1))) / (n - 2)` for `Π_{Gₙ}(M)`. -/
def gaugeProjPotential {n : ℕ} (M : Fin n → Fin n → F) (i : Fin n) : F :=
  (rowSum M i - totalSum M / (2 * ((n : F) - 1))) / ((n : F) - 2)

/-- Exact orthogonal projection `Π_{Gₙ}(M)` onto the additive gauge subspace `Gₙ`. -/
def gaugeProj {n : ℕ} (M : Fin n → Fin n → F) : Fin n → Fin n → F :=
  gaugeMatrix (gaugeProjPotential M)

/-- Exact orthogonal residual `M⊥ = M - Π_{Gₙ}(M) ∈ Gₙ⊥`. -/
def gaugePerp {n : ℕ} (M : Fin n → Fin n → F) : Fin n → Fin n → F :=
  fun i j => M i j - gaugeProj M i j

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem gaugeMatrix_isSymZero {n : ℕ} (φ : Fin n → F) : IsSymZero (gaugeMatrix φ) := by
  constructor
  · intro i j
    unfold gaugeMatrix
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h', add_comm]
  · intro i
    simp [gaugeMatrix]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem gaugePerp_isSymZero {n : ℕ} (M : Fin n → Fin n → F) (hM : IsSymZero M) :
    IsSymZero (gaugePerp M) := by
  have hP := gaugeMatrix_isSymZero (gaugeProjPotential M)
  constructor
  · intro i j
    unfold gaugePerp gaugeProj
    rw [hM.1 i j, hP.1 i j]
  · intro i
    unfold gaugePerp gaugeProj
    rw [hM.2 i, hP.2 i, sub_zero]

theorem sum_gaugeProjPotential {n : ℕ} (hn : 3 ≤ n) (M : Fin n → Fin n → F) :
    ∑ i : Fin n, gaugeProjPotential M i = totalSum M / (2 * ((n : F) - 1)) := by
  have hn1 : ((n : F) - 1) ≠ 0 := by
    have : (3 : F) ≤ (n : F) := by exact_mod_cast hn
    linarith
  have hn2 : ((n : F) - 2) ≠ 0 := by
    have : (3 : F) ≤ (n : F) := by exact_mod_cast hn
    linarith
  unfold gaugeProjPotential
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change (totalSum M - (n : F) * (totalSum M * (2 * ((n : F) - 1))⁻¹)) * ((n : F) - 2)⁻¹ =
    totalSum M * (2 * ((n : F) - 1))⁻¹
  field_simp [hn1, hn2]
  ring

theorem rowSum_gaugeProj {n : ℕ} (hn : 3 ≤ n) (M : Fin n → Fin n → F) (i : Fin n) :
    rowSum (gaugeProj M) i = rowSum M i := by
  have hn1 : ((n : F) - 1) ≠ 0 := by
    have : (3 : F) ≤ (n : F) := by exact_mod_cast hn
    linarith
  have hn2 : ((n : F) - 2) ≠ 0 := by
    have : (3 : F) ≤ (n : F) := by exact_mod_cast hn
    linarith
  set φ := gaugeProjPotential M
  have hrow : rowSum (gaugeMatrix φ) i = ((n : F) - 2) * φ i + ∑ j : Fin n, φ j := by
    unfold rowSum gaugeMatrix
    have hadd :
        (∑ j : Fin n, if i = j then (0 : F) else φ i + φ j) + (φ i + φ i) =
        ∑ j : Fin n, (φ i + φ j) := by
      have hite : ∀ j : Fin n,
          (if i = j then (0 : F) else φ i + φ j) + (if i = j then φ i + φ j else 0) =
          φ i + φ j := by
        intro j; by_cases h : i = j <;> simp [h]
      rw [← Finset.sum_congr rfl (fun j _ => hite j), Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq]
      simp
    have htot : (∑ j : Fin n, (φ i + φ j)) = (n : F) * φ i + ∑ j : Fin n, φ j := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    linarith
  change rowSum (gaugeMatrix φ) i = rowSum M i
  rw [hrow, sum_gaugeProjPotential hn M]
  dsimp only [φ, gaugeProjPotential]
  field_simp [hn1, hn2]
  ring

/-- Every row sum of the orthogonal residual `M⊥ = M - Π_{Gₙ}(M)` vanishes identically. -/
theorem rowSum_gaugePerp {n : ℕ} (hn : 3 ≤ n) (M : Fin n → Fin n → F) (i : Fin n) :
    rowSum (gaugePerp M) i = 0 := by
  unfold rowSum gaugePerp
  rw [Finset.sum_sub_distrib]
  change rowSum M i - rowSum (gaugeProj M) i = 0
  rw [rowSum_gaugeProj hn M i, sub_self]

/-- `M⊥` is orthogonal to every additive gauge matrix `Φ(ψ) ∈ Gₙ`. -/
theorem gaugePerp_orthogonal_to_gauge {n : ℕ} (hn : 3 ≤ n)
    (M : Fin n → Fin n → F) (hM : IsSymZero M) (ψ : Fin n → F) :
    ∑ i : Fin n, ∑ j : Fin n, gaugePerp M i j * gaugeMatrix ψ i j = 0 := by
  have hN := gaugePerp_isSymZero M hM
  have hpt : ∀ i j : Fin n,
      gaugePerp M i j * gaugeMatrix ψ i j =
        gaugePerp M i j * ψ i + gaugePerp M i j * ψ j := by
    intro i j
    unfold gaugeMatrix
    by_cases h : i = j
    · subst h; simp [hN.2 i]
    · simp [h, mul_add]
  simp_rw [hpt, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, gaugePerp M i j * ψ i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul]
    change rowSum (gaugePerp M) i * ψ i = 0
    rw [rowSum_gaugePerp hn M i, zero_mul]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, gaugePerp M i j * ψ j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hsym : ∀ i : Fin n, gaugePerp M i j * ψ j = gaugePerp M j i * ψ j :=
      fun i => by rw [hN.1 i j]
    simp_rw [hsym, ← Finset.sum_mul]
    change rowSum (gaugePerp M) j * ψ j = 0
    rw [rowSum_gaugePerp hn M j, zero_mul]
  rw [h1, h2, add_zero]

/-- Injectivity of the gauge map `Φ : Fⁿ → Sym₀(Fⁿ)` for `n ≥ 3` (`dim Gₙ = n`). -/
theorem gaugeMatrix_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (gaugeMatrix : (Fin n → F) → Fin n → Fin n → F) := by
  intro φ₁ φ₂ h
  funext i
  have hdiff : ∀ a b : Fin n, a ≠ b → (φ₁ a - φ₂ a) + (φ₁ b - φ₂ b) = 0 := by
    intro a b hab
    have hval := congrFun (congrFun h a) b
    simp only [gaugeMatrix, hab, ↓reduceIte] at hval
    linarith
  -- Pick two distinct indices `j, k` both different from `i` (possible since `n ≥ 3`).
  have hcard1 : 2 ≤ (Finset.univ.erase i : Finset (Fin n)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase i).card)
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
  have e1 := hdiff i j hij
  have e2 := hdiff i k hik
  have e3 := hdiff j k hjk
  linarith

end OrthogonalProjection

/-! ### Elementary General-`n` Parseval-Schur Sum Expansion (`n ≥ 4`) -/

section GeneralParseval

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Symmetric indicator representation of `distinctQuadSum`. -/
theorem distinctQuadSum_eq_ite {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → F) :
    distinctQuadSum f =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then f a b c d else 0 := by
  unfold distinctQuadSum
  refine Finset.sum_congr rfl fun a _ => ?_
  have hb : Finset.univ.erase a = Finset.univ.filter (fun b : Fin n => a ≠ b) := by
    ext b; simp [ne_comm]
  have hc : ∀ b : Fin n, (Finset.univ.erase a).erase b =
      Finset.univ.filter (fun c : Fin n => a ≠ c ∧ b ≠ c) := by
    intro b; ext c; simp [ne_comm, and_comm]
  have hd : ∀ b c : Fin n, ((Finset.univ.erase a).erase b).erase c =
      Finset.univ.filter (fun d : Fin n => a ≠ d ∧ b ≠ d ∧ c ≠ d) := by
    intro b c; ext d; simp [ne_comm, and_comm, and_assoc]
  simp_rw [hd, hc, hb, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hacbc
    · refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 ⟨hab, hacbc.1, h1.1, hacbc.2, h1.2.1, h1.2.2⟩
      · exfalso; exact h1 ⟨h2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩
      · rfl
    · symm
      refine Finset.sum_eq_zero fun d _ => ?_
      split_ifs with h2
      · exfalso; exact hacbc ⟨h2.2.1, h2.2.2.2.1⟩
      · rfl
  · symm
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    split_ifs with h2
    · exfalso; exact hab h2.1
    · rfl

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Helper: `distinctQuadSum` is linear in `f`. -/
theorem distinctQuadSum_add {n : ℕ} (f g : Fin n → Fin n → Fin n → Fin n → F) :
    distinctQuadSum (fun a b c d => f a b c d + g a b c d) =
      distinctQuadSum f + distinctQuadSum g := by
  unfold distinctQuadSum
  simp_rw [Finset.sum_add_distrib]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem distinctQuadSum_sub {n : ℕ} (f g : Fin n → Fin n → Fin n → Fin n → F) :
    distinctQuadSum (fun a b c d => f a b c d - g a b c d) =
      distinctQuadSum f - distinctQuadSum g := by
  unfold distinctQuadSum
  simp_rw [Finset.sum_sub_distrib]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem distinctQuadSum_const_mul {n : ℕ} (r : F) (f : Fin n → Fin n → Fin n → Fin n → F) :
    distinctQuadSum (fun a b c d => r * f a b c d) = r * distinctQuadSum f := by
  unfold distinctQuadSum
  simp_rw [Finset.mul_sum]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Symmetry swaps of `distinctQuadSum`. -/
theorem distinctQuadSum_swap_bc {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → F) :
    distinctQuadSum (fun a b c d => f a c b d) = distinctQuadSum f := by
  rw [distinctQuadSum_eq_ite, distinctQuadSum_eq_ite]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => ?_
  have hiff : (a ≠ c ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧ b ≠ d) ↔
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
      exact ⟨h2, h1, h3, h4.symm, h6, h5⟩
  simp [hiff]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem distinctQuadSum_swap_ab {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → F) :
    distinctQuadSum (fun a b c d => f b a c d) = distinctQuadSum f := by
  rw [distinctQuadSum_eq_ite, distinctQuadSum_eq_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have hiff : (b ≠ a ∧ b ≠ c ∧ b ≠ d ∧ a ≠ c ∧ a ≠ d ∧ c ≠ d) ↔
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
      exact ⟨h1.symm, h4, h5, h2, h3, h6⟩
  simp [hiff]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem distinctQuadSum_swap_cd {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → F) :
    distinctQuadSum (fun a b c d => f a b d c) = distinctQuadSum f := by
  rw [distinctQuadSum_eq_ite, distinctQuadSum_eq_ite]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have hiff : (a ≠ b ∧ a ≠ d ∧ a ≠ c ∧ b ≠ d ∧ b ≠ c ∧ d ≠ c) ↔
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
      exact ⟨h1, h3, h2, h5, h4, h6.symm⟩
  simp [hiff]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem distinctQuadSum_swap_pairs {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → F) :
    distinctQuadSum (fun a b c d => f c d a b) = distinctQuadSum f := by
  rw [distinctQuadSum_eq_ite, distinctQuadSum_eq_ite]
  -- Swap outer pair `(a, b)` with inner pair `(c, d)` via `Finset.sum_comm`.
  calc (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then f c d a b else 0)
      = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
          if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then f c d a b else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
          if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then f c d a b else 0 :=
        Finset.sum_comm
    _ = ∑ c : Fin n, ∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n,
          if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then f c d a b else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then f c d a b else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          if c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ a ≠ b then f c d a b else 0 := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hiff : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ↔
            (c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ a ≠ b) := by
          constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
            exact ⟨h6, h2.symm, h4.symm, h3.symm, h5.symm, h1⟩
        simp [hiff]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Term 1 (diagonal squares): `∑_{distinct} N_{ab}² = (n - 2)(n - 3) ‖N‖_F²`. -/
theorem distinctQuadSum_diag_sq {n : ℕ} (hn : 3 ≤ n)
    (N : Fin n → Fin n → F) (hN : IsSymZero N) :
    distinctQuadSum (fun a b _ _ => N a b ^ 2) =
      ((n : F) - 2) * ((n : F) - 3) * frobSq N := by
  unfold distinctQuadSum
  have hinner : ∀ a : Fin n, ∀ b ∈ Finset.univ.erase a,
      (∑ c ∈ (Finset.univ.erase a).erase b,
        ∑ d ∈ ((Finset.univ.erase a).erase b).erase c, N a b ^ 2) =
      ((n : F) - 2) * ((n : F) - 3) * N a b ^ 2 := by
    intro a b hb
    have hab : b ≠ a := (Finset.mem_erase.mp hb).1
    have hcard_ab : ((Finset.univ.erase a).erase b).card = n - 2 := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hinner_d : ∀ c ∈ (Finset.univ.erase a).erase b,
        (∑ _d ∈ ((Finset.univ.erase a).erase b).erase c, N a b ^ 2) =
        ((n : F) - 3) * N a b ^ 2 := by
      intro c hc
      have hcard_abc : (((Finset.univ.erase a).erase b).erase c).card = n - 3 := by
        rw [Finset.card_erase_of_mem hc, hcard_ab]
        omega
      rw [Finset.sum_const, hcard_abc, nsmul_eq_mul]
      have hcast : ((n - 3 : ℕ) : F) = (n : F) - 3 := by
        rw [Nat.cast_sub hn]; norm_num
      rw [hcast]
    rw [Finset.sum_congr rfl hinner_d, Finset.sum_const, hcard_ab, nsmul_eq_mul]
    have hcast2 : ((n - 2 : ℕ) : F) = (n : F) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
    rw [hcast2, mul_assoc]
  have hstep :
      (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        ∑ c ∈ (Finset.univ.erase a).erase b,
          ∑ d ∈ ((Finset.univ.erase a).erase b).erase c, N a b ^ 2) =
      ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        ((n : F) - 2) * ((n : F) - 3) * N a b ^ 2 :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => hinner a b hb
  rw [hstep]
  simp_rw [← Finset.mul_sum]
  congr 1
  unfold frobSq
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), hN.2 a]
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Helper: for row-sum-zero `N` with zero diagonal and `a ≠ b`, `∑_{c ∉ {a,b}} N_{ac} = -N_{ab}`. -/
private theorem sum_erase_pair_row {n : ℕ}
    (N : Fin n → Fin n → F) (hN : IsSymZero N) (hrow : ∀ i, rowSum N i = 0)
    {a b : Fin n} (hab : b ≠ a) :
    ∑ c ∈ (Finset.univ.erase a).erase b, N a c = - N a b := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ b⟩
  rw [Finset.sum_erase_eq_sub hb, Finset.sum_erase_eq_sub (Finset.mem_univ a)]
  change rowSum N a - N a a - N a b = - N a b
  rw [hrow a, hN.2 a]
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Term 2 (adjacent-edge product): `∑_{distinct} N_{ab} N_{ac} = -(n - 3) ‖N‖_F²`. -/
theorem distinctQuadSum_adj {n : ℕ} (hn : 3 ≤ n)
    (N : Fin n → Fin n → F) (hN : IsSymZero N) (hrow : ∀ i, rowSum N i = 0) :
    distinctQuadSum (fun a b c _ => N a b * N a c) =
      - ((n : F) - 3) * frobSq N := by
  unfold distinctQuadSum
  have hinner : ∀ a : Fin n, ∀ b ∈ Finset.univ.erase a,
      (∑ c ∈ (Finset.univ.erase a).erase b,
        ∑ _d ∈ ((Finset.univ.erase a).erase b).erase c, N a b * N a c) =
      - ((n : F) - 3) * N a b ^ 2 := by
    intro a b hb
    have hab : b ≠ a := (Finset.mem_erase.mp hb).1
    have hcard_ab : ((Finset.univ.erase a).erase b).card = n - 2 := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hd : ∀ c ∈ (Finset.univ.erase a).erase b,
        (∑ _d ∈ ((Finset.univ.erase a).erase b).erase c, N a b * N a c) =
        (((n : F) - 3) * N a b) * N a c := by
      intro c hc
      have hcard_abc : (((Finset.univ.erase a).erase b).erase c).card = n - 3 := by
        rw [Finset.card_erase_of_mem hc, hcard_ab]
        omega
      rw [Finset.sum_const, hcard_abc, nsmul_eq_mul]
      have hcast : ((n - 3 : ℕ) : F) = (n : F) - 3 := by
        rw [Nat.cast_sub hn]; norm_num
      rw [hcast, mul_assoc]
    rw [Finset.sum_congr rfl hd, ← Finset.mul_sum, sum_erase_pair_row N hN hrow hab]
    ring
  have hstep :
      (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        ∑ c ∈ (Finset.univ.erase a).erase b,
          ∑ _d ∈ ((Finset.univ.erase a).erase b).erase c, N a b * N a c) =
      ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, - ((n : F) - 3) * N a b ^ 2 :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => hinner a b hb
  rw [hstep]
  simp_rw [← Finset.mul_sum]
  congr 1
  unfold frobSq
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), hN.2 a]
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Term 3 (disjoint-edge product): `∑_{distinct} N_{ab} N_{cd} = 2 ‖N‖_F²`. -/
theorem distinctQuadSum_disj {n : ℕ}
    (N : Fin n → Fin n → F) (hN : IsSymZero N) (hrow : ∀ i, rowSum N i = 0) :
    distinctQuadSum (fun a b c d => N a b * N c d) = 2 * frobSq N := by
  unfold distinctQuadSum
  have hinner : ∀ a : Fin n, ∀ b ∈ Finset.univ.erase a,
      (∑ c ∈ (Finset.univ.erase a).erase b,
        ∑ d ∈ ((Finset.univ.erase a).erase b).erase c, N a b * N c d) =
      2 * N a b ^ 2 := by
    intro a b hb
    have hab : b ≠ a := (Finset.mem_erase.mp hb).1
    have hd : ∀ c ∈ (Finset.univ.erase a).erase b,
        (∑ d ∈ ((Finset.univ.erase a).erase b).erase c, N a b * N c d) =
        N a b * (- N c a - N c b) := by
      intro c hc
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_erase_eq_sub hc, hN.2 c, sub_zero]
      rw [Finset.sum_erase_eq_sub hb, Finset.sum_erase_eq_sub (Finset.mem_univ a)]
      change rowSum N c - N c a - N c b = - N c a - N c b
      rw [hrow c]
      ring
    rw [Finset.sum_congr rfl hd, ← Finset.mul_sum]
    have hcsum :
        (∑ c ∈ (Finset.univ.erase a).erase b, (- N c a - N c b)) = 2 * N a b := by
      have hsym : ∀ c ∈ (Finset.univ.erase a).erase b, - N c a - N c b = - N a c - N b c :=
        fun c _ => by rw [hN.1 c a, hN.1 c b]
      rw [Finset.sum_congr rfl hsym, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have h1 : ∑ c ∈ (Finset.univ.erase a).erase b, N a c = - N a b :=
        sum_erase_pair_row N hN hrow hab
      have h2 : ∑ c ∈ (Finset.univ.erase a).erase b, N b c = - N b a := by
        have hcomm : (Finset.univ.erase a).erase b = (Finset.univ.erase b).erase a :=
          Finset.erase_right_comm
        rw [hcomm]
        exact sum_erase_pair_row N hN hrow hab.symm
      rw [h1, h2, hN.1 b a]
      ring
    rw [hcsum]
    ring
  have hstep :
      (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        ∑ c ∈ (Finset.univ.erase a).erase b,
          ∑ d ∈ ((Finset.univ.erase a).erase b).erase c, N a b * N c d) =
      ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, 2 * N a b ^ 2 :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => hinner a b hb
  rw [hstep]
  simp_rw [← Finset.mul_sum]
  congr 1
  unfold frobSq
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), hN.2 a]
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Exact ordered Parseval-Schur identity for any `N ∈ Gₙ⊥` (`n ≥ 3`). -/
theorem parseval_schur_ordered_perp {n : ℕ} (hn : 3 ≤ n)
    (N : Fin n → Fin n → F) (hN : IsSymZero N) (hrow : ∀ i, rowSum N i = 0) :
    distinctQuadSum (fun a b c d => (delta4 N a b c d) ^ 2) =
      4 * ((n : F) - 1) * ((n : F) - 2) * frobSq N := by
  have hexp : ∀ a b c d : Fin n,
      (delta4 N a b c d) ^ 2 =
        (N a b ^ 2 + N c d ^ 2 + N a c ^ 2 + N b d ^ 2) +
        (2 * (N a b * N c d) + 2 * (N a c * N b d)) -
        2 * (N a b * N a c + N a b * N b d + N c d * N a c + N c d * N b d) := by
    intro a b c d; unfold delta4; ring
  have hsum :
      distinctQuadSum (fun a b c d => (delta4 N a b c d) ^ 2) =
        ((distinctQuadSum (fun a b _ _ => N a b ^ 2) +
          distinctQuadSum (fun _ _ c d => N c d ^ 2) +
          distinctQuadSum (fun a _ c _ => N a c ^ 2) +
          distinctQuadSum (fun _ b _ d => N b d ^ 2)) +
        (2 * distinctQuadSum (fun a b c d => N a b * N c d) +
          2 * distinctQuadSum (fun a b c d => N a c * N b d))) -
        2 * (distinctQuadSum (fun a b c _ => N a b * N a c) +
          distinctQuadSum (fun a b _ d => N a b * N b d) +
          distinctQuadSum (fun a _ c d => N c d * N a c) +
          distinctQuadSum (fun _ b c d => N c d * N b d)) := by
    simp_rw [hexp]
    rw [distinctQuadSum_sub, distinctQuadSum_add, distinctQuadSum_add, distinctQuadSum_add,
      distinctQuadSum_add, distinctQuadSum_add, distinctQuadSum_const_mul,
      distinctQuadSum_const_mul, distinctQuadSum_const_mul, distinctQuadSum_add,
      distinctQuadSum_add, distinctQuadSum_add]
  rw [hsum]
  -- Reduce every symmetric copy to the 3 canonical sums:
  have hd_cd : distinctQuadSum (fun _ _ c d => N c d ^ 2) =
      distinctQuadSum (fun a b _ _ => N a b ^ 2) :=
    distinctQuadSum_swap_pairs (fun a b _ _ => N a b ^ 2)
  have hd_ac : distinctQuadSum (fun a _ c _ => N a c ^ 2) =
      distinctQuadSum (fun a b _ _ => N a b ^ 2) :=
    distinctQuadSum_swap_bc (fun a b _ _ => N a b ^ 2)
  have hd_bd : distinctQuadSum (fun _ b _ d => N b d ^ 2) =
      distinctQuadSum (fun a b _ _ => N a b ^ 2) := by
    calc distinctQuadSum (fun _ b _ d => N b d ^ 2)
        = distinctQuadSum (fun _ _ c d => N c d ^ 2) :=
          distinctQuadSum_swap_bc (fun _ _ c d => N c d ^ 2)
      _ = distinctQuadSum (fun a b _ _ => N a b ^ 2) := hd_cd
  have hdisj2 : distinctQuadSum (fun a b c d => N a c * N b d) =
      distinctQuadSum (fun a b c d => N a b * N c d) :=
    distinctQuadSum_swap_bc (fun a b c d => N a b * N c d)
  have hadj2 : distinctQuadSum (fun a b _ d => N a b * N b d) =
      distinctQuadSum (fun a b c _ => N a b * N a c) := by
    have h1 : (fun a b (_ : Fin n) d => N a b * N b d) =
        (fun a b (_ : Fin n) d => N b a * N b d) := by
      funext a b _ d; rw [hN.1 a b]
    rw [h1]
    calc distinctQuadSum (fun a b _ d => N b a * N b d)
        = distinctQuadSum (fun a b _ d => N a b * N a d) :=
          distinctQuadSum_swap_ab (fun a b _ d => N a b * N a d)
      _ = distinctQuadSum (fun a b c _ => N a b * N a c) :=
          distinctQuadSum_swap_cd (fun a b c _ => N a b * N a c)
  have hadj3 : distinctQuadSum (fun a _ c d => N c d * N a c) =
      distinctQuadSum (fun a b c _ => N a b * N a c) := by
    have h1 : (fun a (_ : Fin n) c d => N c d * N a c) =
        (fun a (_ : Fin n) c d => N c d * N c a) := by
      funext a _ c d; rw [hN.1 a c]
    rw [h1]
    exact distinctQuadSum_swap_pairs (fun a b c _ => N a b * N a c)
  have hadj4 : distinctQuadSum (fun _ b c d => N c d * N b d) =
      distinctQuadSum (fun a b c _ => N a b * N a c) := by
    have h1 : (fun (_ : Fin n) b c d => N c d * N b d) =
        (fun (_ : Fin n) b c d => N d c * N d b) := by
      funext _ b c d; rw [hN.1 c d, hN.1 b d]
    rw [h1]
    calc distinctQuadSum (fun _ b c d => N d c * N d b)
        = distinctQuadSum (fun _ b c d => N c d * N c b) :=
          distinctQuadSum_swap_cd (fun _ b c d => N c d * N c b)
      _ = distinctQuadSum (fun a b _ d => N a b * N a d) :=
          distinctQuadSum_swap_pairs (fun a b _ d => N a b * N a d)
      _ = distinctQuadSum (fun a b c _ => N a b * N a c) :=
          distinctQuadSum_swap_cd (fun a b c _ => N a b * N a c)
  rw [hd_cd, hd_ac, hd_bd, hdisj2, hadj2, hadj3, hadj4]
  rw [distinctQuadSum_diag_sq hn N hN, distinctQuadSum_adj hn N hN hrow,
    distinctQuadSum_disj N hN hrow]
  ring

/-- **Bridge Theorem B(2a): General-`n` Ordered Parseval-Schur Identity (ALL `n ≥ 4`).** -/
theorem parseval_schur_ordered {n : ℕ} (hn : 4 ≤ n)
    (M : Fin n → Fin n → F) (hM : IsSymZero M) :
    distinctQuadSum (fun a b c d => (delta4 M a b c d) ^ 2) =
      4 * ((n : F) - 1) * ((n : F) - 2) * frobSq (gaugePerp M) := by
  have h3 : 3 ≤ n := by omega
  have heq :
      distinctQuadSum (fun a b c d => (delta4 M a b c d) ^ 2) =
      distinctQuadSum (fun a b c d => (delta4 (gaugePerp M) a b c d) ^ 2) := by
    rw [distinctQuadSum_eq_ite, distinctQuadSum_eq_ite]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    split_ifs with h
    · rcases h with ⟨hab, hac, _, _, hbd, hcd⟩
      have hd := delta4_sub_gauge M (gaugeProjPotential M) hab hac hbd hcd
      exact congrArg (· ^ 2) hd.symm
    · rfl
  rw [heq]
  exact parseval_schur_ordered_perp h3 (gaugePerp M)
    (gaugePerp_isSymZero M hM) (rowSum_gaugePerp h3 M)

/-- **Bridge Theorem B(1): Exact Kernel Characterization `ker(Δ₄) = Gₙ` for ALL `n ≥ 4`.**
A symmetric zero-diagonal matrix `M ∈ Sym₀(Fⁿ)` (`n ≥ 4`) lies in `ker(Δ₄)` if and only if
there exists a site potential `φ : Fin n → F` with `M_{ij} = φ_i + φ_j` for all `i ≠ j`. -/
theorem kerDelta4_iff_inGauge {n : ℕ} (hn : 4 ≤ n)
    (M : Fin n → Fin n → F) (hM : IsSymZero M) :
    InKerDelta4 M ↔ InGauge M := by
  constructor
  · intro hker
    have hlhs : distinctQuadSum (fun a b c d => (delta4 M a b c d) ^ 2) = 0 := by
      rw [distinctQuadSum_eq_ite]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
      split_ifs with h
      · rcases h with ⟨hab, hac, had, hbc, hbd, hcd⟩
        rw [hker a b c d hab hac had hbc hbd hcd]
        ring
      · rfl
    have hparseval := parseval_schur_ordered hn M hM
    rw [hlhs] at hparseval
    have hpos : (0 : F) < 4 * ((n : F) - 1) * ((n : F) - 2) := by
      have hnF : (4 : F) ≤ (n : F) := by exact_mod_cast hn
      nlinarith
    have hfrob : frobSq (gaugePerp M) = 0 := by
      have hne : (4 * ((n : F) - 1) * ((n : F) - 2)) ≠ 0 := ne_of_gt hpos
      exact (mul_eq_zero.mp hparseval.symm).resolve_left hne
    have hzero : ∀ i j : Fin n, gaugePerp M i j = 0 := by
      intro i j
      have h1 : ∀ i' ∈ (Finset.univ : Finset (Fin n)),
          (∑ j' : Fin n, gaugePerp M i' j' ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
          Finset.sum_nonneg (fun j' _ => sq_nonneg _))).mp hfrob
      have h2 : ∀ j' ∈ (Finset.univ : Finset (Fin n)),
          gaugePerp M i j' ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg _)).mp (h1 i (Finset.mem_univ i))
      exact sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j))
    refine ⟨gaugeProjPotential M, fun i j hij => ?_⟩
    have h0 := hzero i j
    unfold gaugePerp gaugeProj gaugeMatrix at h0
    simp only [hij, ↓reduceIte] at h0
    exact sub_eq_zero.mp h0
  · exact gauge_mem_kerDelta4 M

/-! ### Exact Unordered 4-Subset / 3-Pairings Parseval-Schur Identity (`n ≥ 4` and `n = 4`) -/

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Exact factor-of-8 identity on a single 4-element set (24 ordered 4-tuples = 8 × 3 pairings). -/
theorem distinctQuadSum_fin4_eq_eight_mul (g : Fin 4 → Fin 4 → F)
    (hsym : ∀ i j, g i j = g j i) :
    distinctQuadSum (fun a b c d => (delta4 g a b c d) ^ 2) =
      8 * threePairingsSq g 0 1 2 3 := by
  rw [distinctQuadSum_eq_ite]
  simp only [Fin.sum_univ_four, delta4, threePairingsSq]
  -- Normalize all pairs `g j i` with `j > i` to `g i j` using symmetry
  have s10 : g 1 0 = g 0 1 := hsym 1 0
  have s20 : g 2 0 = g 0 2 := hsym 2 0
  have s30 : g 3 0 = g 0 3 := hsym 3 0
  have s21 : g 2 1 = g 1 2 := hsym 2 1
  have s31 : g 3 1 = g 1 3 := hsym 3 1
  have s32 : g 3 2 = g 2 3 := hsym 3 2
  simp only [ne_eq, Fin.isValue, Fin.reduceEq, not_true_eq_false, not_false_eq_true,
    and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add,
    s10, s20, s30, s21, s31, s32]
  ring

/-- Sum of `threePairingsSq` over all strictly increasing quadruples `a < b < c < d` in `Fin n`. -/
def unorderedDelta4Sq {n : ℕ} (M : Fin n → Fin n → F) : F :=
  ∑ a : Fin n,
    ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
      ∑ c ∈ Finset.univ.filter (fun c : Fin n => b < c),
        ∑ d ∈ Finset.univ.filter (fun d : Fin n => c < d),
          threePairingsSq M a b c d

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Helper: every strictly increasing 4-tuple on `Fin n` corresponds bijectively to a 4-element
subset `S ∈ univ.powersetCard 4`, and every ordered distinct 4-tuple on `S` is a distinct 4-tuple
of `Fin 4` pulled back along `S.orderEmbOfFin`. -/
theorem distinctQuadSum_eq_eight_mul_unordered {n : ℕ}
    (M : Fin n → Fin n → F) (hM : IsSymZero M) :
    distinctQuadSum (fun a b c d => (delta4 M a b c d) ^ 2) =
      8 * unorderedDelta4Sq M := by
  -- Express both sides as sums over 4-element subsets `S ∈ powersetCard 4 univ`.
  let P4 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 4
  -- Step 1: Group `distinctQuadSum` by the 4-element image `{a, b, c, d}`.
  have hLHS :
      distinctQuadSum (fun a b c d => (delta4 M a b c d) ^ 2) =
      ∑ S ∈ P4,
        distinctQuadSum (fun i j k l : Fin 4 =>
          if hS : S.card = 4 then
            let e := S.orderEmbOfFin hS
            (delta4 M (e i) (e j) (e k) (e l)) ^ 2
          else 0) := by
    let Q := ((Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter
      (fun q => q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
                q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2))
    have hQ : distinctQuadSum (fun a b c d => (delta4 M a b c d) ^ 2) =
        ∑ q ∈ Q, (delta4 M q.1 q.2.1 q.2.2.1 q.2.2.2) ^ 2 := by
      rw [distinctQuadSum_eq_ite]
      simp only [Q, Finset.sum_filter, Fintype.sum_prod_type]
    rw [hQ]
    let supp : Fin n × Fin n × Fin n × Fin n → Finset (Fin n) :=
      fun q => {q.1, q.2.1, q.2.2.1, q.2.2.2}
    have hmaps : ∀ q ∈ Q, supp q ∈ P4 := by
      intro ⟨a, b, c, d⟩ hq
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hab, hac, had, hbc, hbd, hcd⟩
      simp only [P4, Finset.mem_powersetCard, Finset.subset_univ, true_and, supp]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcd]
      · simp [hbc, hbd]
      · simp [hab, hac, had]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
    let e : Fin 4 ↪o Fin n := S.orderEmbOfFin hcard
    -- Match the fiber `{q ∈ Q | supp q = S}` bijectively with distinct 4-tuples of `Fin 4`.
    let Q4 := ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)).filter
      (fun q => q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
                q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2))
    have hR :
        distinctQuadSum (fun i j k l : Fin 4 =>
          if hS' : S.card = 4 then
            let e' := S.orderEmbOfFin hS'
            (delta4 M (e' i) (e' j) (e' k) (e' l)) ^ 2
          else 0) =
        ∑ q ∈ Q4, (delta4 M (e q.1) (e q.2.1) (e q.2.2.1) (e q.2.2.2)) ^ 2 := by
      rw [distinctQuadSum_eq_ite]
      simp only [hcard, ↓reduceDIte, Q4, Finset.sum_filter, Fintype.sum_prod_type]
      rfl
    rw [hR]
    symm
    refine Finset.sum_nbij (fun q => (e q.1, e q.2.1, e q.2.2.1, e q.2.2.2)) ?_ ?_ ?_ ?_
    · intro ⟨i, j, k, l⟩ hq
      simp only [Q4, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hij, hik, hil, hjk, hjl, hkl⟩
      have he_inj : Function.Injective e := e.injective
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨he_inj.ne hij, he_inj.ne hik, he_inj.ne hil,
          he_inj.ne hjk, he_inj.ne hjl, he_inj.ne hkl⟩
      · apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact S.orderEmbOfFin_mem hcard _
        · rw [hcard]
          dsimp only [supp]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [he_inj.ne hkl]
          · simp [he_inj.ne hjk, he_inj.ne hjl]
          · simp [he_inj.ne hij, he_inj.ne hik, he_inj.ne hil]
    · intro ⟨i₁, j₁, k₁, l₁⟩ _ ⟨i₂, j₂, k₂, l₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h1, h2, h3, h4⟩
      exact Prod.ext (e.injective h1) (Prod.ext (e.injective h2) (Prod.ext (e.injective h3) (e.injective h4)))
    · intro ⟨a, b, c, d⟩ hmem
      rcases Finset.mem_filter.mp hmem with ⟨hq, hsupp⟩
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hab, hac, had, hbc, hbd, hcd⟩
      have haS : a ∈ S := by rw [← hsupp]; simp [supp]
      have hbS : b ∈ S := by rw [← hsupp]; simp [supp]
      have hcS : c ∈ S := by rw [← hsupp]; simp [supp]
      have hdS : d ∈ S := by rw [← hsupp]; simp [supp]
      have hrange : ∀ x ∈ S, ∃ i : Fin 4, e i = x := by
        intro x hx
        have hmem_range : x ∈ Set.range (S.orderEmbOfFin hcard) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        exact hmem_range
      obtain ⟨i, hi⟩ := hrange a haS
      obtain ⟨j, hj⟩ := hrange b hbS
      obtain ⟨k, hk⟩ := hrange c hcS
      obtain ⟨l, hl⟩ := hrange d hdS
      refine ⟨(i, j, k, l), ?_, by simp [hi, hj, hk, hl]⟩
      simp only [Finset.mem_coe, Q4, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h
      · exact hab (hi.symm.trans hj)
      · exact hac (hi.symm.trans hk)
      · exact had (hi.symm.trans hl)
      · exact hbc (hj.symm.trans hk)
      · exact hbd (hj.symm.trans hl)
      · exact hcd (hk.symm.trans hl)
    · intro _ _; rfl
  -- Step 2: Apply the Fin 4 factor-of-8 lemma to each 4-element subset `S`.
  have hMid :
      (∑ S ∈ P4,
        distinctQuadSum (fun i j k l : Fin 4 =>
          if hS : S.card = 4 then
            let e := S.orderEmbOfFin hS
            (delta4 M (e i) (e j) (e k) (e l)) ^ 2
          else 0)) =
      8 * ∑ S ∈ P4,
        if hS : S.card = 4 then
          let e := S.orderEmbOfFin hS
          threePairingsSq M (e 0) (e 1) (e 2) (e 3)
        else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
    simp only [hcard, ↓reduceDIte]
    let e := S.orderEmbOfFin hcard
    exact distinctQuadSum_fin4_eq_eight_mul (fun i j => M (e i) (e j))
      (fun i j => hM.1 (e i) (e j))
  -- Step 3: Bijection between `P4` and strictly increasing quadruples `a < b < c < d`.
  have hRHS :
      (∑ S ∈ P4,
        if hS : S.card = 4 then
          let e := S.orderEmbOfFin hS
          threePairingsSq M (e 0) (e 1) (e 2) (e 3)
        else 0) =
      unorderedDelta4Sq M := by
    let Inc4 := ((Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter
      (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2))
    have hInc : unorderedDelta4Sq M =
        ∑ q ∈ Inc4, threePairingsSq M q.1 q.2.1 q.2.2.1 q.2.2.2 := by
      unfold unorderedDelta4Sq
      simp only [Inc4, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a < b
      · simp only [hab, ↓reduceIte, true_and]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hbc : b < c
        · simp only [hbc, ↓reduceIte, true_and]
        · simp [hbc]
      · simp [hab]
    rw [hInc]
    symm
    refine Finset.sum_nbij (fun q => ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin n))) ?_ ?_ ?_ ?_
    · intro ⟨a, b, c, d⟩ hq
      simp only [Inc4, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hab, hbc, hcd⟩
      simp only [P4, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [ne_of_lt hcd]
      · simp [ne_of_lt hbc, ne_of_lt (lt_trans hbc hcd)]
      · simp [ne_of_lt hab, ne_of_lt (lt_trans hab hbc),
          ne_of_lt (lt_trans (lt_trans hab hbc) hcd)]
    · intro ⟨a₁, b₁, c₁, d₁⟩ h1 ⟨a₂, b₂, c₂, d₂⟩ h2 hset
      simp only [Finset.mem_coe, Inc4, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨hab1, hbc1, hcd1⟩
      rcases h2 with ⟨hab2, hbc2, hcd2⟩
      dsimp only at hset
      have hmem : ∀ x, x ∈ ({a₁, b₁, c₁, d₁} : Finset (Fin n)) →
          x = a₂ ∨ x = b₂ ∨ x = c₂ ∨ x = d₂ := by
        intro x hx
        rw [hset] at hx
        simpa using hx
      have ha1 := hmem a₁ (by simp)
      have hb1 := hmem b₁ (by simp)
      have hc1 := hmem c₁ (by simp)
      have hd1 := hmem d₁ (by simp)
      rcases ha1 with ha1 | ha1 | ha1 | ha1 <;>
      rcases hb1 with hb1 | hb1 | hb1 | hb1 <;>
      rcases hc1 with hc1 | hc1 | hc1 | hc1 <;>
      rcases hd1 with hd1 | hd1 | hd1 | hd1 <;>
      first
      | (subst ha1; subst hb1; subst hc1; subst hd1; rfl)
      | (exfalso; rw [ha1] at hab1; rw [hb1] at hab1 hbc1; rw [hc1] at hbc1 hcd1; rw [hd1] at hcd1; omega)
    · intro S hS
      have hcard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
      let e := S.orderEmbOfFin hcard
      refine ⟨(e 0, e 1, e 2, e 3), ?_, ?_⟩
      · simp only [Finset.mem_coe, Inc4, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e.strictMono (by decide), e.strictMono (by decide), e.strictMono (by decide)⟩
      · apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact S.orderEmbOfFin_mem hcard _
        · rw [hcard]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [e.injective.ne (by decide : (2 : Fin 4) ≠ 3)]
          · simp [e.injective.ne (by decide : (1 : Fin 4) ≠ 2),
              e.injective.ne (by decide : (1 : Fin 4) ≠ 3)]
          · simp [e.injective.ne (by decide : (0 : Fin 4) ≠ 1),
              e.injective.ne (by decide : (0 : Fin 4) ≠ 2),
              e.injective.ne (by decide : (0 : Fin 4) ≠ 3)]
    · intro ⟨a, b, c, d⟩ hq
      simp only [Inc4, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hab, hbc, hcd⟩
      have hcard : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ne_of_lt hcd]
        · simp [ne_of_lt hbc, ne_of_lt (lt_trans hbc hcd)]
        · simp [ne_of_lt hab, ne_of_lt (lt_trans hab hbc),
            ne_of_lt (lt_trans (lt_trans hab hbc) hcd)]
      simp only [hcard, ↓reduceDIte]
      -- Identify `orderEmbOfFin` values with `(a, b, c, d)`.
      let S : Finset (Fin n) := {a, b, c, d}
      let e := S.orderEmbOfFin hcard
      have hmem0 : e 0 ∈ S := S.orderEmbOfFin_mem hcard 0
      have hmem1 : e 1 ∈ S := S.orderEmbOfFin_mem hcard 1
      have hmem2 : e 2 ∈ S := S.orderEmbOfFin_mem hcard 2
      have hmem3 : e 3 ∈ S := S.orderEmbOfFin_mem hcard 3
      have he01 : e 0 < e 1 := e.strictMono (by decide)
      have he12 : e 1 < e 2 := e.strictMono (by decide)
      have he23 : e 2 < e 3 := e.strictMono (by decide)
      have heq : e 0 = a ∧ e 1 = b ∧ e 2 = c ∧ e 3 = d := by
        have hS4 : ∀ x ∈ S, x = a ∨ x = b ∨ x = c ∨ x = d := by
          intro x hx; simpa [S] using hx
        rcases hS4 _ hmem0 with h0 | h0 | h0 | h0 <;>
        rcases hS4 _ hmem1 with h1 | h1 | h1 | h1 <;>
        rcases hS4 _ hmem2 with h2 | h2 | h2 | h2 <;>
        rcases hS4 _ hmem3 with h3 | h3 | h3 | h3 <;>
        first
        | exact ⟨h0, h1, h2, h3⟩
        | (exfalso; rw [h0] at he01; rw [h1] at he01 he12; rw [h2] at he12 he23; rw [h3] at he23; omega)
      rcases heq with ⟨h0, h1, h2, h3⟩
      rw [h0, h1, h2, h3]
  rw [hLHS, hMid, hRHS]

/-- **Bridge Theorem B(2b): General-`n` Unordered Parseval-Schur Identity (ALL `n ≥ 4`).**
`∑_{a < b < c < d} ∑_{3 pairings} (Δ₄ M)² = (n - 1)(n - 2) ‖M - Π_{Gₙ}(M)‖_edge²`. -/
theorem parseval_schur_unordered {n : ℕ} (hn : 4 ≤ n)
    (M : Fin n → Fin n → F) (hM : IsSymZero M) :
    unorderedDelta4Sq M = ((n : F) - 1) * ((n : F) - 2) * edgeNormSq (gaugePerp M) := by
  have hord := parseval_schur_ordered hn M hM
  rw [distinctQuadSum_eq_eight_mul_unordered M hM,
    frobSq_eq_two_mul_edgeNormSq (gaugePerp M) (gaugePerp_isSymZero M hM)] at hord
  linarith

/-- **Bridge Theorem B(2c): Exact `n = 4` Parseval Identity.**
`∑_{3 pairings} (Δ₄ M)² = 6 ‖M - Π_{G₄}(M)‖_edge²`. -/
theorem parseval_n4 (M : Fin 4 → Fin 4 → F) (hM : IsSymZero M) :
    threePairingsSq M 0 1 2 3 = 6 * edgeNormSq (gaugePerp M) := by
  have h := parseval_schur_unordered (n := 4) (le_refl 4) M hM
  have hunord : unorderedDelta4Sq M = threePairingsSq M 0 1 2 3 := by
    unfold unorderedDelta4Sq
    simp [Fin.sum_univ_four, Finset.sum_filter]
  rw [hunord] at h
  norm_num at h
  exact h

end GeneralParseval

/-! ### Bridge Theorem B(3): Coupled Schur-Complement Instability Lift -/

section SchurComplement

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Exact block quadratic completion of the square:
`D x² + 2 B x y + A y² = A (y + B x / A)² + (D - B² / A) x²`. -/
theorem schur_complement_square_completion {D B A x y : F} (hA : A ≠ 0) :
    D * x ^ 2 + 2 * B * x * y + A * y ^ 2 =
      A * (y + B * x / A) ^ 2 + (D - B ^ 2 / A) * x ^ 2 := by
  field_simp [hA]
  ring

/-- **Bridge Theorem B(3): Coupled Instability Lift.**
Even when both diagonal blocks are benign (`D = 0 ≥ 0`, `A > 0`), any nonzero cross-coupling
`B ≠ 0` forces a strictly negative coupled quadratic value `-(B² / A) x² < 0` at `y = -B x / A`. -/
theorem schur_complement_instability {B A x : F} (hA : 0 < A) (hB : B ≠ 0) (hx : x ≠ 0) :
    let y : F := -(B * x / A)
    0 * x ^ 2 + 2 * B * x * y + A * y ^ 2 = -(B ^ 2 / A) * x ^ 2 ∧
    0 * x ^ 2 + 2 * B * x * y + A * y ^ 2 < 0 := by
  intro y
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have heq : 0 * x ^ 2 + 2 * B * x * y + A * y ^ 2 = -(B ^ 2 / A) * x ^ 2 := by
    dsimp only [y]
    field_simp [hA_ne]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero hB
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hdiv : 0 < B ^ 2 / A := div_pos hB2 hA
  have hprod : 0 < (B ^ 2 / A) * x ^ 2 := mul_pos hdiv hx2
  linarith

end SchurComplement

end ArchitectureOfWalls.BridgeB
