import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Bridge Theorem C: 1-Bit Agreement Variance Collapse, `C₅` Tensor-Square Cover & Staircase Plateau

**Authors:** Jason Gray and Nick Etz (formalized in Lean 4.36.0 with AI assistance).
**Source:** *The Architecture of Walls*, Chapter 5 §5.3 (Bridge Theorem C).

We prove:
1. `agreement_variance_identity`: For ANY commutative ring `R`, finite index set `s`, weights `w`
   with `∑ i ∈ s, w i = 1`, and values `p`, letting `pbar := ∑ i ∈ s, w i * p i`:
   `∑ i ∈ s, w i * (p i ^ 2 + (1 - p i) ^ 2) - (pbar ^ 2 + (1 - pbar) ^ 2) = 2 * ∑ i ∈ s, w i * (p i - pbar) ^ 2`.
2. `agreement_discrepancy_nonneg` and `agreement_discrepancy_eq_zero_iff`: Over any strictly
   ordered commutative ring (in particular `ℝ` and `ℚ`), with `w i ≥ 0` and `∑ w i = 1`, the
   1-bit agreement discrepancy is `≥ 0` and vanishes iff `p i = pbar` on the support `{i ∈ s | w i ≠ 0}`.
3. `c5Sq_cover_two_mul_ge_fifteen`, `c5Sq_cover_card_ge_eight`, and `c5Sq_cover8_witness`:
   Exact `C₅` tensor-square cover lower bound `2 * m ≥ 15 → m ≥ 8` and explicit 8-element cover
   witness `{(0,0),(0,2),(1,4),(2,0),(2,2),(3,4),(4,1),(4,3)}`, establishing strict
   submultiplicativity `m_min(C₅^{⊗2}) = 8 < 9 = m_min(C₅)^2`.
4. `staircase_plateau_3_2`: Exact `(8, 4, 4, 2)` staircase plateau at `k = 7, 8, 9, 10` for
   `(m, r) = (3, 2)`.
-/

namespace ArchitectureOfWalls.BridgeC

/-! ### Part 1: 1-Bit Agreement Variance Collapse -/

section AgreementVariance

/-- **Bridge Theorem C(3a): Exact Algebraic 1-Bit Agreement Variance Identity.**
For any commutative ring `R` and any finite weighted ensemble `(s, w, p)` with `∑ i ∈ s, w i = 1`,
`∑ w_i (p_i² + (1 - p_i)²) - (p̄² + (1 - p̄)²) = 2 ∑ w_i (p_i - p̄)²`. -/
theorem agreement_variance_identity {ι R : Type*} [CommRing R]
    (s : Finset ι) (w p : ι → R) (hw : ∑ i ∈ s, w i = 1) :
    let pbar : R := ∑ i ∈ s, w i * p i
    (∑ i ∈ s, w i * (p i ^ 2 + (1 - p i) ^ 2)) - (pbar ^ 2 + (1 - pbar) ^ 2) =
      2 * ∑ i ∈ s, w i * (p i - pbar) ^ 2 := by
  intro pbar
  have hL :
      ∑ i ∈ s, w i * (p i ^ 2 + (1 - p i) ^ 2) =
        2 * (∑ i ∈ s, w i * p i ^ 2) - 2 * pbar + 1 := by
    have hpt : ∀ i ∈ s, w i * (p i ^ 2 + (1 - p i) ^ 2) =
        2 * (w i * p i ^ 2) - 2 * (w i * p i) + w i := fun i _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hw]
  have hR :
      ∑ i ∈ s, w i * (p i - pbar) ^ 2 =
        (∑ i ∈ s, w i * p i ^ 2) - pbar ^ 2 := by
    have hpt : ∀ i ∈ s, w i * (p i - pbar) ^ 2 =
        w i * p i ^ 2 - (2 * pbar) * (w i * p i) + pbar ^ 2 * w i := fun i _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hw]
    change (∑ i ∈ s, w i * p i ^ 2) - 2 * pbar * pbar + pbar ^ 2 * 1 =
      (∑ i ∈ s, w i * p i ^ 2) - pbar ^ 2
    ring
  rw [hL, hR]
  ring

/-- **Bridge Theorem C(3b): Nonnegativity of the 1-Bit Agreement Discrepancy.** -/
theorem agreement_discrepancy_nonneg {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R]
    (s : Finset ι) (w p : ι → R)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) :
    let pbar : R := ∑ i ∈ s, w i * p i
    0 ≤ (∑ i ∈ s, w i * (p i ^ 2 + (1 - p i) ^ 2)) - (pbar ^ 2 + (1 - pbar) ^ 2) := by
  intro pbar
  rw [agreement_variance_identity s w p hw_sum]
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw_nonneg i hi) (sq_nonneg _))

/-- **Bridge Theorem C(3c): Exact Collapse Characterization.**
The 1-bit agreement discrepancy vanishes if and only if `p i = pbar` on the entire support
`{i ∈ s | w i ≠ 0}` of the distribution. -/
theorem agreement_discrepancy_eq_zero_iff {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R]
    (s : Finset ι) (w p : ι → R)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) :
    let pbar : R := ∑ i ∈ s, w i * p i
    ∑ i ∈ s, w i * (p i ^ 2 + (1 - p i) ^ 2) = pbar ^ 2 + (1 - pbar) ^ 2 ↔
      ∀ i ∈ s, w i ≠ 0 → p i = pbar := by
  intro pbar
  have hsub :
      (∑ i ∈ s, w i * (p i ^ 2 + (1 - p i) ^ 2) = pbar ^ 2 + (1 - pbar) ^ 2) ↔
        (∑ i ∈ s, w i * (p i ^ 2 + (1 - p i) ^ 2)) - (pbar ^ 2 + (1 - pbar) ^ 2) = 0 :=
    sub_eq_zero.symm
  rw [hsub, agreement_variance_identity s w p hw_sum]
  have h2ne : (2 : R) ≠ 0 := by norm_num
  rw [mul_eq_zero, or_iff_right h2ne]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (hw_nonneg i hi) (sq_nonneg _))]
  constructor
  · intro hall i hi hwi
    have h0 := hall i hi
    rcases mul_eq_zero.mp h0 with hzero | hsq
    · exact absurd hzero hwi
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hconst i hi
    by_cases hwi : w i = 0
    · simp [hwi]
    · simp [hconst i hi hwi, pbar]

end AgreementVariance

/-! ### Part 2: Cyclic Pentagon `C₅` and Tensor-Square `C₅^{⊗2}` Cover -/

section C5TensorCover

/-- Single column block `{c, c + 1}` of the cyclic pentagon `C₅` on `Fin 5`. -/
def c5Block (c : Fin 5) : Finset (Fin 5) :=
  {c, c + 1}

theorem c5Block_card (c : Fin 5) : (c5Block c).card = 2 := by
  revert c
  decide

/-- A World-First cover of `C₅`. -/
def IsC5Cover (S : Finset (Fin 5)) : Prop :=
  ∀ x : Fin 5, ∃ c ∈ S, x ∈ c5Block c

/-- Exact lower bound `m_min(C₅) ≥ 3`. -/
theorem c5_cover_card_ge_three (S : Finset (Fin 5)) (hS : IsC5Cover S) :
    3 ≤ S.card := by
  have hsub : (Finset.univ : Finset (Fin 5)) ⊆ S.biUnion c5Block := by
    intro x _
    rw [Finset.mem_biUnion]
    exact hS x
  have hcard : 5 ≤ (S.biUnion c5Block).card := by
    simpa using Finset.card_le_card hsub
  have hbi : (S.biUnion c5Block).card ≤ ∑ c ∈ S, (c5Block c).card :=
    Finset.card_biUnion_le
  have hsum : (∑ c ∈ S, (c5Block c).card) = 2 * S.card := by
    simp [c5Block_card, Finset.sum_const, mul_comm]
  omega

/-- Explicit 3-cover witness for `C₅`, establishing `m_min(C₅) = 3`. -/
def c5Cover3 : Finset (Fin 5) := {0, 2, 4}

theorem c5_cover3_witness : c5Cover3.card = 3 ∧ IsC5Cover c5Cover3 := by
  unfold IsC5Cover
  decide

/-- Tensor-square `2 × 2` block `{a, a + 1} × {b, b + 1}` on `Fin 5 × Fin 5`. -/
def c5SqBlock (p : Fin 5 × Fin 5) : Finset (Fin 5 × Fin 5) :=
  c5Block p.1 ×ˢ c5Block p.2

/-- A World-First cover of the tensor square `C₅^{⊗2}`. -/
def IsC5SqCover (S : Finset (Fin 5 × Fin 5)) : Prop :=
  ∀ x : Fin 5 × Fin 5, ∃ p ∈ S, x ∈ c5SqBlock p

/-- **Bridge Theorem C(1a): Exact Double-Counting Lower Bound `2m ≥ 15`.**
Every cover `S` of `C₅^{⊗2}` satisfies `15 ≤ 2 * S.card`. -/
theorem c5Sq_cover_two_mul_ge_fifteen (S : Finset (Fin 5 × Fin 5)) (hS : IsC5SqCover S) :
    15 ≤ 2 * S.card := by
  have hrow : ∀ r : Fin 5, 3 ≤ (S.filter (fun p => r ∈ c5Block p.1)).card := by
    intro r
    let Sr := S.filter (fun p => r ∈ c5Block p.1)
    have hcov : IsC5Cover (Sr.image Prod.snd) := by
      intro y
      obtain ⟨p, hpS, hmem⟩ := hS (r, y)
      rcases Finset.mem_product.mp hmem with ⟨hr, hy⟩
      refine ⟨p.2, Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mpr ⟨hpS, hr⟩), hy⟩
    have h3 : 3 ≤ (Sr.image Prod.snd).card := c5_cover_card_ge_three _ hcov
    exact h3.trans Finset.card_image_le
  have hsum_ge : 15 ≤ ∑ r : Fin 5, (S.filter (fun p => r ∈ c5Block p.1)).card := by
    calc 15 = ∑ _r : Fin 5, 3 := by decide
      _ ≤ ∑ r : Fin 5, (S.filter (fun p => r ∈ c5Block p.1)).card :=
        Finset.sum_le_sum (fun r _ => hrow r)
  have hdouble :
      (∑ r : Fin 5, (S.filter (fun p => r ∈ c5Block p.1)).card) = 2 * S.card := by
    have h1 : ∀ r : Fin 5, (S.filter (fun p => r ∈ c5Block p.1)).card =
        ∑ p ∈ S, if r ∈ c5Block p.1 then 1 else 0 := by
      intro r
      rw [Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ p ∈ S, (∑ r : Fin 5, if r ∈ c5Block p.1 then 1 else 0) = 2 := by
      intro p _
      rw [← Finset.card_filter]
      have hfilt : (Finset.univ.filter (fun r : Fin 5 => r ∈ c5Block p.1)) = c5Block p.1 := by
        ext r; simp
      rw [hfilt, c5Block_card]
    rw [Finset.sum_congr rfl h2]
    simp [Finset.sum_const, mul_comm]
  omega

/-- **Bridge Theorem C(1b): Exact Tensor-Square Cover Lower Bound `m ≥ 8`.** -/
theorem c5Sq_cover_card_ge_eight (S : Finset (Fin 5 × Fin 5)) (hS : IsC5SqCover S) :
    8 ≤ S.card := by
  have h := c5Sq_cover_two_mul_ge_fifteen S hS
  omega

/-- Explicit 8-element cover witness for `C₅^{⊗2}`. -/
def c5SqCover8 : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 2), (1, 4), (2, 0), (2, 2), (3, 4), (4, 1), (4, 3)}

/-- **Bridge Theorem C(1c): Exact Attainment `m_min(C₅^{⊗2}) = 8 < 9 = m_min(C₅)²`.** -/
theorem c5Sq_cover8_witness :
    c5SqCover8.card = 8 ∧ IsC5SqCover c5SqCover8 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨a, b⟩
  revert a b
  decide

end C5TensorCover

/-! ### Part 3: Exact Block-Credit Staircase Plateau for `(m, r) = (3, 2)` -/

section StaircasePlateau

/-- Block-credit admissibility predicate: `L` credit rounds suffice for `(m, r, k)`
when `2k > 2m + 2r + 2` and `2^L (2k - 2m - 2r - 2) ≥ k - 2`. -/
def creditOK (m r k L : ℕ) : Prop :=
  2 * m + 2 * r + 2 < 2 * k ∧ k - 2 ≤ 2 ^ L * (2 * k - 2 * m - 2 * r - 2)

/-- `L` is the minimal admissible credit round count, yielding exponent `E(k) = 2^(L+1)`. -/
def IsMinCreditRound (m r k L : ℕ) : Prop :=
  creditOK m r k L ∧ ∀ L' < L, ¬ creditOK m r k L'

/-- **Bridge Theorem C(2): Exact `(8, 4, 4, 2)` Staircase Plateau for `(m, r) = (3, 2)`.**
At `k = 6` no credit round works; at `k = 7` minimal `L = 2` (`E = 8`);
at BOTH `k = 8` AND `k = 9` minimal `L = 1` (`E = 4`, exact flat plateau);
at `k = 10` minimal `L = 0` (`E = 2`). -/
theorem staircase_plateau_3_2 :
    (∀ L, ¬ creditOK 3 2 6 L) ∧
    IsMinCreditRound 3 2 7 2 ∧
    IsMinCreditRound 3 2 8 1 ∧
    IsMinCreditRound 3 2 9 1 ∧
    IsMinCreditRound 3 2 10 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L ⟨h, _⟩; omega
  · refine ⟨⟨by omega, by norm_num⟩, fun L' hL' => ?_⟩
    interval_cases L' <;> norm_num [creditOK]
  · refine ⟨⟨by omega, by norm_num⟩, fun L' hL' => ?_⟩
    interval_cases L'; norm_num [creditOK]
  · refine ⟨⟨by omega, by norm_num⟩, fun L' hL' => ?_⟩
    interval_cases L'; norm_num [creditOK]
  · exact ⟨⟨by omega, by norm_num⟩, fun L' hL' => by omega⟩

end StaircasePlateau

end ArchitectureOfWalls.BridgeC
