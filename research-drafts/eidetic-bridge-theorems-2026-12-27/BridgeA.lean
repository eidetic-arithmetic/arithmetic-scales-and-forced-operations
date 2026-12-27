import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bridge Theorem A: Defeating-Hypergraph Size Cap & Fano Plane `PG(2, 2)`

**Authors:** Jason Gray and Nick Etz (formalized in Lean 4.36.0 with AI assistance).
**Source:** *The Architecture of Walls*, Chapter 5 §5.1 (Bridge Theorem A).

We prove:
1. `minimalDefeating_card_le`: Every inclusion-minimal defeating group `e` (whose admissible
   action sets have empty intersection inside finite action library `Aset`, while every proper
   subset retains a common admissible action) satisfies `e.card ≤ Aset.card`.
2. `simplex_isMinimalDefeating` & `simplex_proper_subset_nonempty`: Exact `n`-element simplex
   witness where every proper subset shares a valid action yet the global intersection is empty.
3. Exact Fano plane `PG(2, 2)` theorem on `Fin 7`:
   - `fanoLines_card`: 7 lines;
   - `fanoLines_card_three`: every line has size 3;
   - `fanoLines_pairwise_inter_card_one`: every pair of distinct lines intersects in 1 point
     (and every pair of lines has nonempty intersection);
   - `fanoLines_global_inter_empty`: the global intersection of all 7 lines is empty;
   - `fano_tau_ge_three` & `fano_transversal_witness`: exact integral transversal `τ = 3`
     (no subset of size `≤ 2` hits all 7 lines; explicit 3-element hitting set `{0, 1, 3}`);
   - `fano_fractional_transversal_lower` & `fano_fractional_transversal_witness`: exact
     fractional transversal `τ* = 7 / 3`, yielding integrality gap `τ / τ* = 9 / 7`.
-/

namespace ArchitectureOfWalls.BridgeA

section DefeatingHypergraph

variable {X A : Type*} [DecidableEq X] [DecidableEq A]

/-- The set of actions in `Aset` that are simultaneously admissible for every input `x ∈ s`. -/
def CommonActions (G : X → Finset A) (Aset : Finset A) (s : Finset X) : Finset A :=
  Aset.filter (fun a => ∀ x ∈ s, a ∈ G x)

/-- A subset `e ⊆ X` is a *defeating group* if no action in `Aset` works for all `x ∈ e`. -/
def IsDefeating (G : X → Finset A) (Aset : Finset A) (e : Finset X) : Prop :=
  CommonActions G Aset e = ∅

/-- `e` is an *inclusion-minimal defeating group* if `e` defeats every action in `Aset`,
while deleting any single element `x ∈ e` restores at least one common admissible action. -/
def IsMinimalDefeating (G : X → Finset A) (Aset : Finset A) (e : Finset X) : Prop :=
  IsDefeating G Aset e ∧ ∀ x ∈ e, (CommonActions G Aset (e.erase x)).Nonempty

omit [DecidableEq X] in
/-- Equivalence between `IsDefeating` and empty common intersection on `Aset`. -/
theorem isDefeating_iff (G : X → Finset A) (Aset : Finset A) (e : Finset X) :
    IsDefeating G Aset e ↔ ∀ a ∈ Aset, ∃ x ∈ e, a ∉ G x := by
  unfold IsDefeating CommonActions
  rw [Finset.eq_empty_iff_forall_notMem]
  simp [Finset.mem_filter]

/-- **Bridge Theorem A(1): Uniform Defeating-Group Size Cap.**
Every inclusion-minimal defeating group `e` satisfies `e.card ≤ Aset.card`. -/
theorem minimalDefeating_card_le (G : X → Finset A) (Aset : Finset A) (e : Finset X)
    (hmin : IsMinimalDefeating G Aset e) :
    e.card ≤ Aset.card := by
  classical
  rcases hmin with ⟨hdef, hprop⟩
  choose act hact using fun x : e => hprop x.1 x.2
  have hmemA : ∀ x : e, act x ∈ Aset := fun x =>
    (Finset.mem_filter.mp (hact x)).1
  have hmemG : ∀ (x : e) {y : X}, y ∈ e → y ≠ x.1 → act x ∈ G y := by
    intro x y hy hne
    exact (Finset.mem_filter.mp (hact x)).2 y (Finset.mem_erase.mpr ⟨hne, hy⟩)
  have hnotmemG : ∀ x : e, act x ∉ G x.1 := by
    intro x hgx
    have hall : ∀ y ∈ e, act x ∈ G y := by
      intro y hy
      by_cases h : y = x.1
      · simpa [h] using hgx
      · exact hmemG x hy h
    have hin : act x ∈ CommonActions G Aset e :=
      Finset.mem_filter.mpr ⟨hmemA x, hall⟩
    rw [hdef] at hin
    exact Finset.notMem_empty _ hin
  let φ : e → Aset := fun x => ⟨act x, hmemA x⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    have hact_eq : act x = act y := congrArg Subtype.val hxy
    by_contra hne
    have hval_ne : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have h1 : act y ∈ G x.1 := hmemG y x.2 hval_ne
    rw [← hact_eq] at h1
    exact hnotmemG x h1
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective φ hinj

/-- Simplex admissibility family on `Fin n`: input `i` admits every action except `i`. -/
def simplexAdmissible (n : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.erase i

/-- The `n`-state simplex is an inclusion-minimal defeating group attaining equality `|e| = |A|`. -/
theorem simplex_isMinimalDefeating (n : ℕ) :
    IsMinimalDefeating (simplexAdmissible n) Finset.univ Finset.univ := by
  constructor
  · rw [isDefeating_iff]
    intro a _
    exact ⟨a, Finset.mem_univ a, by simp [simplexAdmissible]⟩
  · intro x _
    refine ⟨x, ?_⟩
    simp only [CommonActions, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy
    have hne : y ≠ x := (Finset.mem_erase.mp hy).1
    exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x⟩

/-- Every proper subset of the `n`-state simplex shares a common admissible action. -/
theorem simplex_proper_subset_nonempty (n : ℕ) (s : Finset (Fin n)) (hs : s ⊂ Finset.univ) :
    (CommonActions (simplexAdmissible n) Finset.univ s).Nonempty := by
  obtain ⟨a, _, ha⟩ := Finset.exists_of_ssubset hs
  refine ⟨a, ?_⟩
  simp only [CommonActions, Finset.mem_filter, Finset.mem_univ, true_and]
  intro y hy
  have hne : a ≠ y := fun h => ha (h ▸ hy)
  exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩

end DefeatingHypergraph

/-! ### Exact Fano Plane `PG(2, 2)` Defeating Hypergraph & Transversals -/

section FanoPlane

/-- The `i`-th line `{i, i + 1, i + 3}` of the Fano plane `PG(2, 2)` on `Fin 7`. -/
def fanoLine (i : Fin 7) : Finset (Fin 7) :=
  {i, i + 1, i + 3}

/-- The set of all 7 lines of the Fano plane `PG(2, 2)`. -/
def fanoLines : Finset (Finset (Fin 7)) :=
  Finset.univ.image fanoLine

/-- A hitting set (integral transversal) of a hypergraph `H`. -/
def IsTransversal {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (S : Finset α) : Prop :=
  ∀ L ∈ H, (S ∩ L).Nonempty

theorem fanoLine_injective : Function.Injective fanoLine := by
  decide

theorem fanoLines_card : fanoLines.card = 7 := by
  decide

theorem fanoLine_card (i : Fin 7) : (fanoLine i).card = 3 := by
  revert i
  decide

theorem fanoLines_card_three : ∀ L ∈ fanoLines, L.card = 3 := by
  intro L hL
  rcases Finset.mem_image.mp hL with ⟨i, _, rfl⟩
  exact fanoLine_card i

/-- Every pair of Fano lines intersects (all pairwise compatibility tests pass). -/
theorem fanoLines_pairwise_inter :
    ∀ L₁ ∈ fanoLines, ∀ L₂ ∈ fanoLines, (L₁ ∩ L₂).Nonempty := by
  intro L₁ h₁ L₂ h₂
  rcases Finset.mem_image.mp h₁ with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨j, _, rfl⟩
  revert i j
  decide

/-- Every pair of distinct Fano lines intersects in a unique point. -/
theorem fanoLines_pairwise_inter_card_one :
    ∀ L₁ ∈ fanoLines, ∀ L₂ ∈ fanoLines, L₁ ≠ L₂ → (L₁ ∩ L₂).card = 1 := by
  intro L₁ h₁ L₂ h₂ hne
  rcases Finset.mem_image.mp h₁ with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨j, _, rfl⟩
  have hij : i ≠ j := fun h => hne (congrArg fanoLine h)
  revert i j hij
  decide

/-- The global intersection of all 7 Fano lines is empty. -/
theorem fanoLines_global_inter_empty :
    ∀ p : Fin 7, ∃ L ∈ fanoLines, p ∉ L := by
  intro p
  have h : ∀ p : Fin 7, ∃ i : Fin 7, p ∉ fanoLine i := by decide
  obtain ⟨i, hi⟩ := h p
  exact ⟨fanoLine i, Finset.mem_image_of_mem fanoLine (Finset.mem_univ i), hi⟩

/-- The 7 Fano lines form a defeating group for `id` on `Fin 7`. -/
theorem fanoLines_isDefeating :
    IsDefeating (id : Finset (Fin 7) → Finset (Fin 7)) Finset.univ fanoLines := by
  rw [isDefeating_iff]
  intro p _
  exact fanoLines_global_inter_empty p

/-- Every pair of points in `PG(2, 2)` misses at least one Fano line. -/
theorem fano_pair_misses_line :
    ∀ a b : Fin 7, ∃ i : Fin 7, a ∉ fanoLine i ∧ b ∉ fanoLine i := by
  decide

/-- **Fano Integral Transversal Lower Bound (`τ(PG(2, 2)) ≥ 3`).**
No subset of `Fin 7` of cardinality `≤ 2` hits all 7 Fano lines. -/
theorem fano_no_transversal_of_card_le_two (S : Finset (Fin 7)) (hcard : S.card ≤ 2) :
    ¬ IsTransversal fanoLines S := by
  have hsub : ∃ a b : Fin 7, S ⊆ ({a, b} : Finset (Fin 7)) := by
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]
      exact ⟨0, 0, Finset.empty_subset _⟩
    · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
      exact ⟨a, a, by simp⟩
    · rcases Finset.card_eq_two.mp h2 with ⟨a, b, _, rfl⟩
      exact ⟨a, b, Finset.Subset.rfl⟩
  rcases hsub with ⟨a, b, hab⟩
  obtain ⟨i, ha, hb⟩ := fano_pair_misses_line a b
  intro htrans
  obtain ⟨p, hp⟩ := htrans (fanoLine i) (Finset.mem_image_of_mem fanoLine (Finset.mem_univ i))
  rcases Finset.mem_inter.mp hp with ⟨hpS, hpL⟩
  have hpab : p ∈ ({a, b} : Finset (Fin 7)) := hab hpS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpab
  rcases hpab with rfl | rfl
  · exact ha hpL
  · exact hb hpL

/-- Equivalent positive form: every transversal of the Fano plane has size `≥ 3`. -/
theorem fano_tau_ge_three (S : Finset (Fin 7)) (hS : IsTransversal fanoLines S) :
    3 ≤ S.card := by
  by_contra hlt
  exact fano_no_transversal_of_card_le_two S (by omega) hS

/-- Explicit 3-element transversal witness `{0, 1, 3}` (a Fano line itself!). -/
def fanoTransversalWitness : Finset (Fin 7) := {0, 1, 3}

/-- **Fano Integral Transversal Exact Attainment (`τ(PG(2, 2)) = 3`).** -/
theorem fano_transversal_witness :
    fanoTransversalWitness.card = 3 ∧ IsTransversal fanoLines fanoTransversalWitness := by
  constructor
  · decide
  · intro L hL
    rcases Finset.mem_image.mp hL with ⟨i, _, rfl⟩
    revert i
    decide

/-- Every point of `PG(2, 2)` lies on exactly 3 Fano lines. -/
theorem fano_point_degree (p : Fin 7) :
    (Finset.univ.filter (fun i : Fin 7 => p ∈ fanoLine i)).card = 3 := by
  revert p
  decide

/-- **Fano Fractional Transversal Lower Bound (`τ*(PG(2, 2)) ≥ 7/3`).**
Any fractional weighting `w : Fin 7 → ℚ` covering every Fano line with total weight `≥ 1`
has total weight at least `7 / 3`. -/
theorem fano_fractional_transversal_lower (w : Fin 7 → ℚ)
    (hcover : ∀ i : Fin 7, (1 : ℚ) ≤ ∑ p ∈ fanoLine i, w p) :
    (7 : ℚ) / 3 ≤ ∑ p : Fin 7, w p := by
  have hsum_ge : (7 : ℚ) ≤ ∑ i : Fin 7, ∑ p ∈ fanoLine i, w p := by
    calc (7 : ℚ) = ∑ _i : Fin 7, (1 : ℚ) := by norm_num
      _ ≤ ∑ i : Fin 7, ∑ p ∈ fanoLine i, w p := Finset.sum_le_sum (fun i _ => hcover i)
  have hdouble :
      (∑ i : Fin 7, ∑ p ∈ fanoLine i, w p) = 3 * ∑ p : Fin 7, w p := by
    have h1 : ∀ i : Fin 7, (∑ p ∈ fanoLine i, w p) =
        ∑ p : Fin 7, if p ∈ fanoLine i then w p else 0 := by
      intro i
      rw [← Finset.sum_filter]
      congr 1
      ext p
      simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ p : Fin 7, (∑ i : Fin 7, if p ∈ fanoLine i then w p else 0) = 3 * w p := by
      intro p
      rw [← Finset.sum_filter, Finset.sum_const, fano_point_degree p]
      simp [nsmul_eq_mul]
    simp_rw [h2, ← Finset.mul_sum]
  linarith

/-- **Fano Fractional Transversal Witness (`τ*(PG(2, 2)) = 7/3`) & Integrality Gap `9/7`.** -/
theorem fano_fractional_transversal_witness :
    (∀ i : Fin 7, ∑ _p ∈ fanoLine i, ((1 : ℚ) / 3) = 1) ∧
    (∑ _p : Fin 7, ((1 : ℚ) / 3) = (7 : ℚ) / 3) ∧
    ((3 : ℚ) / ((7 : ℚ) / 3) = (9 : ℚ) / 7) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro i
    rw [Finset.sum_const, fanoLine_card i]
    norm_num
  · simp [Finset.sum_const]
    norm_num

end FanoPlane

end ArchitectureOfWalls.BridgeA
