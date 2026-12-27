import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Bridge Theorem D: Grassmannian Seam Holonomy for Arbitrary Unequal Dimensions

**Authors:** Jason Gray and Nick Etz (formalized in Lean 4.36.0 with AI assistance).
**Source:** *The Architecture of Walls*, Chapter 5 §5.4 (Bridge Theorem D).

We prove:
1. `handover_triangle`: For ANY three subspaces `K, L, M` of a finite-dimensional vector space `V`
   over a field `F` — with **no dimension-equality assumption** —
   `handover K M ≤ handover K L + handover L M`,
   where `handover K L := Module.finrank F K - Module.finrank F (K ⊓ L : Submodule F V)`.
2. `handover_add_symm`: `handover K L + handover L K = finrank (K ⊔ L) - finrank (K ⊓ L)`.
3. `loopCost_ge_seam_holonomy`: For any closed operational loop `K : Fin (m + 1) → Submodule F V`
   with `K (Fin.last m) = K 0`, and EVERY intermediate index `t : Fin (m + 1)`,
   `Module.finrank F (K 0 ⊔ K t) - Module.finrank F (K 0 ⊓ K t) ≤ loopCost K`.
4. `pathCostFrom_loop_ge_seam_holonomy`: List-based formulation for any closed loop split at any
   intermediate prefix.
5. `curved_grassmannian_triangle_excess`: Explicit curved Grassmannian triangle in `Fin 4 → ℚ`
   achieving `loopCost = 4 > 2 = max_t (finrank (K₀ ⊔ K_t) - finrank (K₀ ⊓ K_t))`.
-/

namespace ArchitectureOfWalls.BridgeD

open Module

section GeneralField

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Directed Grassmannian handover cost `c(K, L) := dim K - dim (K ∩ L)`. -/
noncomputable def handover (K L : Submodule F V) : ℕ :=
  finrank F K - finrank F (K ⊓ L : Submodule F V)

omit [FiniteDimensional F V] in
/-- Handover cost from a subspace to itself is zero. -/
theorem handover_self (K : Submodule F V) : handover K K = 0 := by
  unfold handover
  rw [inf_idem, Nat.sub_self]

/-- Handover cost vanishes iff `K ≤ L`. -/
theorem handover_eq_zero_iff (K L : Submodule F V) :
    handover K L = 0 ↔ K ≤ L := by
  unfold handover
  have hle : finrank F (K ⊓ L : Submodule F V) ≤ finrank F K :=
    Submodule.finrank_mono inf_le_left
  constructor
  · intro h
    have heq : finrank F (K ⊓ L : Submodule F V) = finrank F K := by omega
    have hinf : (K ⊓ L : Submodule F V) = K :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left heq
    exact inf_eq_left.mp hinf
  · intro hKL
    have hinf : (K ⊓ L : Submodule F V) = K := inf_eq_left.mpr hKL
    rw [hinf, Nat.sub_self]

/-- **Bridge Theorem D(1): Asymmetric Triangle Inequality for Arbitrary Unequal Dimensions.**
For any three subspaces `K, L, M` of a finite-dimensional vector space `V` over `F`
(with no hypothesis that `dim K = dim L = dim M`),
`handover K M ≤ handover K L + handover L M`. -/
theorem handover_triangle (K L M : Submodule F V) :
    handover K M ≤ handover K L + handover L M := by
  unfold handover
  have hmod :
      finrank F ((K ⊓ L) ⊔ (L ⊓ M) : Submodule F V) +
      finrank F ((K ⊓ L) ⊓ (L ⊓ M) : Submodule F V) =
      finrank F (K ⊓ L : Submodule F V) + finrank F (L ⊓ M : Submodule F V) :=
    Submodule.finrank_sup_add_finrank_inf_eq (K ⊓ L) (L ⊓ M)
  have hsup_le : ((K ⊓ L) ⊔ (L ⊓ M) : Submodule F V) ≤ L :=
    sup_le inf_le_right inf_le_left
  have hinf_le : ((K ⊓ L) ⊓ (L ⊓ M) : Submodule F V) ≤ K ⊓ M :=
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  have h1 : finrank F ((K ⊓ L) ⊔ (L ⊓ M) : Submodule F V) ≤ finrank F L :=
    Submodule.finrank_mono hsup_le
  have h2 : finrank F ((K ⊓ L) ⊓ (L ⊓ M) : Submodule F V) ≤ finrank F (K ⊓ M : Submodule F V) :=
    Submodule.finrank_mono hinf_le
  have hKL : finrank F (K ⊓ L : Submodule F V) ≤ finrank F K :=
    Submodule.finrank_mono inf_le_left
  have hLM : finrank F (L ⊓ M : Submodule F V) ≤ finrank F L :=
    Submodule.finrank_mono inf_le_left
  have hKM : finrank F (K ⊓ M : Submodule F V) ≤ finrank F K :=
    Submodule.finrank_mono inf_le_left
  omega

/-- Symmetrized round-trip handover equals the Grassmannian excursion
`dim (K + L) - dim (K ∩ L)`. -/
theorem handover_add_symm (K L : Submodule F V) :
    handover K L + handover L K =
      finrank F (K ⊔ L : Submodule F V) - finrank F (K ⊓ L : Submodule F V) := by
  unfold handover
  have hmod :
      finrank F (K ⊔ L : Submodule F V) + finrank F (K ⊓ L : Submodule F V) =
      finrank F K + finrank F L :=
    Submodule.finrank_sup_add_finrank_inf_eq K L
  have hKL : finrank F (K ⊓ L : Submodule F V) ≤ finrank F K :=
    Submodule.finrank_mono inf_le_left
  have hLK : finrank F (L ⊓ K : Submodule F V) ≤ finrank F L :=
    Submodule.finrank_mono inf_le_left
  have hcomm : (L ⊓ K : Submodule F V) = K ⊓ L := inf_comm L K
  rw [hcomm] at hLK ⊢
  omega

/-- Equal-dimension specialization: when `dim K = r` and `dim L = r`,
`dim (K + L) - dim (K ∩ L) = 2 * (r - dim (K ∩ L))`. -/
theorem excursion_eq_two_mul_of_eq_dim {r : ℕ} (K L : Submodule F V)
    (hK : finrank F K = r) (hL : finrank F L = r) :
    finrank F (K ⊔ L : Submodule F V) - finrank F (K ⊓ L : Submodule F V) =
      2 * (r - finrank F (K ⊓ L : Submodule F V)) := by
  rw [← handover_add_symm]
  unfold handover
  rw [inf_comm L K, hK, hL]
  omega

/-! ### List-based Path & Closed-Loop Seam Holonomy -/

/-- Total handover cost starting at `K` and following the list of targets `steps`. -/
noncomputable def pathCostFrom : Submodule F V → List (Submodule F V) → ℕ
  | _, [] => 0
  | K, L :: rest => handover K L + pathCostFrom L rest

omit [FiniteDimensional F V] in
/-- Cost of a concatenated itinerary splits at the intermediate subspace `l₁.getLastD K`. -/
theorem pathCostFrom_append (K : Submodule F V) (l₁ l₂ : List (Submodule F V)) :
    pathCostFrom K (l₁ ++ l₂) = pathCostFrom K l₁ + pathCostFrom (l₁.getLastD K) l₂ := by
  induction l₁ generalizing K with
  | nil => simp [pathCostFrom]
  | cons L rest ih =>
    simp only [List.cons_append, pathCostFrom, List.getLastD_cons]
    rw [ih L, Nat.add_assoc]

/-- Triangle inequality along an arbitrary finite itinerary. -/
theorem handover_le_pathCostFrom (K : Submodule F V) (steps : List (Submodule F V)) :
    handover K (steps.getLastD K) ≤ pathCostFrom K steps := by
  induction steps generalizing K with
  | nil =>
    simp [pathCostFrom, handover_self]
  | cons L rest ih =>
    simp only [pathCostFrom, List.getLastD_cons]
    exact (handover_triangle K L (rest.getLastD L)).trans (Nat.add_le_add_left (ih L) _)

private theorem getLastD_append {α : Type*} (l₁ l₂ : List α) (d : α) :
    (l₁ ++ l₂).getLastD d = l₂.getLastD (l₁.getLastD d) := by
  induction l₁ generalizing d with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.getLastD_cons]
    exact ih x

/-- **Bridge Theorem D(2) (List Formulation): Closed-Loop Seam Holonomy Lower Bound.**
For any closed loop `K₀ → ... → K_t → ... → K₀` represented as `l₁ ++ l₂` returning to `K₀`,
the total loop cost is at least `dim (K₀ + K_t) - dim (K₀ ∩ K_t)`. -/
theorem pathCostFrom_loop_ge_seam_holonomy (K₀ : Submodule F V)
    (l₁ l₂ : List (Submodule F V))
    (hclosed : (l₁ ++ l₂).getLastD K₀ = K₀) :
    finrank F (K₀ ⊔ l₁.getLastD K₀ : Submodule F V) -
      finrank F (K₀ ⊓ l₁.getLastD K₀ : Submodule F V) ≤
      pathCostFrom K₀ (l₁ ++ l₂) := by
  set Kt := l₁.getLastD K₀
  have h1 : handover K₀ Kt ≤ pathCostFrom K₀ l₁ := handover_le_pathCostFrom K₀ l₁
  have hlast : l₂.getLastD Kt = K₀ := by
    rw [← getLastD_append l₁ l₂ K₀, hclosed]
  have h2 : handover Kt K₀ ≤ pathCostFrom Kt l₂ := by
    rw [← hlast]
    exact handover_le_pathCostFrom Kt l₂
  rw [pathCostFrom_append, ← handover_add_symm]
  exact Nat.add_le_add h1 h2

/-! ### Indexed `Fin (m + 1)` Closed-Loop Seam Holonomy -/

/-- Total handover cost of an indexed itinerary `K₀ → K₁ → ... → Kₘ`. -/
noncomputable def loopCost {m : ℕ} (K : Fin (m + 1) → Submodule F V) : ℕ :=
  ∑ i : Fin m, handover (K i.castSucc) (K i.succ)

/-- Prefix handover cost from `0` to `t` along `K : Fin (m + 1) → Submodule F V`. -/
noncomputable def prefixCost {m : ℕ} (K : Fin (m + 1) → Submodule F V) (t : ℕ) : ℕ :=
  ∑ i : Fin m, if i.val < t then handover (K i.castSucc) (K i.succ) else 0

/-- Suffix handover cost from `t` to `m` along `K : Fin (m + 1) → Submodule F V`. -/
noncomputable def suffixCost {m : ℕ} (K : Fin (m + 1) → Submodule F V) (t : ℕ) : ℕ :=
  ∑ i : Fin m, if t ≤ i.val then handover (K i.castSucc) (K i.succ) else 0

omit [FiniteDimensional F V] in
theorem prefixCost_add_suffixCost {m : ℕ} (K : Fin (m + 1) → Submodule F V) (t : ℕ) :
    prefixCost K t + suffixCost K t = loopCost K := by
  unfold prefixCost suffixCost loopCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : i.val < t
  · have hnot : ¬ t ≤ i.val := by omega
    simp [h, hnot]
  · have hge : t ≤ i.val := by omega
    simp [h, hge]

theorem handover_le_prefixCost {m : ℕ} (K : Fin (m + 1) → Submodule F V) :
    ∀ (t : ℕ) (ht : t ≤ m), handover (K 0) (K ⟨t, Nat.lt_succ_of_le ht⟩) ≤ prefixCost K t := by
  intro t
  induction t with
  | zero =>
    intro _
    change handover (K 0) (K 0) ≤ prefixCost K 0
    rw [handover_self]
    exact Nat.zero_le _
  | succ t ih =>
    intro ht
    have ht' : t ≤ m := Nat.le_of_succ_le ht
    have hprev := ih ht'
    have hstep :
        prefixCost K (t + 1) =
          prefixCost K t + handover (K ⟨t, Nat.lt_succ_of_le ht'⟩) (K ⟨t + 1, Nat.lt_succ_of_le ht⟩) := by
      unfold prefixCost
      have hsplit :
          ∀ i : Fin m,
            (if i.val < t + 1 then handover (K i.castSucc) (K i.succ) else 0) =
            (if i.val < t then handover (K i.castSucc) (K i.succ) else 0) +
            (if i = ⟨t, ht⟩ then handover (K i.castSucc) (K i.succ) else 0) := by
        intro i
        by_cases hlt : i.val < t
        · have hne : i ≠ ⟨t, ht⟩ := by
            intro heq
            have hval : i.val = t := congrArg Fin.val heq
            omega
          have hlt1 : i.val < t + 1 := by omega
          simp [hlt, hne, hlt1]
        · by_cases heq : i = ⟨t, ht⟩
          · subst heq; simp
          · have hnot1 : ¬ i.val < t + 1 := by
              have : i.val ≠ t := fun h => heq (Fin.ext h)
              omega
            simp [hlt, heq, hnot1]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [Fin.castSucc, Fin.succ]
    rw [hstep]
    exact (handover_triangle (K 0) (K ⟨t, Nat.lt_succ_of_le ht'⟩)
      (K ⟨t + 1, Nat.lt_succ_of_le ht⟩)).trans (Nat.add_le_add_right hprev _)

theorem handover_le_suffixCost {m : ℕ} (K : Fin (m + 1) → Submodule F V) :
    ∀ (d : ℕ) (t : ℕ) (hdt : t + d = m),
      handover (K ⟨t, by omega⟩) (K (Fin.last m)) ≤ suffixCost K t := by
  intro d
  induction d with
  | zero =>
    intro t hdt
    have htm : t = m := by omega
    subst htm
    have : (⟨t, by omega⟩ : Fin (t + 1)) = Fin.last t := rfl
    rw [this, handover_self]
    exact Nat.zero_le _
  | succ d ih =>
    intro t hdt
    have ht_lt : t < m := by omega
    have hnext := ih (t + 1) (by omega)
    have hstep :
        suffixCost K t =
          handover (K ⟨t, by omega⟩) (K ⟨t + 1, by omega⟩) + suffixCost K (t + 1) := by
      unfold suffixCost
      have hsplit :
          ∀ i : Fin m,
            (if t ≤ i.val then handover (K i.castSucc) (K i.succ) else 0) =
            (if i = ⟨t, ht_lt⟩ then handover (K i.castSucc) (K i.succ) else 0) +
            (if t + 1 ≤ i.val then handover (K i.castSucc) (K i.succ) else 0) := by
        intro i
        by_cases heq : i = ⟨t, ht_lt⟩
        · subst heq; simp
        · have hne : i.val ≠ t := fun h => heq (Fin.ext h)
          by_cases hge : t ≤ i.val
          · have hge1 : t + 1 ≤ i.val := by omega
            simp [heq, hge, hge1]
          · have hnot1 : ¬ t + 1 ≤ i.val := by omega
            simp [heq, hge, hnot1]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [Fin.castSucc, Fin.succ]
    rw [hstep]
    exact (handover_triangle (K ⟨t, by omega⟩) (K ⟨t + 1, by omega⟩) (K (Fin.last m))).trans
      (Nat.add_le_add_left hnext _)

/-- **Bridge Theorem D(2) (Indexed Formulation): Exact Closed-Loop Seam Holonomy Lower Bound.**
For any closed loop `K : Fin (m + 1) → Submodule F V` with `K (Fin.last m) = K 0`
(of arbitrary unequal dimensions), for EVERY intermediate index `t : Fin (m + 1)`:
`finrank F (K 0 ⊔ K t) - finrank F (K 0 ⊓ K t) ≤ loopCost K`. -/
theorem loopCost_ge_seam_holonomy {m : ℕ} (K : Fin (m + 1) → Submodule F V)
    (hclosed : K (Fin.last m) = K 0) (t : Fin (m + 1)) :
    finrank F (K 0 ⊔ K t : Submodule F V) - finrank F (K 0 ⊓ K t : Submodule F V) ≤
      loopCost K := by
  rw [← handover_add_symm, ← prefixCost_add_suffixCost K t.val]
  have h1 : handover (K 0) (K t) ≤ prefixCost K t.val := by
    have := handover_le_prefixCost K t.val (Nat.le_of_lt_succ t.isLt)
    simpa using this
  have h2 : handover (K t) (K 0) ≤ suffixCost K t.val := by
    rw [← hclosed]
    have := handover_le_suffixCost K (m - t.val) t.val (by omega)
    simpa using this
  exact Nat.add_le_add h1 h2

/-- Equal-dimension corollary: when all subspaces in the closed loop have dimension `r`,
`2 * (r - finrank F (K 0 ⊓ K t)) ≤ loopCost K` for every `t`. -/
theorem loopCost_ge_two_mul_excursion_of_eq_dim {m r : ℕ} (K : Fin (m + 1) → Submodule F V)
    (hclosed : K (Fin.last m) = K 0) (hdim : ∀ i, finrank F (K i) = r) (t : Fin (m + 1)) :
    2 * (r - finrank F (K 0 ⊓ K t : Submodule F V)) ≤ loopCost K := by
  rw [← excursion_eq_two_mul_of_eq_dim (K 0) (K t) (hdim 0) (hdim t)]
  exact loopCost_ge_seam_holonomy K hclosed t

end GeneralField

/-! ### Explicit Curved Grassmannian Triangle Witness in `ℚ⁴` (Strict Seam Holonomy Excess) -/

section CurvedWitness

/-- Standard basis vector `e_i` in `Fin 4 → ℚ`. -/
def eVec (i : Fin 4) : Fin 4 → ℚ := Pi.single i 1

/-- Coordinate-support subspace `{v : Fin 4 → ℚ | ∀ j, j ∉ S → v j = 0}`. -/
def coordSubspace (S : Finset (Fin 4)) : Submodule ℚ (Fin 4 → ℚ) where
  carrier := {v | ∀ j, j ∉ S → v j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' j _ := rfl
  smul_mem' c _ ha j hj := by simp [ha j hj]

/-- Equivalence between `coordSubspace S` and `S → ℚ`. -/
noncomputable def coordSubspaceEquiv (S : Finset (Fin 4)) :
    coordSubspace S ≃ₗ[ℚ] (S → ℚ) where
  toFun v i := v.1 i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨fun j => if h : j ∈ S then f ⟨j, h⟩ else 0,
     fun j hj => by simp [hj]⟩
  left_inv v := by
    ext j
    by_cases h : j ∈ S
    · simp [h]
    · simp [h, v.2 j h]
  right_inv f := by
    ext ⟨j, hj⟩
    simp [hj]

theorem finrank_coordSubspace (S : Finset (Fin 4)) :
    finrank ℚ (coordSubspace S) = S.card := by
  rw [(coordSubspaceEquiv S).finrank_eq, Module.finrank_pi, Fintype.card_coe]

theorem coordSubspace_inf (S T : Finset (Fin 4)) :
    coordSubspace S ⊓ coordSubspace T = coordSubspace (S ∩ T) := by
  ext v
  simp only [Submodule.mem_inf, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.mem_inter, not_and_or]
  constructor
  · rintro ⟨hS, hT⟩ j (hj | hj)
    · exact hS j hj
    · exact hT j hj
  · intro h
    exact ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩

theorem handover_coordSubspace (S T : Finset (Fin 4)) :
    handover (coordSubspace S) (coordSubspace T) = S.card - (S ∩ T).card := by
  unfold handover
  rw [coordSubspace_inf, finrank_coordSubspace, finrank_coordSubspace]

/-- Curved Grassmannian triangle `⟨e₀,e₁⟩ → ⟨e₀,e₂⟩ → ⟨e₁,e₃⟩ → ⟨e₀,e₁⟩` in `ℚ⁴`. -/
def curvedTriangle : Fin 4 → Submodule ℚ (Fin 4 → ℚ)
  | 0 => coordSubspace {0, 1}
  | 1 => coordSubspace {0, 2}
  | 2 => coordSubspace {1, 3}
  | 3 => coordSubspace {0, 1}

/-- **Strict Seam Holonomy Excess Witness:**
The curved Grassmannian triangle has exact loop cost `4`, while every intermediate excursion
`finrank (K₀ ⊔ K_t) - finrank (K₀ ⊓ K_t)` is at most `2` (strict holonomy excess `4 - 2 = 2 > 0`). -/
theorem curved_grassmannian_triangle_excess :
    loopCost curvedTriangle = 4 ∧
    (∀ t : Fin 4,
      finrank ℚ (curvedTriangle 0 ⊔ curvedTriangle t : Submodule ℚ (Fin 4 → ℚ)) -
        finrank ℚ (curvedTriangle 0 ⊓ curvedTriangle t : Submodule ℚ (Fin 4 → ℚ)) ≤ 2) := by
  constructor
  · unfold loopCost
    rw [Fin.sum_univ_three]
    change handover (coordSubspace {0, 1}) (coordSubspace {0, 2}) +
      handover (coordSubspace {0, 2}) (coordSubspace {1, 3}) +
      handover (coordSubspace {1, 3}) (coordSubspace {0, 1}) = 4
    simp only [handover_coordSubspace]
    decide
  · intro t
    rw [← handover_add_symm]
    fin_cases t <;>
    · change handover (coordSubspace _) (coordSubspace _) +
        handover (coordSubspace _) (coordSubspace _) ≤ 2
      simp only [handover_coordSubspace]
      decide

end CurvedWitness

end ArchitectureOfWalls.BridgeD
