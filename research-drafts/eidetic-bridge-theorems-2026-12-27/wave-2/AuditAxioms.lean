import BridgeTheorems

/-!
# Axiom Audit for Bridge Theorems A–E & Flagship Wave-1 Theorems

Run via `tools/lean`:
```bash
cd tools/lean
LEAN_PATH="../../research/architecture-of-walls/lean/.build:$(lake env printenv LEAN_PATH)" \
  lake env lean -R ../../research/architecture-of-walls/lean \
  ../../research/architecture-of-walls/lean/AuditAxioms.lean
```
Every theorem must depend ONLY on Lean's standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms.
-/

-- Bridge Theorem A
#print axioms ArchitectureOfWalls.BridgeA.minimalDefeating_card_le
#print axioms ArchitectureOfWalls.BridgeA.simplex_isMinimalDefeating
#print axioms ArchitectureOfWalls.BridgeA.fanoLines_card
#print axioms ArchitectureOfWalls.BridgeA.fanoLines_pairwise_inter_card_one
#print axioms ArchitectureOfWalls.BridgeA.fanoLines_global_inter_empty
#print axioms ArchitectureOfWalls.BridgeA.fano_tau_ge_three
#print axioms ArchitectureOfWalls.BridgeA.fano_transversal_witness
#print axioms ArchitectureOfWalls.BridgeA.fano_fractional_transversal_lower
#print axioms ArchitectureOfWalls.BridgeA.fano_fractional_transversal_witness

-- Bridge Theorem B
#print axioms ArchitectureOfWalls.BridgeB.gauge_mem_kerDelta4
#print axioms ArchitectureOfWalls.BridgeB.rowSum_gaugePerp
#print axioms ArchitectureOfWalls.BridgeB.gaugePerp_orthogonal_to_gauge
#print axioms ArchitectureOfWalls.BridgeB.gaugeMatrix_injective
#print axioms ArchitectureOfWalls.BridgeB.parseval_schur_ordered
#print axioms ArchitectureOfWalls.BridgeB.kerDelta4_iff_inGauge
#print axioms ArchitectureOfWalls.BridgeB.parseval_schur_unordered
#print axioms ArchitectureOfWalls.BridgeB.parseval_n4
#print axioms ArchitectureOfWalls.BridgeB.schur_complement_instability

-- Bridge Theorem C
#print axioms ArchitectureOfWalls.BridgeC.agreement_variance_identity
#print axioms ArchitectureOfWalls.BridgeC.agreement_discrepancy_nonneg
#print axioms ArchitectureOfWalls.BridgeC.agreement_discrepancy_eq_zero_iff
#print axioms ArchitectureOfWalls.BridgeC.c5_cover_card_ge_three
#print axioms ArchitectureOfWalls.BridgeC.c5_cover3_witness
#print axioms ArchitectureOfWalls.BridgeC.c5Sq_cover_two_mul_ge_fifteen
#print axioms ArchitectureOfWalls.BridgeC.c5Sq_cover_card_ge_eight
#print axioms ArchitectureOfWalls.BridgeC.c5Sq_cover8_witness
#print axioms ArchitectureOfWalls.BridgeC.staircase_plateau_3_2

-- Bridge Theorem D
#print axioms ArchitectureOfWalls.BridgeD.handover_triangle
#print axioms ArchitectureOfWalls.BridgeD.handover_add_symm
#print axioms ArchitectureOfWalls.BridgeD.pathCostFrom_loop_ge_seam_holonomy
#print axioms ArchitectureOfWalls.BridgeD.loopCost_ge_seam_holonomy
#print axioms ArchitectureOfWalls.BridgeD.loopCost_ge_two_mul_excursion_of_eq_dim
#print axioms ArchitectureOfWalls.BridgeD.curved_grassmannian_triangle_excess

-- Bridge Theorem E (& Metric Chebyshev-Radius Duality of Bridge Theorem A(3))
#print axioms ArchitectureOfWalls.BridgeE.deltaA_ray_expansion
#print axioms ArchitectureOfWalls.BridgeE.deltaA_ray_vanishes_on_kernel
#print axioms ArchitectureOfWalls.BridgeE.deltaA_poly_coeff_lt_four
#print axioms ArchitectureOfWalls.BridgeE.deltaA_poly_coeff_four_on_kernel
#print axioms ArchitectureOfWalls.BridgeE.quarticF_ray_pell_split
#print axioms ArchitectureOfWalls.BridgeE.rank1_quad_guard_iff
#print axioms ArchitectureOfWalls.BridgeE.rank1_dot_guard_iff
#print axioms ArchitectureOfWalls.BridgeE.parabola_mul_encoding
#print axioms ArchitectureOfWalls.BridgeE.parabola_guard_encodes_mul
#print axioms ArchitectureOfWalls.BridgeE.chebRad_le_of_common_witness
#print axioms ArchitectureOfWalls.BridgeE.no_common_witness_of_lt_chebRad
#print axioms ArchitectureOfWalls.BridgeE.exists_common_witness_of_chebRad_lt
#print axioms ArchitectureOfWalls.BridgeE.no_robust_selector_of_chebRad_lt
#print axioms ArchitectureOfWalls.BridgeE.exists_robust_selector_of_nonempty_fibers
#print axioms ArchitectureOfWalls.BridgeE.dist_le_two_mul_chebRad

-- Flagship Wave-1 Pure-Mathematics Theorems (Campaigns 2, 3, 4 & 5)
#print axioms ArchitectureOfWalls.Wave1.bordered_hessian_block_det
#print axioms ArchitectureOfWalls.Wave1.universal_cubic_bordered_hessian
#print axioms ArchitectureOfWalls.Wave1.tangent_hessian_gram_det
#print axioms ArchitectureOfWalls.Wave1.commutator_eq_mul_pow_unit
#print axioms ArchitectureOfWalls.Wave1.range_commutator_eq_range_pow
#print axioms ArchitectureOfWalls.Wave1.universal_hyperplane_quotient_commutes
#print axioms ArchitectureOfWalls.Wave1.seam_matrix_factorization
#print axioms ArchitectureOfWalls.Wave1.seam_det_mul_eq
#print axioms ArchitectureOfWalls.Wave1.seam_det_eq_ring_inverse
#print axioms ArchitectureOfWalls.Wave1.seam_det_eq_field
#print axioms ArchitectureOfWalls.Wave1.seam_residual_ne_zero_of_det_ne
#print axioms ArchitectureOfWalls.Wave1.seam_residual_ne_zero_of_det_ratio_ne_one
#print axioms ArchitectureOfWalls.Wave1.schur_complete_square_on_kernel
#print axioms ArchitectureOfWalls.Wave1.schur_null_shift_collapse
#print axioms ArchitectureOfWalls.Wave1.algebraic_constraint_schur_nogo
#print axioms ArchitectureOfWalls.Wave1.schur_nogo_unconstrained

-- Unified Umbrella
#print axioms ArchitectureOfWalls.bridge_witnesses_summary
