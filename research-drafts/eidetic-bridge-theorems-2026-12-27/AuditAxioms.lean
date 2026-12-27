import BridgeTheorems

/-!
# Axiom Audit for Bridge Theorems A, B, C & D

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

-- Unified Umbrella
#print axioms ArchitectureOfWalls.bridge_witnesses_summary
