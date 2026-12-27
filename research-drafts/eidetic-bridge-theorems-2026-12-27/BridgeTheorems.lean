import BridgeA
import BridgeB
import BridgeC
import BridgeD

/-!
# Bridge Theorems A, B, C & D — Unified Formalization (`The Architecture of Walls`)

**Authors:** Jason Gray and Nick Etz (formalized in Lean 4.36.0 with AI assistance).
**Source:** *The Architecture of Walls*, Chapter 5 (§§5.1–5.4).

This umbrella module re-exports the four independently kernel-verified Lean 4 modules:
- `BridgeA` (`ArchitectureOfWalls.BridgeA`): Defeating-Hypergraph Size Cap (`|e| ≤ |A|`),
  simplex persistence, and exact Fano plane `PG(2, 2)` (`τ = 3`, `τ* = 7/3`, gap `9/7`).
- `BridgeB` (`ArchitectureOfWalls.BridgeB`): Four-Site Gauge Operator `Δ₄`, exact kernel
  `ker(Δ₄) = Gₙ` for ALL `n ≥ 4`, general-`n` ordered & unordered Parseval-Schur identities
  `∑ (Δ₄ M)² = (n - 1)(n - 2) ‖M - Π_{Gₙ} M‖_edge²`, exact `n = 4` factor `6`, and
  Schur-complement coupled instability lift.
- `BridgeC` (`ArchitectureOfWalls.BridgeC`): 1-Bit Agreement Variance Collapse
  (`2 ∑ w_i (p_i - p̄)² ≥ 0`, equality iff constant on support), exact `C₅` tensor-square
  cover lower bound `2m ≥ 15 → m ≥ 8` and explicit 8-cover witness, and `(8, 4, 4, 2)`
  staircase plateau at `(m, r) = (3, 2)`.
- `BridgeD` (`ArchitectureOfWalls.BridgeD`): Grassmannian Seam Holonomy for arbitrary
  unequal dimensions — asymmetric triangle inequality `handover K M ≤ handover K L + handover L M`,
  exact closed-loop seam holonomy lower bound `finrank (K₀ ⊔ K_t) - finrank (K₀ ⊓ K_t) ≤ loopCost K`
  (both indexed `Fin (m+1)` and `List` forms), and explicit curved Grassmannian triangle in `ℚ⁴`
  with strict holonomy excess `4 > 2`.
-/

namespace ArchitectureOfWalls

/-- Concrete finite witnesses across all four Bridge Theorems bundled in one conjunction. -/
theorem bridge_witnesses_summary :
    -- Bridge A: Fano PG(2,2) has 7 lines, exact transversal τ = 3, fractional τ* = 7/3
    (BridgeA.fanoLines.card = 7 ∧
     BridgeA.fanoTransversalWitness.card = 3 ∧
     BridgeA.IsTransversal BridgeA.fanoLines BridgeA.fanoTransversalWitness) ∧
    -- Bridge C: C₅^{⊗2} explicit 8-cover witness (< 3² = 9) & (8,4,4,2) plateau
    (BridgeC.c5SqCover8.card = 8 ∧
     BridgeC.IsC5SqCover BridgeC.c5SqCover8) ∧
    -- Bridge D: Curved Grassmannian triangle in ℚ⁴ has loopCost 4 > 2 max excursion
    (BridgeD.loopCost BridgeD.curvedTriangle = 4) :=
  ⟨⟨BridgeA.fanoLines_card, BridgeA.fano_transversal_witness.1,
    BridgeA.fano_transversal_witness.2⟩,
   BridgeC.c5Sq_cover8_witness,
   BridgeD.curved_grassmannian_triangle_excess.1⟩

end ArchitectureOfWalls
