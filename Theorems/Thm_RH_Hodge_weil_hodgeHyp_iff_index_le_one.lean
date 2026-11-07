-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.weil_hodgeHyp_iff_index_le_one
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_weil_hodgeHyp_iff_index_le_one
import Definitions.Def_RH_Tower_Hodge
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Hodge

section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
open RH.Thesis RH.ConnectWeil

/-- For windows phi_i with gram x phi *ᵥ x0 = poleVec phi and poleVec phi.x0 < 0, HodgeHyp (negForm (gram x phi)) x0 holds iff every pair u, w has a nonzero combination with non-negative gram-square; symmetry of gram is not needed. Proof path: riemannHypothesis_of_matrices (photon-free positivity of the Weil Gram matrix on windows, for every n ≥ 2, implies RH) — the Hodge hypothesis for the Weil Gram matrix is equivalent to index at most 1. -/
@[blueprint "thm:rh-hodge-weil-hodgehyp-iff-index-le-one"]
theorem weil_hodgeHyp_iff_index_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow y (φ i)) (hA : ArchInt φ) (x : ℝ) (x₀ : ι → ℝ)
    (hx : gram x φ *ᵥ x₀ = poleVec φ) (hR : poleVec φ ⬝ᵥ x₀ < 0) :
    HodgeHyp (negForm (gram x φ)) x₀ ↔ ∀ u w : ι → ℝ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      0 ≤ (a • u + b • w) ⬝ᵥ (gram x φ *ᵥ (a • u + b • w)) := by p2m_exact_reverting @P2MW.S_RH_Hodge_weil_hodgeHyp_iff_index_le_one.solution

end

end RH.Hodge
