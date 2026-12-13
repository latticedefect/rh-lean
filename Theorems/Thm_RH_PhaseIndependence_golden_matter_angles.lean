-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.golden_matter_angles
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_golden_matter_angles
import Definitions.Def_U64_PhaseIndependence
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Basic

namespace RH.PhaseIndependence
local notation "ℚ̄" => algebraicClosure ℚ ℂ

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- **The golden-twist matter angles**: for the eigenvalues `a = 20, 90, −90, 252, −220` at norms `N = 4, 9, 5, 11, 19` of
weight 6 (`q = N⁵`), the bound `a² ≤ 4N⁵` holds, so each is `2√(N⁵) cos θ` at a real angle `θ` with `e^{iθ}` algebraic. On the
phase route: the instances of the holonomy door. -/
@[blueprint "thm:rh-phaseindependence-golden-matter-angles"]
theorem golden_matter_angles :
    ∀ aN ∈ ([(20, 4), (90, 9), (-90, 5), (252, 11), (-220, 19)] : List (ℤ × ℕ)),
      (aN.1 : ℝ) = 2 * Real.sqrt ((aN.2 ^ 5 : ℕ) : ℝ) * Real.cos (heckeAngle aN.1 (aN.2 ^ 5)) ∧
        cexp ((heckeAngle aN.1 (aN.2 ^ 5) : ℂ) * I) ∈ ℚ̄ := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_golden_matter_angles.solution

end

end RH.PhaseIndependence
