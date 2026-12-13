-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.heckeAngle_spec
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_heckeAngle_spec
import Definitions.Def_U64_PhaseIndependence
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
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

/-- **Hecke angles**: for an integer `a` and `q > 0` with `a² ≤ 4q`, `a = 2√q cos θ` at `θ = heckeAngle a q`, and `e^{iθ}` is
algebraic. On the phase route: the real angles of the matter (`RH.HeckeTouch.cusp_real_angle`) with their phases on `ℚ̄`. -/
@[blueprint "thm:rh-phaseindependence-heckeangle-spec"]
theorem heckeAngle_spec {a : ℤ} {q : ℕ} (hq : 0 < q) (hram : (a : ℝ) ^ 2 ≤ 4 * q) :
    (a : ℝ) = 2 * Real.sqrt q * Real.cos (heckeAngle a q) ∧ cexp ((heckeAngle a q : ℂ) * I) ∈ ℚ̄ := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_heckeAngle_spec.solution

end

end RH.PhaseIndependence
