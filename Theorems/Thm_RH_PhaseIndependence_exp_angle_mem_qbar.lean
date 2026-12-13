-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.exp_angle_mem_qbar
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_exp_angle_mem_qbar
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Rat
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
import Mathlib.RingTheory.Algebraic.Defs

namespace RH.PhaseIndependence
local notation "ℚ̄" => algebraicClosure ℚ ℂ

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- **The holonomy angle of an algebraic Hecke value is algebraic on the circle**: if `λ = 2√q cos θ` with `q > 0` and `λ`, `q`
algebraic, then `e^{iθ}` is algebraic. On the phase route: it is the input `e^{iθ} ∈ ℚ̄` of the holonomy door, for the real
angles of `RH.HeckeTouch.cusp_real_angle`. -/
@[blueprint "thm:rh-phaseindependence-exp-angle-mem-qbar"]
theorem exp_angle_mem_qbar {lam q θ : ℝ} (hq : 0 < q) (hlam : IsAlgebraic ℚ (lam : ℂ))
    (hqa : IsAlgebraic ℚ (q : ℂ)) (h : lam = 2 * Real.sqrt q * Real.cos θ) :
    cexp ((θ : ℂ) * I) ∈ ℚ̄ := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_exp_angle_mem_qbar.solution

end

end RH.PhaseIndependence
