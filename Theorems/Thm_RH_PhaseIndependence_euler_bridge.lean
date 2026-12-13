-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.euler_bridge
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_euler_bridge
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.Algebraic.Defs

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- **Euler's bridge for `φ`**: `φ = 2 cos(π/5) = e^{iπ/5} + e^{−iπ/5}`; `sinh(log φ) = ½`, `cosh(log φ) = √5/2`;
`e^{log φ} = φ`, `e^{iπ} = −1`; `(e^{iπ/5})¹⁰ = 1`; `φ` and `e^{iπ/5}` are algebraic. On the phase route: `φ` is the value at
which the real (matter) angle `π/5` and the hyperbolic (touch) angle `log φ` meet, and both exponentials are algebraic, which is
what the golden-twist door needs. -/
@[blueprint "thm:rh-phaseindependence-euler-bridge"]
theorem euler_bridge :
    Real.goldenRatio = 2 * Real.cos (π / 5) ∧
    (Real.goldenRatio : ℂ) = cexp (((π / 5 : ℝ) : ℂ) * I) + cexp (-(((π / 5 : ℝ) : ℂ) * I)) ∧
    Real.sinh (Real.log Real.goldenRatio) = 1 / 2 ∧
    Real.cosh (Real.log Real.goldenRatio) = Real.sqrt 5 / 2 ∧
    cexp ((Real.log Real.goldenRatio : ℝ) : ℂ) = Real.goldenRatio ∧
    cexp (π * I) = -1 ∧
    cexp (((π / 5 : ℝ) : ℂ) * I) ^ 10 = 1 ∧
    IsAlgebraic ℚ (Real.goldenRatio : ℂ) ∧ IsAlgebraic ℚ (cexp (((π / 5 : ℝ) : ℂ) * I)) := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_euler_bridge.solution

end

end RH.PhaseIndependence
