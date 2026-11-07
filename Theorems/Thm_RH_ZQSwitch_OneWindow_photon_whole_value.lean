-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.photon_whole_value
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_photon_whole_value
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- On the photon `x₀` (`A x₀ = c`, energy `R = c·x₀`) the whole form `x₀ᵀAx₀ + 2(c·x₀)²` equals `R(1 + 2R)`. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — the value R(1 + 2R) of the whole form at the photon, which decides the energy margin. -/
@[blueprint "thm:rh-zqswitch-onewindow-photon-whole-value"]
theorem photon_whole_value {A : Matrix ι ι ℝ} (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c) :
    x₀ ⬝ᵥ (A *ᵥ x₀) + 2 * (c ⬝ᵥ x₀) ^ 2 = (c ⬝ᵥ x₀) * (1 + 2 * (c ⬝ᵥ x₀)) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_photon_whole_value.solution

end

end RH.ZQSwitch.OneWindow
