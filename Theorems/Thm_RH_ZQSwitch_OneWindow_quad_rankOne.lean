-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.quad_rankOne
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_quad_rankOne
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

/-- The whole Weil form as one matrix: `fᵀ(G + 2ccᵀ)f = fᵀGf + 2(c·f)²`. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — the whole Weil form of a span as the single matrix A₀ + 2ccᵀ, for the margin chain. -/
@[blueprint "thm:rh-zqswitch-onewindow-quad-rankone"]
theorem quad_rankOne {κ : Type*} [Fintype κ] (G : Matrix κ κ ℝ) (c f : κ → ℝ) :
    f ⬝ᵥ ((G + (2 : ℝ) • vecMulVec c c) *ᵥ f) = f ⬝ᵥ (G *ᵥ f) + 2 * (c ⬝ᵥ f) ^ 2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_quad_rankOne.solution

end

end RH.ZQSwitch.OneWindow
