-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.rankOne_agrees_on_photonFree
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_rankOne_agrees_on_photonFree
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- Adding `t ccᵀ` (in Weil terms, `t M₀(g) M₀(h)`) does not change the form on photon-free vectors. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — a rank-one change of the pole term is invisible to photon-free data. -/
@[blueprint "thm:rh-zqswitch-onewindow-rankone-agrees-on-photonfree"]
theorem rankOne_agrees_on_photonFree (A : Matrix ι ι ℝ) (c : ι → ℝ) (t : ℝ) (u v : ι → ℝ)
    (_hu : c ⬝ᵥ u = 0) (hv : c ⬝ᵥ v = 0) :
    u ⬝ᵥ ((A + t • vecMulVec c c) *ᵥ v) = u ⬝ᵥ (A *ᵥ v) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_rankOne_agrees_on_photonFree.solution

end

end RH.ZQSwitch.OneWindow
