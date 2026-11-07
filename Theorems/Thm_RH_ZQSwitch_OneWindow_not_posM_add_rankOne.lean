-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.not_posM_add_rankOne
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_not_posM_add_rankOne
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- For `c ≠ 0`, some `t` makes the whole form of `A + t ccᵀ` fail to be `⪰ 0` (`¬ PosM`). Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — a rank-one change of the pole term can destroy whole-form positivity. -/
@[blueprint "thm:rh-zqswitch-onewindow-not-posm-add-rankone"]
theorem not_posM_add_rankOne (A : Matrix ι ι ℝ) (c : ι → ℝ) (hc : c ≠ 0) :
    ∃ t : ℝ, ¬ PosM (A + t • vecMulVec c c) c := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_not_posM_add_rankOne.solution

end

end RH.ZQSwitch.OneWindow
