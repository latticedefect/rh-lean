-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.exists_window_pole_pos
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_exists_window_pole_pos
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- For `x > 1` there is a level-`x` window with positive pole moment (a smooth bump). Proof path: riemannHypothesis_of_widen_core (through widen_core) — a window with nonzero pole moment, which gives a span with nonzero pole vector in the lower-bound criterion for widen_core. -/
@[blueprint "thm:rh-zqswitch-onewindow-exists-window-pole-pos"]
theorem exists_window_pole_pos {x : ℝ} (hx : 1 < x) :
    ∃ g : ℝ → ℝ, RH.Thesis.IsWindow x g ∧ 0 < RH.Thesis.poleMoment g := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_exists_window_pole_pos.solution

end

end RH.ZQSwitch.OneWindow
