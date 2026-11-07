-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.pole_shift
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_pole_shift
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- In shifted coordinates the pole functional is `c'·u + t δ`, `δ = c_new - c'·w` the pole defect of the new window. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: the pole constraint in Galerkin-shifted coordinates. -/
@[blueprint "thm:rh-zqswitch-onewindow-pole-shift"]
theorem pole_shift (c : Option ι → ℝ) (u w : ι → ℝ) (t : ℝ) :
    c ⬝ᵥ shiftVec u w t = (fun i => c (some i)) ⬝ᵥ u + t * (c none - (fun i => c (some i)) ⬝ᵥ w) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_pole_shift.solution

end

end RH.ZQSwitch.OneWindow
