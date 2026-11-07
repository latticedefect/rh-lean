-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.shiftVec_surj
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_shiftVec_surj
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Every vector on `Option ι` is a shifted vector. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: the shifted coordinates reach every vector, so the shifted test is the whole test. -/
@[blueprint "thm:rh-zqswitch-onewindow-shiftvec-surj"]
theorem shiftVec_surj (f : Option ι → ℝ) (w : ι → ℝ) :
    shiftVec (fun i => f (some i) + f none * w i) w (f none) = f := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_shiftVec_surj.solution

end

end RH.ZQSwitch.OneWindow
