-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.isWindow_combo
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_isWindow_combo
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- A finite linear combination of level-`x` windows is a level-`x` window. Proof path: riemannHypothesis_of_widen_core (through widen_core) and stability_iff_rh with RH.Hub.hub — combinations of a span's windows are windows, so window statements apply to spans. -/
@[blueprint "thm:rh-zqswitch-onewindow-iswindow-combo"]
theorem isWindow_combo {κ : Type*} [Fintype κ] {x : ℝ} {φ : κ → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow x (φ i))
    (v : κ → ℝ) : RH.Thesis.IsWindow x (RH.ConnectWeil.combo φ v) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_isWindow_combo.solution

end

end RH.ZQSwitch.OneWindow
