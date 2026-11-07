-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.photonFree_of_bddBelow
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_photonFree_of_bddBelow
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- If `weilForm x` is bounded below by some constant on the level-`y` windows with pole moment 1, it is `≥ 0` on every photon-free level-`y` window: a photon-free window with negative value would drive the form to `-∞` along the pole hyperplane. Proof path: riemannHypothesis_of_widen_core (through widen_core) — the window step of the lower-bound criterion for widen_core. -/
@[blueprint "thm:rh-zqswitch-onewindow-photonfree-of-bddbelow"]
theorem photonFree_of_bddBelow {x y : ℝ} (hy : 1 < y)
    (hbdd : ∃ m : ℝ, ∀ g, RH.Thesis.IsWindow y g → RH.Thesis.poleMoment g = 1 → m ≤ RH.Thesis.weilForm x g) :
    ∀ g, RH.Thesis.IsWindow y g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm x g := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_photonFree_of_bddBelow.solution

end

end RH.ZQSwitch.OneWindow
