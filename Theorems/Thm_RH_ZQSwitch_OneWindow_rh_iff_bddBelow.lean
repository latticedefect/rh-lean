-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.rh_iff_bddBelow
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_rh_iff_bddBelow
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **RH as a lower bound on the pole hyperplane.** `RiemannHypothesis` holds exactly when, for every `n ≥ 2`, `weilForm n` is bounded below by some constant on the level-`(n+1)` windows with pole moment 1. Proof path: riemannHypothesis_of_widen_core (through widen_core) and stability_iff_rh with RH.Hub.hub — the bounds give widen_core at every n ≥ 2, hence RH; conversely RH gives the bound 0 through StabilityHypothesis and weilForm_succ_eq. -/
@[blueprint "thm:rh-zqswitch-onewindow-rh-iff-bddbelow"]
theorem rh_iff_bddBelow :
    RiemannHypothesis ↔ ∀ n : ℕ, 2 ≤ n → ∃ m : ℝ, ∀ g, RH.Thesis.IsWindow ((n : ℝ) + 1) g →
      RH.Thesis.poleMoment g = 1 → m ≤ RH.Thesis.weilForm (n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_rh_iff_bddBelow.solution

end

end RH.ZQSwitch.OneWindow
