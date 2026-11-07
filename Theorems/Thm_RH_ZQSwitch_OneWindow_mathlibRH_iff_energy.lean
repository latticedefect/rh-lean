-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.mathlibRH_iff_energy
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_mathlibRH_iff_energy
import Definitions.Def_RH_ZQSwitch_OneWindow
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- Mathlib's `RiemannHypothesis` by photon energy: it holds exactly when every finite span of level-`x` windows (`x > 1`) is photon-free positive (`PFMat x φ`) and has the energy margin (`EnergyMargin`): for a nonzero pole vector, every photon energy is positive or `≤ -1/2`, never in `(-1/2, 0]`. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — Mathlib's RH as photon-free positivity plus the energy margin on every finite span. -/
@[blueprint "thm:rh-zqswitch-onewindow-mathlibrh-iff-energy"]
theorem mathlibRH_iff_energy :
    RiemannHypothesis ↔ ∀ x : ℝ, 1 < x → ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ),
      (∀ i, RH.Thesis.IsWindow x (φ i)) →
        RH.ConnectWeil.PFMat x φ ∧ EnergyMargin (RH.ConnectWeil.gram x φ) (RH.ConnectWeil.poleVec φ) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_mathlibRH_iff_energy.solution

end

end RH.ZQSwitch.OneWindow
