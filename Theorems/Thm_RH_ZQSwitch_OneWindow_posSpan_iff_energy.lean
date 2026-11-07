-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.posSpan_iff_energy
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_posSpan_iff_energy
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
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

/-- Positivity of `weilForm x` on the span of windows `φ` with a photon of negative energy `R` is `PFMat x φ` together with `R ≤ -1/2`, for every negative energy: the pole term `2M₀²` pays for the photon exactly when `R ≤ -1/2`. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — positivity of weilForm on a span with negative photon energy as photon-free positivity plus the energy margin. -/
@[blueprint "thm:rh-zqswitch-onewindow-posspan-iff-energy"]
theorem posSpan_iff_energy {y : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow y (φ i)) (x : ℝ)
    (x₀ : ι → ℝ) (hx : RH.ConnectWeil.gram x φ *ᵥ x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ < 0) :
    RH.ConnectWeil.PosSpan x φ ↔ RH.ConnectWeil.PFMat x φ ∧ RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ ≤ -1 / 2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_posSpan_iff_energy.solution

end

end RH.ZQSwitch.OneWindow
