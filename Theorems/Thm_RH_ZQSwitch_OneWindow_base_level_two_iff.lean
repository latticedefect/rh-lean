-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.base_level_two_iff
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_base_level_two_iff
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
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

/-- **The base case of the margin chain, reduced to one window.** At levels `1 < x ≤ 2`, `weilForm x ≥ 0` on a span of level-`x` windows with a photon of nonzero energy is `weilForm x ≥ 0` at the photon window alone. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — the base case of the margin chain at levels 1 < x ≤ 2, where the photon-free base photonFree_le_two supplies the photon-free part. -/
@[blueprint "thm:rh-zqswitch-onewindow-base-level-two-iff"]
theorem base_level_two_iff [DecidableEq ι] {x : ℝ} (hx1 : 1 < x) (hx2 : x ≤ 2) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, RH.Thesis.IsWindow x (φ i)) (x₀ : ι → ℝ)
    (hx : RH.ConnectWeil.gram x φ *ᵥ x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ ≠ 0) :
    RH.ConnectWeil.PosSpan x φ ↔ 0 ≤ RH.Thesis.weilForm x (RH.ConnectWeil.combo φ x₀) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_base_level_two_iff.solution

end

end RH.ZQSwitch.OneWindow
