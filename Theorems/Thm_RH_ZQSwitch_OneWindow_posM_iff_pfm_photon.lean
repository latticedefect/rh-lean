-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.posM_iff_pfm_photon
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_posM_iff_pfm_photon
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **Positivity is photon-free positivity plus one vector.** With a photon of nonzero energy, the whole form `A + 2ccᵀ` is `⪰ 0` exactly when `A` is photon-free positive and the whole form is `≥ 0` at the photon itself. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — whole-form positivity of a span as photon-free positivity plus one vector, the photon. -/
@[blueprint "thm:rh-zqswitch-onewindow-posm-iff-pfm-photon"]
theorem posM_iff_pfm_photon [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ)
    (hx : A *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ ≠ 0) :
    PosM A c ↔ PFM A c ∧ 0 ≤ x₀ ⬝ᵥ (A *ᵥ x₀) + 2 * (c ⬝ᵥ x₀) ^ 2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_posM_iff_pfm_photon.solution

end

end RH.ZQSwitch.OneWindow
