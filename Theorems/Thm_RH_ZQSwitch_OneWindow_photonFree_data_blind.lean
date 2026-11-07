-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.photonFree_data_blind
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_photonFree_data_blind
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **Photon-free data cannot decide the margin.** For any `A` and `c ≠ 0` there is `A'` equal to `A` on every pair of photon-free vectors, photon-free positive exactly when `A` is, with the whole form of `A'` not `⪰ 0`. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — whole-form positivity, and with it the energy margin, is not decided by photon-free data. -/
@[blueprint "thm:rh-zqswitch-onewindow-photonfree-data-blind"]
theorem photonFree_data_blind (A : Matrix ι ι ℝ) (c : ι → ℝ) (hc : c ≠ 0) :
    ∃ A' : Matrix ι ι ℝ, (∀ u v, c ⬝ᵥ u = 0 → c ⬝ᵥ v = 0 → u ⬝ᵥ (A' *ᵥ v) = u ⬝ᵥ (A *ᵥ v)) ∧
      (PFM A' c ↔ PFM A c) ∧ ¬ PosM A' c := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_photonFree_data_blind.solution

end

end RH.ZQSwitch.OneWindow
