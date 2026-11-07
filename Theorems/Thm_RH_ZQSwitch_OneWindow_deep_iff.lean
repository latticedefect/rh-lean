-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.deep_iff
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_deep_iff
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **Photon depth.** With a photon `x₀` (`A x₀ = c`, `R = c·x₀ ≠ 0`), `uᵀAu + σ (c·u)² ≥ 0` for all `u` exactly when the span is photon-free positive and `σ ≥ -1/R`. The threshold of the one-window test is `-1/R`; for `R < 0` it is `1/|R|`. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: the threshold -1/R of the one-window test. -/
@[blueprint "thm:rh-zqswitch-onewindow-deep-iff"]
theorem deep_iff {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c)
    (hR : c ⬝ᵥ x₀ ≠ 0) (σ : ℝ) :
    (∀ u, 0 ≤ u ⬝ᵥ (A *ᵥ u) + σ * (c ⬝ᵥ u) ^ 2) ↔ PFM A c ∧ -1 / (c ⬝ᵥ x₀) ≤ σ := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_deep_iff.solution

end

end RH.ZQSwitch.OneWindow
