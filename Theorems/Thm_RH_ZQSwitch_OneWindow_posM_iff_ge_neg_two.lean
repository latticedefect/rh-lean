-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.posM_iff_ge_neg_two
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_posM_iff_ge_neg_two
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Algebra.Notation.Pi.Defs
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

/-- **Whole-form positivity is a bound on the pole hyperplane.** For symmetric `A` and `c ≠ 0`, `A + 2ccᵀ ⪰ 0` exactly when `A ≥ -2` on `{c·u = 1}`. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — read for the Weil Gram matrix, positivity of weilForm on a span is the bound -2 for the photon-free form weilForm - 2M₀² on the windows of the span with M₀ = 1. -/
@[blueprint "thm:rh-zqswitch-onewindow-posm-iff-ge-neg-two"]
theorem posM_iff_ge_neg_two {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c : ι → ℝ) (hc : c ≠ 0) :
    PosM A c ↔ ∀ u, c ⬝ᵥ u = 1 → -2 ≤ u ⬝ᵥ (A *ᵥ u) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_posM_iff_ge_neg_two.solution

end

end RH.ZQSwitch.OneWindow
