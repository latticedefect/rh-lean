-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.posM_step_iff
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_posM_step_iff
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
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

/-- **The margin chain, one window.** With `w` the Galerkin representer of the new window for `W = G + 2ccᵀ`, whole-form positivity after adding the window is whole-form positivity of the old span together with `s_W ≥ 0`, the Schur complement of the new window in `W`. No photon is needed. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — the margin chain: one Schur complement of A₀ + 2ccᵀ per added window, with no photon. -/
@[blueprint "thm:rh-zqswitch-onewindow-posm-step-iff"]
theorem posM_step_iff (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : ((G + (2 : ℝ) • vecMulVec c c).submatrix some some) *ᵥ w =
      fun i => (G + (2 : ℝ) • vecMulVec c c) (some i) none) :
    PosM G c ↔ PosM (G.submatrix some some) (fun i => c (some i)) ∧
      0 ≤ (G + (2 : ℝ) • vecMulVec c c) none none -
        w ⬝ᵥ (((G + (2 : ℝ) • vecMulVec c c).submatrix some some) *ᵥ w) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_posM_step_iff.solution

end

end RH.ZQSwitch.OneWindow
