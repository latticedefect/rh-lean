-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.posSpan_step_iff
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_posSpan_step_iff
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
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

/-- The margin chain for `weilForm x`: positivity on the enlarged span is positivity on the old span together with the Schur complement of the new window in the whole Gram matrix `A₀ + 2ccᵀ` being `≥ 0`. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — the margin chain for weilForm: one Schur complement of the whole Gram matrix per added window. -/
@[blueprint "thm:rh-zqswitch-onewindow-posspan-step-iff"]
theorem posSpan_step_iff {y : ℝ} {ψ : Option ι → ℝ → ℝ} (hψ : ∀ o, RH.Thesis.IsWindow y (ψ o)) (x : ℝ) (w : ι → ℝ)
    (hw : ((RH.ConnectWeil.gram x ψ + (2 : ℝ) • vecMulVec (RH.ConnectWeil.poleVec ψ) (RH.ConnectWeil.poleVec ψ)).submatrix
      some some) *ᵥ w = fun i => (RH.ConnectWeil.gram x ψ + (2 : ℝ) •
        vecMulVec (RH.ConnectWeil.poleVec ψ) (RH.ConnectWeil.poleVec ψ)) (some i) none) :
    RH.ConnectWeil.PosSpan x ψ ↔ RH.ConnectWeil.PosSpan x (fun i => ψ (some i)) ∧
      0 ≤ (RH.ConnectWeil.gram x ψ + (2 : ℝ) • vecMulVec (RH.ConnectWeil.poleVec ψ) (RH.ConnectWeil.poleVec ψ)) none none -
        w ⬝ᵥ (((RH.ConnectWeil.gram x ψ + (2 : ℝ) •
          vecMulVec (RH.ConnectWeil.poleVec ψ) (RH.ConnectWeil.poleVec ψ)).submatrix some some) *ᵥ w) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_posSpan_step_iff.solution

end

end RH.ZQSwitch.OneWindow
