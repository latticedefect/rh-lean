-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.posM_iff_psd
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_posM_iff_psd
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Algebra.Notation.Pi.Defs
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

/-- Whole-form positivity is positive semidefiniteness of `W = G + 2ccᵀ`. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — the margin chain: whole-form positivity as positive semidefiniteness of A₀ + 2ccᵀ. -/
@[blueprint "thm:rh-zqswitch-onewindow-posm-iff-psd"]
theorem posM_iff_psd {κ : Type*} [Fintype κ] (G : Matrix κ κ ℝ) (c : κ → ℝ) :
    PosM G c ↔ PFM (G + (2 : ℝ) • vecMulVec c c) 0 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_posM_iff_psd.solution

end

end RH.ZQSwitch.OneWindow
