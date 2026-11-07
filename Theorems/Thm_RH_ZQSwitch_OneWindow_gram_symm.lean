-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.gram_symm
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_gram_symm
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The Weil Gram matrix `A₀` of a family of windows is symmetric. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: the Weil Gram matrix is symmetric, so the matrix tests apply to PFMat. -/
@[blueprint "thm:rh-zqswitch-onewindow-gram-symm"]
theorem gram_symm {κ : Type*} [Fintype κ] {y : ℝ} {φ : κ → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow y (φ i)) (x : ℝ) :
    (RH.ConnectWeil.gram x φ).IsSymm := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_gram_symm.solution

end

end RH.ZQSwitch.OneWindow
