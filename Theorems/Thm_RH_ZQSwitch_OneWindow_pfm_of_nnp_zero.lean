-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.pfm_of_nnp_zero
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_pfm_of_nnp_zero
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Algebra.Notation.Pi.Defs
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

/-- With a null photon (`c·x₀ = 0`, `c ≠ 0`), at most one negative square still gives photon-free positivity: the photon and any `u` with `c·u = 1` span a hyperbolic plane, and a negative photon-free vector would complete a negative plane. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the photon-energy classification of photon-free positivity: the converse at zero photon energy. -/
@[blueprint "thm:rh-zqswitch-onewindow-pfm-of-nnp-zero"]
theorem pfm_of_nnp_zero {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c)
    (hR : c ⬝ᵥ x₀ = 0) (hc : c ≠ 0) (h : NNP A) : PFM A c := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_pfm_of_nnp_zero.solution

end

end RH.ZQSwitch.OneWindow
