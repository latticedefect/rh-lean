-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.pfm_option_iff
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_pfm_option_iff
import Definitions.Def_RH_ZQSwitch_OneWindow
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **Exact one-window criterion.** Adding one window to a span (Galerkin representer `w`, `A w = b`): photon-free positivity of the enlarged Gram form is equivalent to `0 ≤ uᵀAu + t² s` on the hyperplane `c'·u + t δ = 0`, with `s` the Schur complement and `δ` the pole defect. The whole effect of one new window is the pair `(s, δ)`. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: the exact test for one added window. -/
@[blueprint "thm:rh-zqswitch-onewindow-pfm-option-iff"]
theorem pfm_option_iff (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none) :
    PFM G c ↔ ∀ (u : ι → ℝ) (t : ℝ), (fun i => c (some i)) ⬝ᵥ u + t * (c none - (fun i => c (some i)) ⬝ᵥ w) = 0 →
      0 ≤ u ⬝ᵥ ((G.submatrix some some) *ᵥ u) + t ^ 2 * (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_pfm_option_iff.solution

end

end RH.ZQSwitch.OneWindow
