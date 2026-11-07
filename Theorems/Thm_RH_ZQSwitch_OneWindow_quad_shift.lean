-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.quad_shift
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_quad_shift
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

/-- With `w` the Galerkin representer of the new window (`A w = b`, `A` the old block, `b` the cross column), the form in shifted coordinates is `uᵀAu + t² s`, `s = d - wᵀAw` the Schur complement of the new window. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: the Schur complement of the added window in Galerkin-shifted coordinates. -/
@[blueprint "thm:rh-zqswitch-onewindow-quad-shift"]
theorem quad_shift (G : Matrix (Option ι) (Option ι) ℝ) (hG : ∀ i, G none (some i) = G (some i) none)
    (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none) (u : ι → ℝ) (t : ℝ) :
    shiftVec u w t ⬝ᵥ (G *ᵥ shiftVec u w t)
      = u ⬝ᵥ ((G.submatrix some some) *ᵥ u) + t ^ 2 * (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_quad_shift.solution

end

end RH.ZQSwitch.OneWindow
