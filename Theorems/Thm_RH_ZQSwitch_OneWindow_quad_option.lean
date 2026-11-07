-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.quad_option
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_quad_option
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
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

/-- For a matrix on `Option ι` (old windows `some i`, one new window `none`) with `G none (some i) = G (some i) none`, the quadratic form splits as the old block, twice the cross term, and the new diagonal entry. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: the block split behind the Schur-complement test of an added window. -/
@[blueprint "thm:rh-zqswitch-onewindow-quad-option"]
theorem quad_option (G : Matrix (Option ι) (Option ι) ℝ) (hG : ∀ i, G none (some i) = G (some i) none)
    (f : Option ι → ℝ) :
    f ⬝ᵥ (G *ᵥ f) = (fun i => f (some i)) ⬝ᵥ ((G.submatrix some some) *ᵥ (fun i => f (some i)))
      + 2 * f none * (∑ i, f (some i) * G (some i) none) + f none ^ 2 * G none none := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_quad_option.solution

end

end RH.ZQSwitch.OneWindow
