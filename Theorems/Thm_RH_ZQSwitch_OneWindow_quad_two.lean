-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.quad_two
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_quad_two
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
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

/-- The quadratic form on a plane: `(au + bv)ᵀA(au + bv) = a² uᵀAu + 2ab uᵀAv + b² vᵀAv` for symmetric `A`. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the photon-energy classification of photon-free positivity: the form on a plane. -/
@[blueprint "thm:rh-zqswitch-onewindow-quad-two"]
theorem quad_two {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : ι → ℝ) (a b : ℝ) :
    (a • u + b • v) ⬝ᵥ (A *ᵥ (a • u + b • v)) =
      a ^ 2 * (u ⬝ᵥ (A *ᵥ u)) + 2 * a * b * (u ⬝ᵥ (A *ᵥ v)) + b ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_quad_two.solution

end

end RH.ZQSwitch.OneWindow
