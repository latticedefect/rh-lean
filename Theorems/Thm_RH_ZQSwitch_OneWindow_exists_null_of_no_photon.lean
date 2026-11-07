-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.exists_null_of_no_photon
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_exists_null_of_no_photon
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

/-- Fredholm alternative for symmetric `A`: if no `x` has `A x = c`, some null vector `z` (`A z = 0`) has `c·z ≠ 0`. Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the photon-energy classification of photon-free positivity: the case with no photon. -/
@[blueprint "thm:rh-zqswitch-onewindow-exists-null-of-no-photon"]
theorem exists_null_of_no_photon [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c : ι → ℝ)
    (h : ∀ x, A *ᵥ x ≠ c) : ∃ z, A *ᵥ z = 0 ∧ c ⬝ᵥ z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_exists_null_of_no_photon.solution

end

end RH.ZQSwitch.OneWindow
