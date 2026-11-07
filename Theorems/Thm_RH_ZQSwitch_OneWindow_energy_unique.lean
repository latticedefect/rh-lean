-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.energy_unique
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_energy_unique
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

/-- The photon energy `c·x₀` does not depend on the choice of `x₀` with `A x₀ = c` (`A` symmetric). Proof path: riemannHypothesis_of_widen_core (widen_core, as PFMat of every finite family of level-(n+1) windows by widenCore_iff_allSpans_all) — the one-window step: the photon energy does not depend on the chosen photon. -/
@[blueprint "thm:rh-zqswitch-onewindow-energy-unique"]
theorem energy_unique {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x y : ι → ℝ) (hx : A *ᵥ x = c) (hy : A *ᵥ y = c) :
    c ⬝ᵥ x = c ⬝ᵥ y := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_energy_unique.solution

end

end RH.ZQSwitch.OneWindow
