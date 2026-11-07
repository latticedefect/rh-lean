-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.exists_pole_one
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_exists_pole_one
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- A nonzero pole vector has a vector with `c·u = 1`. Proof path: riemannHypothesis_of_widen_core (through widen_core) — a point of the pole hyperplane {c·u = 1}, for the lower-bound criterion of widen_core. -/
@[blueprint "thm:rh-zqswitch-onewindow-exists-pole-one"]
theorem exists_pole_one (c : ι → ℝ) (hc : c ≠ 0) : ∃ u₁ : ι → ℝ, c ⬝ᵥ u₁ = 1 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_exists_pole_one.solution

end

end RH.ZQSwitch.OneWindow
