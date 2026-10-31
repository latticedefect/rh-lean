-- GENERATED statement from intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean@f404361 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.golden_orbit_of_closed
-- (intake copy intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean; laid out at the pin as module Plans.Oct31.GoldenLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit13 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Fib_golden_orbit_of_closed
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Filter.Basic

namespace RH.Thesis.Fib

open MeasureTheory Filter

/-- **A closed rate set containing `1` contains the golden orbit `φ^{-k}`.** -/
@[blueprint "thm:thesis-fib-golden-orbit-of-closed"]
theorem golden_orbit_of_closed (S : Set ℝ) (h1 : (1 : ℝ) ∈ S)
    (hcl : ∀ c ∈ S, c / Real.goldenRatio ∈ S) (k : ℕ) : (Real.goldenRatio ^ k)⁻¹ ∈ S := by p2m_exact_reverting @P2MW.S_RH_Thesis_Fib_golden_orbit_of_closed.solution

end RH.Thesis.Fib
