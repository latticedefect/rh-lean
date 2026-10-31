-- GENERATED statement from intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean@f404361 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.moment_bounds
-- (intake copy intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean; laid out at the pin as module Plans.Oct31.GoldenLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit13 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Fib_moment_bounds
import Definitions.Def_RH_Thesis_Fib_Moment
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic

namespace RH.Thesis.Fib

open RH.Thesis MeasureTheory Filter

/-- **Moment bounds for nonnegative windows.** -/
@[blueprint "thm:thesis-fib-moment-bounds"]
theorem moment_bounds {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpos : ∀ w, 0 ≤ g w) {c : ℝ} (hc : 0 ≤ c) :
    (∫ w, g w) ≤ moment c g ∧ moment c g ≤ Real.cosh (c * (Real.log x / 2) / 2) * ∫ w, g w := by p2m_exact_reverting @P2MW.S_RH_Thesis_Fib_moment_bounds.solution

end RH.Thesis.Fib
