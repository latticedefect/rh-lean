-- GENERATED statement from intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean@f404361 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.autocorr_bounds
-- (intake copy intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean; laid out at the pin as module Plans.Oct31.GoldenLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit13 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Fib_autocorr_bounds
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic

namespace RH.Thesis.Fib

open RH.Thesis MeasureTheory Filter

/-- **Autocorrelation bounds for nonnegative windows.** -/
@[blueprint "thm:thesis-fib-autocorr-bounds"]
theorem autocorr_bounds {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpos : ∀ w, 0 ≤ g w)
    {M : ℝ} (hM : ∀ w, g w ≤ M) (t : ℝ) :
    0 ≤ autocorr g t ∧ autocorr g t ≤ M * ∫ w, g w := by p2m_exact_reverting @P2MW.S_RH_Thesis_Fib_autocorr_bounds.solution

end RH.Thesis.Fib
