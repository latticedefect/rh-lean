-- GENERATED statement from intake/raw/plans_2026-10-31/golden_kernel/GoldenHighFreq.lean@aed017b (namespace RH.Thesis.GoldenHighFreq) :: RH.Thesis.GoldenHighFreq.abs_integral_cosSum_le
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/GoldenHighFreq.lean; laid out at the pin as module Plans.Oct31.GoldenHighFreq = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GoldenHighFreq_abs_integral_cosSum_le
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.GoldenHighFreq

open MeasureTheory

@[blueprint "thm:thesis-goldenhighfreq-abs-integral-cossum-le"]
theorem abs_integral_cosSum_le (s : Finset ℕ) (c a : ℕ → ℝ) (ha : ∀ n ∈ s, 0 < a n) (T : ℝ) :
    |∫ τ in (0 : ℝ)..T, ∑ n ∈ s, c n * Real.cos (τ * a n)| ≤ ∑ n ∈ s, |c n| / a n := by p2m_exact_reverting @P2MW.S_RH_Thesis_GoldenHighFreq_abs_integral_cosSum_le.solution

end RH.Thesis.GoldenHighFreq
