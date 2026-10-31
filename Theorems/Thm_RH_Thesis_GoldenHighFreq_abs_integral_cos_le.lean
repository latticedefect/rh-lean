-- GENERATED statement from intake/raw/plans_2026-10-31/golden_kernel/GoldenHighFreq.lean@aed017b (namespace RH.Thesis.GoldenHighFreq) :: RH.Thesis.GoldenHighFreq.abs_integral_cos_le
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/GoldenHighFreq.lean; laid out at the pin as module Plans.Oct31.GoldenHighFreq = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GoldenHighFreq_abs_integral_cos_le
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.GoldenHighFreq

open MeasureTheory

@[blueprint "thm:thesis-goldenhighfreq-abs-integral-cos-le"]
theorem abs_integral_cos_le {a : ℝ} (ha : 0 < a) (T : ℝ) :
    |∫ τ in (0 : ℝ)..T, Real.cos (τ * a)| ≤ 1 / a := by p2m_exact_reverting @P2MW.S_RH_Thesis_GoldenHighFreq_abs_integral_cos_le.solution

end RH.Thesis.GoldenHighFreq
