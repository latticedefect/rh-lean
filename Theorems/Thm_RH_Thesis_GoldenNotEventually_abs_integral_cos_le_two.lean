-- GENERATED statement from intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean@860845a (namespace RH.Thesis.GoldenNotEventually) :: RH.Thesis.GoldenNotEventually.abs_integral_cos_le_two
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean; laid out at the pin as module Plans.Oct31.KernelNotEventually = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GoldenNotEventually_abs_integral_cos_le_two
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.GoldenNotEventually

open MeasureTheory

@[blueprint "thm:thesis-goldennoteventually-abs-integral-cos-le-two"]
theorem abs_integral_cos_le_two {b : ℝ} (hb : b ≠ 0) (α β : ℝ) :
    |∫ τ in α..β, Real.cos (τ * b)| ≤ 2 / |b| := by p2m_exact_reverting @P2MW.S_RH_Thesis_GoldenNotEventually_abs_integral_cos_le_two.solution

end RH.Thesis.GoldenNotEventually
