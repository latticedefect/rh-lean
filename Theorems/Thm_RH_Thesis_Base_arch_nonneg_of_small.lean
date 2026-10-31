-- GENERATED statement from intake/raw/plans_2026-10-31/base/BaseCase.lean@71ec505 (namespace RH.Thesis.Base) :: RH.Thesis.Base.arch_nonneg_of_small
-- (intake copy intake/raw/plans_2026-10-31/base/BaseCase.lean; laid out at the pin as module Plans.Oct31.BaseCase = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Base_arch_nonneg_of_small
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs

namespace RH.Thesis.Base

open RH.Thesis MeasureTheory Real

/-- **The archimedean term is nonnegative on photon-free windows at small levels.** -/
@[blueprint "thm:thesis-base-arch-nonneg-of-small"]
theorem arch_nonneg_of_small {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 1 < x) (hM : poleMoment g = 0)
    {T : ℝ} (hT : 0 < T) (hkT : 0 < archKernel T) (ha1 : Real.log x / 2 ≤ 1)
    (hsmall : (archKernel T - archKernel 0) * T * ((T ^ 2 / 2 + 1 / 4) * (Real.log x / 2) ^ 2) ^ 2
      * Real.log x ≤ archKernel T * π) :
    0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by p2m_exact_reverting @P2MW.S_RH_Thesis_Base_arch_nonneg_of_small.solution

end RH.Thesis.Base
