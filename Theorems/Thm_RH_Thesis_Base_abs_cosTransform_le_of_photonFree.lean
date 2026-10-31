-- GENERATED statement from intake/raw/plans_2026-10-31/base/BaseCase.lean@71ec505 (namespace RH.Thesis.Base) :: RH.Thesis.Base.abs_cosTransform_le_of_photonFree
-- (intake copy intake/raw/plans_2026-10-31/base/BaseCase.lean; laid out at the pin as module Plans.Oct31.BaseCase = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Base_abs_cosTransform_le_of_photonFree
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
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

namespace RH.Thesis.Base

open RH.Thesis MeasureTheory Real

@[blueprint "thm:thesis-base-abs-costransform-le-of-photonfree"]
theorem abs_cosTransform_le_of_photonFree {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0)
    (τ B : ℝ) (hB : ∀ w, |w| ≤ Real.log x / 2 → |Real.cos (τ * w) - Real.cosh (w / 2)| ≤ B) :
    |cosTransform g τ| ≤ B * ∫ w, |g w| := by p2m_exact_reverting @P2MW.S_RH_Thesis_Base_abs_cosTransform_le_of_photonFree.solution

end RH.Thesis.Base
