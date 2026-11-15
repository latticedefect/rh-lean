-- GENERATED statement from intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/dedekind gaussian: DedekindGaussian) :: RH.Plans.DedekindGaussian.weilFormK_three
-- (intake copy intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean; laid out at the pin as module Plans.Nov08.DedekindGaussian = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DedekindGaussian_weilFormK_three
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs

namespace RH.Plans.DedekindGaussian

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- At level 3 the `ℚ(i)` form is `ζ`'s form plus the archimedean term of `L(s, χ₋₄)` alone. -/
@[blueprint "thm:rh-plans-dedekindgaussian-weilformk-three"]
theorem weilFormK_three (g : ℝ → ℝ) (hg : IsWindow 3 g) :
    weilFormK 3 g = weilForm 3 g + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi τ) := by p2m_exact_reverting @P2MW.S_RH_Plans_DedekindGaussian_weilFormK_three.solution

end

end RH.Plans.DedekindGaussian
