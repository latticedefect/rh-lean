-- GENERATED statement from intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/dedekind gaussian: DedekindGaussian) :: RH.Plans.DedekindGaussian.re_cot_quarter
-- (intake copy intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean; laid out at the pin as module Plans.Nov08.DedekindGaussian = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DedekindGaussian_re_cot_quarter
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Plans.DedekindGaussian

section
open MeasureTheory
open scoped ArithmeticFunction

/-- `Re cot(π/4 + iy) = 1 / cosh(2y)`. -/
@[blueprint "thm:rh-plans-dedekindgaussian-re-cot-quarter"]
theorem re_cot_quarter (y : ℝ) :
    (Complex.cos ((Real.pi / 4 : ℝ) + (y : ℂ) * Complex.I)
      / Complex.sin ((Real.pi / 4 : ℝ) + (y : ℂ) * Complex.I)).re = 1 / Real.cosh (2 * y) := by p2m_exact_reverting @P2MW.S_RH_Plans_DedekindGaussian_re_cot_quarter.solution

end

end RH.Plans.DedekindGaussian
