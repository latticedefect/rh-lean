-- GENERATED statement from intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/dedekind gaussian: DedekindGaussian) :: RH.Plans.DedekindGaussian.re_digamma_three_quarters_sub_one_quarter
-- (intake copy intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean; laid out at the pin as module Plans.Nov08.DedekindGaussian = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DedekindGaussian_re_digamma_three_quarters_sub_one_quarter
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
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

/-- `Re ψ(¾ + iτ/2) − Re ψ(¼ + iτ/2) = π / cosh(πτ)`. -/
@[blueprint "thm:rh-plans-dedekindgaussian-re-digamma-three-quarters-sub-one-quarter"]
theorem re_digamma_three_quarters_sub_one_quarter (τ : ℝ) :
    (Complex.digamma (3 / 4 + (τ : ℂ) / 2 * Complex.I)).re
      - (Complex.digamma (1 / 4 + (τ : ℂ) / 2 * Complex.I)).re = Real.pi / Real.cosh (Real.pi * τ) := by p2m_exact_reverting @P2MW.S_RH_Plans_DedekindGaussian_re_digamma_three_quarters_sub_one_quarter.solution

end

end RH.Plans.DedekindGaussian
