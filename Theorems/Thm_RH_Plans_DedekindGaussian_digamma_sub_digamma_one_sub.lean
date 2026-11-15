-- GENERATED statement from intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/dedekind gaussian: DedekindGaussian) :: RH.Plans.DedekindGaussian.digamma_sub_digamma_one_sub
-- (intake copy intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean; laid out at the pin as module Plans.Nov08.DedekindGaussian = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DedekindGaussian_digamma_sub_digamma_one_sub
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Plans.DedekindGaussian

section
open MeasureTheory
open scoped ArithmeticFunction

/-- Digamma reflection `ψ(z) − ψ(1 − z) = −π cos(πz)/sin(πz)` off the integers: the logarithmic derivative of Mathlib's
`Gamma_mul_Gamma_one_sub`, the method of the `digamma_one_quarter_sub_three_quarters` at a general point. -/
@[blueprint "thm:rh-plans-dedekindgaussian-digamma-sub-digamma-one-sub"]
theorem digamma_sub_digamma_one_sub {z : ℂ} (hz : ∀ n : ℤ, z ≠ n) :
    Complex.digamma z - Complex.digamma (1 - z)
      = -(Real.pi : ℂ) * (Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)) := by p2m_exact_reverting @P2MW.S_RH_Plans_DedekindGaussian_digamma_sub_digamma_one_sub.solution

end

end RH.Plans.DedekindGaussian
