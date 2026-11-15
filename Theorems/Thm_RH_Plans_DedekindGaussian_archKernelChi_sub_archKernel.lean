-- GENERATED statement from intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/dedekind gaussian: DedekindGaussian) :: RH.Plans.DedekindGaussian.archKernelChi_sub_archKernel
-- (intake copy intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean; laid out at the pin as module Plans.Nov08.DedekindGaussian = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DedekindGaussian_archKernelChi_sub_archKernel
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Plans.DedekindGaussian

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- `k_χ − k = π sech(πτ) + log 4 > 0`: the kernel of `L(s, χ₋₄)` exceeds `ζ`'s at every frequency. -/
@[blueprint "thm:rh-plans-dedekindgaussian-archkernelchi-sub-archkernel"]
theorem archKernelChi_sub_archKernel (τ : ℝ) :
    archKernelChi τ - archKernel τ = Real.pi / Real.cosh (Real.pi * τ) + Real.log 4 := by p2m_exact_reverting @P2MW.S_RH_Plans_DedekindGaussian_archKernelChi_sub_archKernel.solution

end

end RH.Plans.DedekindGaussian
