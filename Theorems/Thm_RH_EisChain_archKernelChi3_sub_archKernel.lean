-- GENERATED statement from intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/eisenstein chain: EisensteinChain) :: RH.EisChain.archKernelChi3_sub_archKernel
-- (intake copy intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean; laid out at the pin as module Plans.Nov12.EisensteinChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisChain_archKernelChi3_sub_archKernel
import Definitions.Def_U63_EisensteinChain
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

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- `k_χ − k = π sech(πτ) + log 3 > 0`: the archimedean kernel of `L(·, χ₋₃)` exceeds `ζ`'s at every frequency. On the route it
is what makes the low levels positive with a gap. -/
@[blueprint "thm:rh-eischain-archkernelchi3-sub-archkernel"]
theorem archKernelChi3_sub_archKernel (τ : ℝ) :
    archKernelChi3 τ - archKernel τ = Real.pi / Real.cosh (Real.pi * τ) + Real.log 3 := by p2m_exact_reverting @P2MW.S_RH_EisChain_archKernelChi3_sub_archKernel.solution

end

end RH.EisChain
