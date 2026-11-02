-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.ArchLogSharp.archKernel_nonneg_of_ge
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean; laid out at the pin as module Plans.Nov02.ArchLogSharp = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_ArchLogSharp_archKernel_nonneg_of_ge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Plans.DigammaFix.ArchLogSharp

section
open Filter Topology

/-- With `S = 0`, `P = 0`: the kernel is nonnegative from `2 pi e` on. -/
@[blueprint "thm:rh-plans-digammafix-archlogsharp-archkernel-nonneg-of-ge"]
theorem archKernel_nonneg_of_ge {τ : ℝ} (hτ : 2 * Real.pi * Real.exp 1 ≤ τ) :
    0 ≤ RH.Thesis.archKernel τ := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_ArchLogSharp_archKernel_nonneg_of_ge.solution

end

end RH.Plans.DigammaFix.ArchLogSharp
