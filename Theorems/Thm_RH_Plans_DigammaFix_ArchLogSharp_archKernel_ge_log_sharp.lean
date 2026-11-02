-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.ArchLogSharp.archKernel_ge_log_sharp
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean; laid out at the pin as module Plans.Nov02.ArchLogSharp = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_ArchLogSharp_archKernel_ge_log_sharp
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Plans.DigammaFix.ArchLogSharp

section
open Filter Topology

/-- **The coefficient-1 lower bound** (replaces `archKernel_ge_log`, whose exponent is `1/2`):
`log(tau/2pi) - 17/tau <= archKernel tau` for `tau >= 3`. -/
@[blueprint "thm:rh-plans-digammafix-archlogsharp-archkernel-ge-log-sharp"]
theorem archKernel_ge_log_sharp {τ : ℝ} (hτ : 3 ≤ τ) :
    Real.log (τ / (2 * Real.pi)) - 17 / τ ≤ RH.Thesis.archKernel τ := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_ArchLogSharp_archKernel_ge_log_sharp.solution

end

end RH.Plans.DigammaFix.ArchLogSharp
