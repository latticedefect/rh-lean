-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.ArchLogSharp.abs_archKernel_sub_log_le
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean; laid out at the pin as module Plans.Nov02.ArchLogSharp = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_ArchLogSharp_abs_archKernel_sub_log_le
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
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

/-- **Explicit two-sided rate.** For `tau >= 3`, `|archKernel tau - log(tau/2pi)| <= 17/tau`. -/
@[blueprint "thm:rh-plans-digammafix-archlogsharp-abs-archkernel-sub-log-le"]
theorem abs_archKernel_sub_log_le {τ : ℝ} (hτ : 3 ≤ τ) :
    |RH.Thesis.archKernel τ - Real.log (τ / (2 * Real.pi))| ≤ 17 / τ := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_ArchLogSharp_abs_archKernel_sub_log_le.solution

end

end RH.Plans.DigammaFix.ArchLogSharp
