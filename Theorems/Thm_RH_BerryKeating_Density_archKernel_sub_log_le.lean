-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKDensity.lean@0226a145 (whole file except the chunks of the pasted duplicates (config spans); commit 0226a145, the archimedean kernel against the Berry-Keating density) :: RH.Plans.BerryKeating.Density.archKernel_sub_log_le
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKDensity.lean; laid out at the pin as module Plans.Nov02.BKDensity = config preamble + lines 1-38, 74-75, 80-80, 83-83, 94-94, 100-115, 118-118, 151-152, 165-165, 169-169, 197-232, 250-335 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Density_archKernel_sub_log_le
import Definitions.Def_RH_Plans_DigammaFix_ArchLogSharp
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

namespace RH.BerryKeating.Density

section
open RH.Plans.DigammaFix.ArchLogSharp
open Filter Topology

/-- **Explicit error.** For `τ ≥ 2`, `|archKernel τ − log(τ/2π)| ≤ ∑ₘ 2/((m−¼)² + (τ/2)²) + 1/(32 (τ/2)²)`. -/
@[blueprint "thm:rh-berrykeating-density-archkernel-sub-log-le"]
theorem archKernel_sub_log_le {τ : ℝ} (hτ : 2 ≤ τ) :
    |RH.Thesis.archKernel τ - Real.log (τ / (2 * Real.pi))| ≤ tailB (τ / 2) + 1 / (32 * (τ / 2) ^ 2) := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Density_archKernel_sub_log_le.solution

end

end RH.BerryKeating.Density
