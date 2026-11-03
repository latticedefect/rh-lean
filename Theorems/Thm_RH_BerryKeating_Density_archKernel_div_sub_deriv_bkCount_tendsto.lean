-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKDensity.lean@0226a145 (whole file except the chunks of the pasted duplicates (config spans); commit 0226a145, the archimedean kernel against the Berry-Keating density) :: RH.Plans.BerryKeating.Density.archKernel_div_sub_deriv_bkCount_tendsto
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKDensity.lean; laid out at the pin as module Plans.Nov02.BKDensity = config preamble + lines 1-38, 74-75, 80-80, 83-83, 94-94, 100-115, 118-118, 151-152, 165-165, 169-169, 197-232, 250-335 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Density_archKernel_div_sub_deriv_bkCount_tendsto
import Definitions.Def_RH_BerryKeating_Density
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BerryKeating.Density

section
open Filter Topology

/-- **Weil archimedean kernel against the Berry–Keating semiclassical density:**
`archKernel τ/2π − (d/dE)[(E/2π)(log(E/2π) − 1) + 1]_{E = τ} → 0` as `τ → +∞`. -/
@[blueprint "thm:rh-berrykeating-density-archkernel-div-sub-deriv-bkcount-tendsto"]
theorem archKernel_div_sub_deriv_bkCount_tendsto :
    Tendsto (fun τ : ℝ => RH.Thesis.archKernel τ / (2 * Real.pi) - deriv bkCount τ) atTop (𝓝 0) := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Density_archKernel_div_sub_deriv_bkCount_tendsto.solution

end

end RH.BerryKeating.Density
