-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKDensity.lean@0226a145 (whole file except the chunks of the pasted duplicates (config spans); commit 0226a145, the archimedean kernel against the Berry-Keating density) :: RH.Plans.BerryKeating.Density.re_digamma_sub_half_log_le
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKDensity.lean; laid out at the pin as module Plans.Nov02.BKDensity = config preamble + lines 1-38, 74-75, 80-80, 83-83, 94-94, 100-115, 118-118, 151-152, 165-165, 169-169, 197-232, 250-335 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Density_re_digamma_sub_half_log_le
import Definitions.Def_RH_Plans_DigammaFix_ArchLogSharp
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.BerryKeating.Density

section
open RH.Plans.DigammaFix.ArchLogSharp
open Filter Topology

/-- **Series-side estimate.** For `y ≥ 1`,
`|Re ψ(¼ + iy) − ½ log(y² + 1/16)| ≤ ∑ₘ 2/((m − ¼)² + y²)`. -/
@[blueprint "thm:rh-berrykeating-density-re-digamma-sub-half-log-le"]
theorem re_digamma_sub_half_log_le {y : ℝ} (hy : 1 ≤ y) :
    |(Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re - Real.log (y ^ 2 + 1 / 16) / 2| ≤ tailB y := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Density_re_digamma_sub_half_log_le.solution

end

end RH.BerryKeating.Density
