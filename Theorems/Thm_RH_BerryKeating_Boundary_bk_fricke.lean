-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean@989381c4 (whole file except the chunks of the pasted duplicates (config spans); commit 989381c4, the Berry-Keating boundary conditions: Fricke, Dirichlet and Neumann, deficiency) :: RH.Plans.BerryKeating.Boundary.bk_fricke
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean; laid out at the pin as module Plans.Nov02.BKBoundary = config preamble + lines 1-78, 81-943, 955-979 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Boundary_bk_fricke
import Definitions.Def_RH_BerryKeating
import Definitions.Def_RH_BerryKeating_Boundary
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology

/-- **`A` anticommutes with `R`**: `A (R f) = −R (A f)` (`u ≠ 0`, `f` differentiable at `u⁻¹`). -/
@[blueprint "thm:rh-berrykeating-boundary-bk-fricke"]
theorem bk_fricke {f : ℝ → ℝ} {u : ℝ} (hu : u ≠ 0) (hf : DifferentiableAt ℝ f u⁻¹) :
    bk (fricke f) u = -fricke (bk f) u := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Boundary_bk_fricke.solution

end

end RH.BerryKeating.Boundary
