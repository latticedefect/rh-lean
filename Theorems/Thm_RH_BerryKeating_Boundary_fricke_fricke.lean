-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean@989381c4 (whole file except the chunks of the pasted duplicates (config spans); commit 989381c4, the Berry-Keating boundary conditions: Fricke, Dirichlet and Neumann, deficiency) :: RH.Plans.BerryKeating.Boundary.fricke_fricke
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean; laid out at the pin as module Plans.Nov02.BKBoundary = config preamble + lines 1-78, 81-943, 955-979 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Boundary_fricke_fricke
import Definitions.Def_RH_BerryKeating_Boundary
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology

/-- `R` is an involution (off `u = 0`): `R (R f) = f`. -/
@[blueprint "thm:rh-berrykeating-boundary-fricke-fricke"]
theorem fricke_fricke {f : ℝ → ℝ} {u : ℝ} (hu : u ≠ 0) : fricke (fricke f) u = f u := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Boundary_fricke_fricke.solution

end

end RH.BerryKeating.Boundary
