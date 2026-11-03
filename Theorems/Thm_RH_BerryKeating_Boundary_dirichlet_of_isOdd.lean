-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean@989381c4 (whole file except the chunks of the pasted duplicates (config spans); commit 989381c4, the Berry-Keating boundary conditions: Fricke, Dirichlet and Neumann, deficiency) :: RH.Plans.BerryKeating.Boundary.dirichlet_of_isOdd
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean; laid out at the pin as module Plans.Nov02.BKBoundary = config preamble + lines 1-78, 81-943, 955-979 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Boundary_dirichlet_of_isOdd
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

/-- **Dirichlet datum.** An odd-sector function vanishes at the Fricke point: `f(1) = 0`, i.e. `φ_f(0) = 0`. -/
@[blueprint "thm:rh-berrykeating-boundary-dirichlet-of-isodd"]
theorem dirichlet_of_isOdd {f : ℝ → ℝ} (hf : IsOdd f) : f 1 = 0 ∧ logChart f 0 = 0 := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Boundary_dirichlet_of_isOdd.solution

end

end RH.BerryKeating.Boundary
