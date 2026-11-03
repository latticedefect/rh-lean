-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean@989381c4 (whole file except the chunks of the pasted duplicates (config spans); commit 989381c4, the Berry-Keating boundary conditions: Fricke, Dirichlet and Neumann, deficiency) :: RH.Plans.BerryKeating.Boundary.bk_swaps_sectors
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean; laid out at the pin as module Plans.Nov02.BKBoundary = config preamble + lines 1-78, 81-943, 955-979 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Boundary_bk_swaps_sectors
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

/-- `H = −iA` is `A` up to the unit `−i`, so it also swaps the sectors; the sector-PRESERVING operators are the
even functions of `H`, e.g. the symmetrised flow `U_x + U_{−x}` (`fricke_cosh_dilate`). -/
@[blueprint "thm:rh-berrykeating-boundary-bk-swaps-sectors"]
theorem bk_swaps_sectors {f : ℝ → ℝ} (hd : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ f u) :
    (IsEven f → IsOdd (bk f)) ∧ (IsOdd f → IsEven (bk f)) := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Boundary_bk_swaps_sectors.solution

end

end RH.BerryKeating.Boundary
