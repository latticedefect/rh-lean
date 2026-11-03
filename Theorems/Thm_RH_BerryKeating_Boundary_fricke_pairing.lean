-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean@989381c4 (whole file except the chunks of the pasted duplicates (config spans); commit 989381c4, the Berry-Keating boundary conditions: Fricke, Dirichlet and Neumann, deficiency) :: RH.Plans.BerryKeating.Boundary.fricke_pairing
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean; laid out at the pin as module Plans.Nov02.BKBoundary = config preamble + lines 1-78, 81-943, 955-979 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Boundary_fricke_pairing
import Definitions.Def_RH_BerryKeating_Boundary
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology

/-- **`R` is an isometry of the throat pairing on `(0, ∞)`**: `∫₀^∞ (R f)(R g) du = ∫₀^∞ f g du`
(no integrability needed; this is the change of variables `w = 1/u`, `dw = u⁻² du`). -/
@[blueprint "thm:rh-berrykeating-boundary-fricke-pairing"]
theorem fricke_pairing (f g : ℝ → ℝ) :
    ∫ u in Ioi (0 : ℝ), fricke f u * fricke g u = ∫ u in Ioi (0 : ℝ), f u * g u := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Boundary_fricke_pairing.solution

end

end RH.BerryKeating.Boundary
