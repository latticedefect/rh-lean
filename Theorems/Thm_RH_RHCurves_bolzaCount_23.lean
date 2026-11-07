-- GENERATED statement from intake/raw/plans_2026-11-02/rh_curves/PointCounts.lean@a2aecd06 (whole file; commit a2aecd06, finite-field RH for the Klein quartic and Bolza curve (decide +kernel data)) :: RH.Plans.RHCurves.bolzaCount_23
-- (intake copy intake/raw/plans_2026-11-02/rh_curves/PointCounts.lean; laid out at the pin as module Plans.Nov02.PointCounts = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RHCurves_bolzaCount_23
import Definitions.Def_RH_Triangle_PointCounts
import Mathlib.Data.Finset.Defs

namespace RH.RHCurves

section
open Finset

/-- The count of affine solutions (x, y) of the Bolza curve y² = x⁵ - x over 𝔽_23, plus one point at infinity, is 24. -/
@[blueprint "thm:rh-rhcurves-bolzacount-23"]
theorem bolzaCount_23 : bolzaCount 23 = 24 := by p2m_exact_reverting @P2MW.S_RH_RHCurves_bolzaCount_23.solution

end

end RH.RHCurves
