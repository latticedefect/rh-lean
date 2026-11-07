-- GENERATED statement from intake/raw/plans_2026-11-02/rh_curves/PointCounts.lean@a2aecd06 (whole file; commit a2aecd06, finite-field RH for the Klein quartic and Bolza curve (decide +kernel data)) :: RH.Plans.RHCurves.kleinCone_eq_2
-- (intake copy intake/raw/plans_2026-11-02/rh_curves/PointCounts.lean; laid out at the pin as module Plans.Nov02.PointCounts = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RHCurves_kleinCone_eq_2
import Definitions.Def_RH_Triangle_PointCounts
import Mathlib.Data.Finset.Defs

namespace RH.RHCurves

section
open Finset

/-- The number of nonzero solutions of the Klein quartic x³y + y³z + z³x = 0 in 𝔽_2³ equals (2 - 1) times kleinCount 2. -/
@[blueprint "thm:rh-rhcurves-kleincone-eq-2"]
theorem kleinCone_eq_2 : kleinCone 2 = (2 - 1) * kleinCount 2 := by p2m_exact_reverting @P2MW.S_RH_RHCurves_kleinCone_eq_2.solution

end

end RH.RHCurves
