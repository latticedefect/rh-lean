-- GENERATED statement from intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean@a2aecd06 (whole file; commit a2aecd06, orders of the finite (2,3,n) quotient groups (kernel data)) :: RH.Plans.RHCurves.triRel_8
-- (intake copy intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean; laid out at the pin as module Plans.Nov02.TriangleGroups = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RHCurves_triRel_8
import Definitions.Def_RH_Triangle_TriangleGroups
import Mathlib.Data.Finset.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.RHCurves

section
open Matrix Finset

/-- TriRel 8: S² = −1, (ST)³ = −1, T⁸ = 1 and T^m ≠ ±1 for 0 < m < 8 in SL₂(ZMod 8). -/
@[blueprint "thm:rh-rhcurves-trirel-8"]
theorem triRel_8 : TriRel 8 := by p2m_exact_reverting @P2MW.S_RH_RHCurves_triRel_8.solution

end

end RH.RHCurves
