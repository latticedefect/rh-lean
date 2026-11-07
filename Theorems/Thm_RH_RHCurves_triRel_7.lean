-- GENERATED statement from intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean@a2aecd06 (whole file; commit a2aecd06, orders of the finite (2,3,n) quotient groups (kernel data)) :: RH.Plans.RHCurves.triRel_7
-- (intake copy intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean; laid out at the pin as module Plans.Nov02.TriangleGroups = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RHCurves_triRel_7
import Definitions.Def_RH_Triangle_TriangleGroups
import Mathlib.Data.Finset.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.RHCurves

section
open Matrix Finset

/-- TriRel 7: S² = −1, (ST)³ = −1, T⁷ = 1 and T^m ≠ ±1 for 0 < m < 7 in SL₂(ZMod 7). -/
@[blueprint "thm:rh-rhcurves-trirel-7"]
theorem triRel_7 : TriRel 7 := by p2m_exact_reverting @P2MW.S_RH_RHCurves_triRel_7.solution

end

end RH.RHCurves
