-- GENERATED statement from intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean@a2aecd06 (whole file; commit a2aecd06, orders of the finite (2,3,n) quotient groups (kernel data)) :: RH.Plans.RHCurves.riemann_hurwitz
-- (intake copy intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean; laid out at the pin as module Plans.Nov02.TriangleGroups = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RHCurves_riemann_hurwitz
import Mathlib.Data.Finset.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.RHCurves

section
open Matrix Finset

/-- Riemann–Hurwitz arithmetic: 60(1 − 1/2 − 1/3 − 1/5) = 2·0 − 2, 168(1 − 1/2 − 1/3 − 1/7) = 2·3 − 2 and 48(1 − 1/2 − 1/3 − 1/8) = 2·2 − 2 in ℚ. -/
@[blueprint "thm:rh-rhcurves-riemann-hurwitz"]
theorem riemann_hurwitz :
    (60 : ℚ) * (1 - 1 / 2 - 1 / 3 - 1 / 5) = 2 * 0 - 2 ∧
    (168 : ℚ) * (1 - 1 / 2 - 1 / 3 - 1 / 7) = 2 * 3 - 2 ∧
    (48 : ℚ) * (1 - 1 / 2 - 1 / 3 - 1 / 8) = 2 * 2 - 2 := by p2m_exact_reverting @P2MW.S_RH_RHCurves_riemann_hurwitz.solution

end

end RH.RHCurves
