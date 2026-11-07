-- GENERATED statement from intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean@a2aecd06 (whole file; commit a2aecd06, orders of the finite (2,3,n) quotient groups (kernel data)) :: RH.Plans.RHCurves.card_PSL2_7
-- (intake copy intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean; laid out at the pin as module Plans.Nov02.TriangleGroups = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RHCurves_card_PSL2_7
import Definitions.Def_RH_Triangle_TriangleGroups
import Mathlib.Data.Finset.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.SetTheory.Cardinal.Finite

namespace RH.RHCurves

section
open Matrix Finset

/-- Nat.card (PSL₂(ZMod 7)) = 168. -/
@[blueprint "thm:rh-rhcurves-card-psl2-7"]
theorem card_PSL2_7 : Nat.card (PSL2 7) = 168 := by p2m_exact_reverting @P2MW.S_RH_RHCurves_card_PSL2_7.solution

end

end RH.RHCurves
