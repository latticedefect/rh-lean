-- GENERATED statement from intake/raw/plans_2026-11-03/screw/Screw.lean@7865a33b (whole file; commit 7865a33b, Suzuki: RH iff Psi >= 0) :: RH.Plans.Screw.Psi_zero
-- (intake copy intake/raw/plans_2026-11-03/screw/Screw.lean; laid out at the pin as module Plans.Nov03.Screw = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Screw_Psi_zero
import Definitions.Def_RH_Triangle_Screw
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Screw

section
open Real RH.Thesis ArithmeticFunction

/-- Psi 0 = 0. -/
@[blueprint "thm:rh-screw-psi-zero"]
theorem Psi_zero : Psi 0 = 0 := by p2m_exact_reverting @P2MW.S_RH_Screw_Psi_zero.solution

end

end RH.Screw
